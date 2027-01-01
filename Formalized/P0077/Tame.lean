module

public import Formalized.Common.Atoms
public import Formalized.P0077.Defs
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum

/-!
# P0077: the theory is convexly orderable and weakly VC-minimal

This file treats the models of the theory `P0077.theory`. The main results are the following.

* `P0077.isMarked`: all models have the properties `P0077.IsMarked`.
* `P0077.exists_forall_realize_iff`: quantifier elimination. For every formula `φ` there is a
  number `n` such that in all models the truth of `φ(c)` depends only on the truth of the *basic
  formulas* (`P0077.BasicFormula`) for the tuple `c`. These are the formulas `x = y`, `x E₁ y` and
  `x E₂ y`, the formulas `Pᵢ(x)` with `i < n`, and the formulas with `i, a < n` which say that the
  `E₂`-class of `x` contains exactly `a + 1` elements of `Pᵢ`.
* `P0077.isWeaklyVCMinimal`: the theory is weakly VC-minimal.
* `P0077.isConvexlyOrderable`: the theory is convexly orderable.

In `Formalized.P0077.Stable` we use the quantifier elimination to show that the theory is stable.

For the quantifier elimination we show that in the structure `P0077.Point` every finite partial map
that preserves the basic formulas for a number `n` can be extended to one more element
(`P0077.IsPartialIso.exists_insert`). By induction on formulas, every formula is preserved by all
these maps if `n` is large enough. The result carries over to the other models, because they are
elementarily equivalent to this structure.

A basic formula in one variable `x` with parameters defines the empty set, the whole model, a class
of one of the equivalence relations `=`, `E₁` and `E₂`, or a set that is defined without parameters
(`P0077.BasicFormula.induction_unary`). This gives weak VC-minimality. For convex orderability, we
divide an arbitrary model into two parts: the marked elements, that is, the elements of the sets
`Pᵢ`, and all other elements. We order the model such that one of the two parts comes before the
other (`P0077.IsMarked.exists_linearOrder`). Each part is ordered lexicographically: by the
`E₁`-class of an element, then by the number of marked elements in its `E₂`-class, then by its
`E₂`-class, and then by the element itself. For the values of each of these data we may take any
linear order. Now every set that is defined by a basic formula in one variable meets each of the two
parts in a convex set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

namespace P0077

/-! ### Basic formulas -/

/-- The basic formulas in the variables `x s`, for `s` in the index set `ι`, up to the bound `n` for
the indices of the predicates `Pᵢ`. -/
inductive BasicFormula (ι : Type) (n : ℕ) : Type
  /-- The formula `x s = x t`. -/
  | eq (s t : ι)
  /-- The formula `x s E₁ x t`. -/
  | eqv₁ (s t : ι)
  /-- The formula `x s E₂ x t`. -/
  | eqv₂ (s t : ι)
  /-- The formula `Pᵢ(x s)`. -/
  | mark (i : Fin n) (s : ι)
  /-- The formula which says that the `E₂`-class of `x s` contains exactly `a + 1` elements of
  `Pᵢ`. -/
  | count (i a : Fin n) (s : ι)
  deriving Fintype

namespace BasicFormula

variable {ι : Type} {n : ℕ} {N : Type*} [lang.Structure N]

instance [Finite ι] : Finite (BasicFormula ι n) := by
  classical
  have := Fintype.ofFinite ι
  infer_instance

/-- The basic formula `δ` is true for the tuple `c`. -/
def Holds : BasicFormula ι n → (ι → N) → Prop
  | eq s t, c => c s = c t
  | eqv₁ s t, c => E₁ N (c s) (c t)
  | eqv₂ s t, c => E₂ N (c s) (c t)
  | mark i s, c => c s ∈ P N i
  | count i a s, c => {y | y ∈ P N i ∧ E₂ N (c s) y}.ncard = a + 1

/-- The relation `E₁` between two variables as a formula. -/
def eqvFormula₁ {ι : Type*} (s t : ι) : lang.Formula ι :=
  Relations.formula₂ (L := lang) Rel.eqv₁ (.var s) (.var t)

/-- The relation `E₂` between two variables as a formula. -/
def eqvFormula₂ {ι : Type*} (s t : ι) : lang.Formula ι :=
  Relations.formula₂ (L := lang) Rel.eqv₂ (.var s) (.var t)

/-- The predicate `Pᵢ` as a formula. -/
def markFormula {ι : Type*} (i : ℕ) (s : ι) : lang.Formula ι :=
  Relations.formula₁ (L := lang) (Rel.mark i) (.var s)

@[simp]
theorem realize_eqvFormula₁ {ι : Type*} {s t : ι} {c : ι → N} :
    (eqvFormula₁ s t).Realize c ↔ E₁ N (c s) (c t) := Formula.realize_rel₂

@[simp]
theorem realize_eqvFormula₂ {ι : Type*} {s t : ι} {c : ι → N} :
    (eqvFormula₂ s t).Realize c ↔ E₂ N (c s) (c t) := Formula.realize_rel₂

@[simp]
theorem realize_markFormula {ι : Type*} {i : ℕ} {s : ι} {c : ι → N} :
    (markFormula i s).Realize c ↔ c s ∈ P N i := Formula.realize_rel₁

/-- The basic formulas as formulas of the language. The last one says that there are pairwise
different elements `z₀, …, zₐ` such that every element `y` satisfies `Pᵢ(y) ∧ x s E₂ y` if and only
if it is one of them. -/
noncomputable def toFormula : BasicFormula ι n → lang.Formula ι
  | eq s t => (Term.var s).equal (.var t)
  | eqv₁ s t => eqvFormula₁ s t
  | eqv₂ s t => eqvFormula₂ s t
  | mark i s => markFormula i s
  | count i a s => .iExs (Fin (a + 1)) <|
      (Formula.iInf fun p : {p : Fin (a + 1) × Fin (a + 1) // p.1 ≠ p.2} =>
        ((Term.var (.inr p.1.1)).equal (.var (.inr p.1.2))).not) ⊓
      .iAlls Unit ((markFormula i (.inr ()) ⊓ eqvFormula₂ (.inl (.inl s)) (.inr ())).iff
        (.iSup fun k : Fin (a + 1) => (Term.var (.inl (.inr k))).equal (.var (.inr ()))))

/-- The formula `δ.toFormula` expresses the condition `δ.Holds` in all structures. -/
theorem realize_toFormula (δ : BasicFormula ι n) (c : ι → N) :
    δ.toFormula.Realize c ↔ δ.Holds c := by
  cases δ with
  | eq s t => simp [toFormula, Holds]
  | eqv₁ s t => simp [toFormula, Holds]
  | eqv₂ s t => simp [toFormula, Holds]
  | mark i s => simp [toFormula, Holds]
  | count i a s =>
    simp only [toFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
      Formula.realize_not, Formula.realize_equal, Term.realize_var, Sum.elim_inr,
      Formula.realize_iAlls, Formula.realize_iff, realize_markFormula, realize_eqvFormula₂,
      Formula.realize_iSup, Sum.elim_inl, Subtype.forall, Prod.forall, Holds]
    constructor
    · rintro ⟨z, hz, h⟩
      have hz : z.Injective := fun k l => not_imp_not.1 (hz k l)
      have h : {y | y ∈ P N i ∧ E₂ N (c s) y} = range z := Set.ext fun y => h fun _ => y
      rw [h, ncard_range_of_injective hz, Nat.card_fin]
    · intro h
      have := (finite_of_ncard_ne_zero (h.trans_ne (Nat.succ_ne_zero a))).to_subtype
      let e := Finite.equivFinOfCardEq h
      refine ⟨fun k => (e.symm k).1, fun k l => mt fun h => e.symm.injective (Subtype.ext h),
        fun y => ⟨fun hy => ⟨e ⟨y (), hy⟩, by simp⟩, ?_⟩⟩
      rintro ⟨k, hk⟩
      exact hk ▸ (e.symm k).2

end BasicFormula

/-! ### All models have the properties `IsMarked` -/

/-- The number of elements of `Pᵢ` in the `E₂`-class of a quadruple. -/
theorem ncard_mark_point (i : ℕ) (x : Point) :
    {y | y ∈ P Point i ∧ E₂ Point x y}.ncard = if x.i = i then x.a + 1 else 0 := by
  split_ifs with h
  · have h' : {y | y ∈ P Point i ∧ E₂ Point x y} =
        range fun u : Fin (x.a + 1) => (⟨x.i, x.a, x.r, u, x.a_le⟩ : Point) := by
      ext y
      constructor
      · rintro ⟨hy, h₁, h₂, h₃⟩
        exact ⟨⟨y.u, Nat.lt_succ_of_le (hy.2.trans_eq h₂.symm)⟩, Point.ext h₁ h₂ h₃ rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨⟨h, Nat.lt_succ_iff.1 u.2⟩, rfl, rfl, rfl⟩
    rw [h', ncard_range_of_injective fun u v huv => Fin.ext (congrArg Point.u huv), Nat.card_fin]
  · have h' : {y | y ∈ P Point i ∧ E₂ Point x y} = ∅ :=
      eq_empty_of_forall_notMem fun y hy => h (hy.2.1.trans hy.1.1)
    rw [h', ncard_empty]

/-- The structure `P0077.Point` has the properties `P0077.IsMarked`. -/
theorem isMarked_point : IsMarked Point where
  equivalence₁ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  equivalence₂ := ⟨fun _ => by simp, fun h => by simp_all, fun h h' => by simp_all⟩
  le _ _ h := h.1
  eqv_of_mem _ _ _ hx hy := hx.1.trans hy.1.symm
  eq_of_eqv _ _ _ _ hx hy h := hx.1.symm.trans (h.trans hy.1)
  exists_classes i a hai _ :=
    ⟨fun k => ⟨i, a, k, 0, hai⟩, fun _ _ h => Fin.ext h.2.2, fun k =>
      ⟨⟨rfl, a.zero_le⟩, by simp only [ncard_mark_point, ↓reduceIte]⟩⟩

/-- All models of the theory are elementarily equivalent to the structure `P0077.Point`. -/
theorem elementarilyEquivalent_point (N : Type*) [lang.Structure N] [h : N ⊨ theory] :
    N ≅[lang] Point :=
  have : N ⊨ lang.completeTheory Point := h
  elementarilyEquivalent_iff.2 (realize_iff_of_model_completeTheory Point N)

/-- Any two models realize the same types in finitely many basic formulas. -/
theorem exists_forall_holds_iff {ι : Type} [Finite ι] (M : Type*) {N : Type*} [lang.Structure M]
    [lang.Structure N] [M ⊨ theory] [N ⊨ theory] (n : ℕ) (c : ι → N) :
    ∃ d : ι → M, ∀ δ : BasicFormula ι n, δ.Holds d ↔ δ.Holds c := by
  simpa only [BasicFormula.realize_toFormula] using ((elementarilyEquivalent_point M).trans
    (elementarilyEquivalent_point N).symm).exists_forall_realize_iff BasicFormula.toFormula c

/-- **All models of the theory have the properties `P0077.IsMarked`.** These properties are
statements about finitely many elements, and basic formulas express them. So they carry over from
the structure `P0077.Point`. -/
theorem isMarked (N : Type*) [lang.Structure N] [N ⊨ theory] : IsMarked N where
  equivalence₁ := by
    refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h h' => ?_⟩
    · obtain ⟨d, hd⟩ := exists_forall_holds_iff Point 0 ![x]
      exact (hd (.eqv₁ 0 0)).1 (isMarked_point.equivalence₁.refl _)
    · obtain ⟨d, hd⟩ := exists_forall_holds_iff Point 0 ![x, y]
      exact (hd (.eqv₁ 1 0)).1 (isMarked_point.equivalence₁.symm ((hd (.eqv₁ 0 1)).2 h))
    · obtain ⟨d, hd⟩ := exists_forall_holds_iff Point 0 ![x, y, z]
      exact (hd (.eqv₁ 0 2)).1 (isMarked_point.equivalence₁.trans ((hd (.eqv₁ 0 1)).2 h)
        ((hd (.eqv₁ 1 2)).2 h'))
  equivalence₂ := by
    refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h h' => ?_⟩
    · obtain ⟨d, hd⟩ := exists_forall_holds_iff Point 0 ![x]
      exact (hd (.eqv₂ 0 0)).1 (isMarked_point.equivalence₂.refl _)
    · obtain ⟨d, hd⟩ := exists_forall_holds_iff Point 0 ![x, y]
      exact (hd (.eqv₂ 1 0)).1 (isMarked_point.equivalence₂.symm ((hd (.eqv₂ 0 1)).2 h))
    · obtain ⟨d, hd⟩ := exists_forall_holds_iff Point 0 ![x, y, z]
      exact (hd (.eqv₂ 0 2)).1 (isMarked_point.equivalence₂.trans ((hd (.eqv₂ 0 1)).2 h)
        ((hd (.eqv₂ 1 2)).2 h'))
  le x y h := by
    obtain ⟨d, hd⟩ := exists_forall_holds_iff Point 0 ![x, y]
    exact (hd (.eqv₁ 0 1)).1 (isMarked_point.le ((hd (.eqv₂ 0 1)).2 h))
  eqv_of_mem i x y hx hy := by
    obtain ⟨d, hd⟩ := exists_forall_holds_iff Point (i + 1) ![x, y]
    exact (hd (.eqv₁ 0 1)).1 (isMarked_point.eqv_of_mem
      ((hd (.mark (Fin.last i) 0)).2 hx) ((hd (.mark (Fin.last i) 1)).2 hy))
  eq_of_eqv i j x y hx hy h := by
    obtain ⟨d, hd⟩ := exists_forall_holds_iff Point (i + j + 1) ![x, y]
    exact isMarked_point.eq_of_eqv ((hd (.mark ⟨i, by omega⟩ 0)).2 hx)
      ((hd (.mark ⟨j, by omega⟩ 1)).2 hy) ((hd (.eqv₁ 0 1)).2 h)
  exists_classes i a hai n := by
    obtain ⟨x, hx, hx'⟩ := isMarked_point.exists_classes hai n
    obtain ⟨d, hd⟩ := exists_forall_holds_iff N (i + 1) x
    exact ⟨d, fun k l h => hx k l ((hd (.eqv₂ k l)).1 h), fun k =>
      ⟨(hd (.mark (Fin.last i) k)).2 (hx' k).1,
        (hd (.count (Fin.last i) ⟨a, by omega⟩ k)).2 (hx' k).2⟩⟩

/-! ### Quantifier elimination -/

/-- The set `R` of pairs of quadruples is a *partial isomorphism* for the bound `n`: the first and
the second components of the pairs satisfy the same basic formulas with this bound. For a pair
`(x, y)` in `R`, this means that either `x` and `y` both lie outside of the `E₁`-classes with the
numbers `i < n`, or they lie in the same `E₁`-class, their `E₂`-classes have the same number of
marked elements, and `x` is marked if and only if `y` is. -/
structure IsPartialIso (n : ℕ) (R : Set (Point × Point)) : Prop where
  /-- The two components of a pair satisfy the same basic formulas in one variable. -/
  unary : ∀ ⦃p⦄, p ∈ R → (n ≤ p.1.i ∧ n ≤ p.2.i) ∨
    (p.1.i = p.2.i ∧ p.1.a = p.2.a ∧ (p.1.u ≤ p.1.a ↔ p.2.u ≤ p.2.a))
  /-- The components of two pairs satisfy the same basic formulas in two variables. -/
  binary : ∀ ⦃p⦄, p ∈ R → ∀ ⦃q⦄, q ∈ R → (p.1 = q.1 ↔ p.2 = q.2) ∧
    (E₁ Point p.1 q.1 ↔ E₁ Point p.2 q.2) ∧ (E₂ Point p.1 q.1 ↔ E₂ Point p.2 q.2)

namespace IsPartialIso

variable {n : ℕ} {R : Set (Point × Point)}

/-- The condition becomes weaker if the bound becomes smaller. -/
theorem mono (h : IsPartialIso n R) {m : ℕ} (hmn : m ≤ n) : IsPartialIso m R :=
  ⟨fun _ hp => (h.unary hp).imp_left (And.imp hmn.trans hmn.trans), h.binary⟩

/-- The two components can be exchanged. -/
theorem symm (h : IsPartialIso n R) : IsPartialIso n (Prod.swap ⁻¹' R) :=
  ⟨fun _ hp => (h.unary hp).imp And.symm fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩,
    fun _ hp _ hq => have h := h.binary hp hq; ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩

/-- Let `q` be a pair in the finite partial isomorphism `R`, and let `x` be an element of the
`E₂`-class of `q.1` that is not the first component of a pair in `R`. Then the `E₂`-class of `q.2`
contains an element that is not the second component of a pair in `R`, and that is marked if and
only if `x` is marked. We omit the last condition if the number of the `E₁`-class of `x` is not
smaller than `n`. If `x` is not marked, then this is clear, because every `E₂`-class contains
infinitely many elements that are not marked. If `x` is marked, then the two classes contain the
same finite number of marked elements, and `R` gives a bijection between those that occur in `R`.
-/
theorem exists_new (h : IsPartialIso n R) (hR : R.Finite) {x : Point} (hx : ∀ y, (x, y) ∉ R)
    {q : Point × Point} (hq : q ∈ R) (hxq : E₂ Point x q.1) :
    ∃ u, (x.i < n → (x.u ≤ x.a ↔ u ≤ q.2.a)) ∧
      ∀ p ∈ R, (⟨q.2.i, q.2.a, q.2.r, u, q.2.a_le⟩ : Point) ≠ p.2 := by
  have hq' := h.unary hq
  simp only [e₂_iff] at hxq
  by_cases hxu : x.i < n ∧ x.u ≤ x.a
  · by_contra! H
    -- Every marked element in the class of `q.2` is the second component of a pair `f u` in `R`.
    have H' (u : Fin (x.a + 1)) : ∃ p ∈ R, (⟨q.2.i, q.2.a, q.2.r, u, q.2.a_le⟩ : Point) = p.2 :=
      H u fun _ => by grind
    choose f hf hfu using H'
    have key (u : Fin (x.a + 1)) : (f u).1.i = x.i ∧ (f u).1.a = x.a ∧ (f u).1.r = x.r ∧
        (f u).1.u < x.a + 1 := by
      have h₁ := (h.binary hq (hf u)).2.2
      have h₂ := h.unary (hf u)
      simp only [e₂_iff, ← hfu] at h₁ h₂
      grind
    -- The first components of these pairs are pairwise different marked elements in the class of
    -- `x`. So all marked elements of this class occur among them, in particular `x`.
    have hinj : Function.Injective
        fun u : Fin (x.a + 1) => (⟨(f u).1.u, (key u).2.2.2⟩ : Fin (x.a + 1)) := by
      intro u v huv
      have h₁ : (f u).1 = (f v).1 := Point.ext ((key u).1.trans (key v).1.symm)
        ((key u).2.1.trans (key v).2.1.symm) ((key u).2.2.1.trans (key v).2.2.1.symm)
        (congrArg Fin.val huv)
      have h₂ := (h.binary (hf u) (hf v)).1.1 h₁
      rw [← hfu, ← hfu] at h₂
      exact Fin.ext (congrArg Point.u h₂)
    obtain ⟨u, hu⟩ := Finite.injective_iff_surjective.1 hinj ⟨x.u, by omega⟩
    have hfx : (f u).1 = x :=
      Point.ext (key u).1 (key u).2.1 (key u).2.2.1 (congrArg Fin.val hu)
    exact hx (f u).2 (hfx ▸ hf u)
  · obtain ⟨B, hB⟩ := (hR.image fun p => p.2.u).bddAbove
    refine ⟨max (B + 1) (q.2.a + 1), by grind, fun p hp hup => ?_⟩
    have h₁ : p.2.u ≤ B := hB ⟨p, hp, rfl⟩
    have h₂ : max (B + 1) (q.2.a + 1) = p.2.u := congrArg Point.u hup
    omega

/-- A finite partial isomorphism `R` can be extended to one more element `x`. If `x` does not occur
in `R`, then we choose the corresponding element `y` as follows. If some element of the `E₂`-class
of `x` occurs in `R`, then we choose `y` in the corresponding `E₂`-class. Otherwise we choose `y` in
a new `E₂`-class. If the number of the `E₁`-class of `x` is smaller than `n`, then `y` belongs to
the same `E₁`-class. If not, then `y` belongs to the `E₁`-class that corresponds to the one of `x`,
or to a new `E₁`-class if no element of the `E₁`-class of `x` occurs in `R`. -/
theorem exists_insert (h : IsPartialIso n R) (hR : R.Finite) (x : Point) :
    ∃ y, IsPartialIso n (insert (x, y) R) := by
  by_cases h₀ : ∃ y, (x, y) ∈ R
  · obtain ⟨y, hy⟩ := h₀
    exact ⟨y, by rwa [insert_eq_of_mem hy]⟩
  push Not at h₀
  suffices H : ∃ y, ((n ≤ x.i ∧ n ≤ y.i) ∨ (x.i = y.i ∧ x.a = y.a ∧ (x.u ≤ x.a ↔ y.u ≤ y.a))) ∧
      ∀ q ∈ R, y ≠ q.2 ∧ (E₁ Point x q.1 ↔ E₁ Point y q.2) ∧ (E₂ Point x q.1 ↔ E₂ Point y q.2) by
    obtain ⟨y, hy, hy'⟩ := H
    have hx (q) (hq : q ∈ R) : x ≠ q.1 := fun hxq => h₀ q.2 (hxq ▸ hq)
    refine ⟨y, ?_, ?_⟩
    · rintro p (rfl | hp)
      exacts [hy, h.unary hp]
    · rintro p (rfl | hp) q (rfl | hq)
      · simp
      · exact ⟨iff_of_false (hx q hq) (hy' q hq).1, (hy' q hq).2⟩
      · refine ⟨iff_of_false (hx p hp).symm (hy' p hp).1.symm, ?_⟩
        have := (hy' p hp).2
        simp only [e₁_iff, e₂_iff] at this ⊢
        grind
      · exact h.binary hp hq
  by_cases h₂ : ∃ q ∈ R, E₂ Point x q.1
  · obtain ⟨q, hq, hxq⟩ := h₂
    obtain ⟨u, hu, hu'⟩ := h.exists_new hR h₀ hq hxq
    have hq' := h.unary hq
    simp only [e₂_iff] at hxq
    refine ⟨_, ?_, fun p hp => ⟨hu' p hp, ?_⟩⟩
    · grind
    · have := h.binary hq hp
      simp only [e₁_iff, e₂_iff] at *
      grind
  · push Not at h₂
    obtain ⟨B, hB⟩ : ∃ B, ∀ q ∈ R, q.2.i < B ∧ q.2.r < B := by
      obtain ⟨B, hB⟩ := (hR.image fun q => q.2.i + q.2.r).bddAbove
      refine ⟨B + 1, fun q hq => ?_⟩
      have : q.2.i + q.2.r ≤ B := hB ⟨q, hq, rfl⟩
      omega
    by_cases hx : x.i < n
    · refine ⟨⟨x.i, x.a, B, x.u, x.a_le⟩, by simp, fun q hq => ?_⟩
      have := h.unary hq
      have := hB q hq
      have := h₂ q hq
      simp only [e₁_iff, e₂_iff, Point.ext_iff, ne_eq] at *
      grind
    · obtain ⟨i, hi, hi'⟩ : ∃ i ≥ n, ∀ q ∈ R, x.i = q.1.i ↔ i = q.2.i := by
        by_cases h₁ : ∃ q ∈ R, x.i = q.1.i
        · obtain ⟨q, hq, hxq⟩ := h₁
          have := h.unary hq
          refine ⟨q.2.i, by grind, fun p hp => ?_⟩
          have := (h.binary hq hp).2.1
          simp only [e₁_iff] at this
          grind
        · exact ⟨max B n, le_max_right _ _, fun q hq => by have := hB q hq; grind⟩
      refine ⟨⟨i, 0, B, 0, i.zero_le⟩, by grind, fun q hq => ?_⟩
      have := hB q hq
      have := h₂ q hq
      have := hi' q hq
      simp only [e₁_iff, e₂_iff, Point.ext_iff, ne_eq] at *
      grind

end IsPartialIso

/-- For every formula there is a number `n` such that the formula is preserved by all finite partial
isomorphisms for the bound `n`. -/
theorem exists_forall_isPartialIso {α : Type*} {k : ℕ} (φ : lang.BoundedFormula α k) :
    ∃ n, ∀ R : Set (Point × Point), R.Finite → IsPartialIso n R →
      ∀ (v w : α → Point) (xs ys : Fin k → Point), (∀ s, (v s, w s) ∈ R) →
        (∀ s, (xs s, ys s) ∈ R) → (φ.Realize v xs ↔ φ.Realize w ys) := by
  -- The only terms are the variables.
  have mem {R : Set (Point × Point)} {k : ℕ} {v w : α → Point} {xs ys : Fin k → Point}
      (hv : ∀ s, (v s, w s) ∈ R) (hx : ∀ s, (xs s, ys s) ∈ R) (t : lang.Term (α ⊕ Fin k)) :
      (t.realize (Sum.elim v xs), t.realize (Sum.elim w ys)) ∈ R := by
    cases t with
    | var s => exact s.rec hv hx
    | func f => exact f.elim
  induction φ with
  | falsum => exact ⟨0, fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    exact ⟨0, fun R _ hR v w xs ys hv hx => (hR.binary (mem hv hx t₁) (mem hv hx t₂)).1⟩
  | rel r ts =>
    cases r with
    | eqv₁ =>
      exact ⟨0, fun R _ hR v w xs ys hv hx =>
        (hR.binary (mem hv hx (ts 0)) (mem hv hx (ts 1))).2.1⟩
    | eqv₂ =>
      exact ⟨0, fun R _ hR v w xs ys hv hx =>
        (hR.binary (mem hv hx (ts 0)) (mem hv hx (ts 1))).2.2⟩
    | mark i =>
      refine ⟨i + 1, fun R _ hR v w xs ys hv hx => ?_⟩
      have := hR.unary (mem hv hx (ts 0))
      change (_ = i ∧ _ ≤ _) ↔ (_ = i ∧ _ ≤ _)
      grind
  | imp φ ψ ih₁ ih₂ =>
    obtain ⟨n₁, h₁⟩ := ih₁
    obtain ⟨n₂, h₂⟩ := ih₂
    exact ⟨max n₁ n₂, fun R hR hR' v w xs ys hv hx =>
      imp_congr (h₁ R hR (hR'.mono (le_max_left _ _)) v w xs ys hv hx)
        (h₂ R hR (hR'.mono (le_max_right _ _)) v w xs ys hv hx)⟩
  | all φ ih =>
    obtain ⟨n, ih⟩ := ih
    refine ⟨n, fun R hR hR' v w xs ys hv hx => ?_⟩
    have key {x y : Point} (h : IsPartialIso n (insert (x, y) R)) :
        φ.Realize v (Fin.snoc xs x) ↔ φ.Realize w (Fin.snoc ys y) := by
      refine ih _ (hR.insert _) h _ _ _ _ (fun s => .inr (hv s)) (Fin.lastCases ?_ fun s => ?_)
      · simp
      · simpa using Or.inr (hx s)
    simp only [BoundedFormula.realize_all]
    refine ⟨fun H y => ?_, fun H x => ?_⟩
    · obtain ⟨x, hxy⟩ := hR'.symm.exists_insert (hR.preimage Prod.swap_injective.injOn) y
      refine (key ?_).1 (H x)
      convert hxy.symm using 1
      ext ⟨a, b⟩
      simp [and_comm]
    · obtain ⟨y, hxy⟩ := hR'.exists_insert hR x
      exact (key hxy).2 (H y)

variable {ι : Type} [Finite ι]

/-- Quantifier elimination in the structure `P0077.Point`: two tuples that satisfy the same basic
formulas for a sufficiently large bound `n` are the two components of a partial isomorphism. -/
theorem exists_forall_realize_iff_point (φ : lang.Formula ι) :
    ∃ n, ∀ c d : ι → Point, (∀ δ : BasicFormula ι n, δ.Holds c ↔ δ.Holds d) →
      (φ.Realize c ↔ φ.Realize d) := by
  obtain ⟨n, hn⟩ := exists_forall_isPartialIso φ
  refine ⟨n, fun c d h => hn (range fun s => (c s, d s)) (finite_range _) ⟨?_, ?_⟩ c d _ _
    (fun s => ⟨s, rfl⟩) (fun s => s.elim0)⟩
  · rintro _ ⟨s, rfl⟩
    have h₁ (i a : Fin n) : (c s).i = i ∧ (c s).a = a ↔ (d s).i = i ∧ (d s).a = a := by
      have := h (.count i a s)
      simp only [BasicFormula.Holds] at this
      rw [ncard_mark_point, ncard_mark_point] at this
      grind
    have h₂ (i : Fin n) : c s ∈ P Point i ↔ d s ∈ P Point i := h (.mark i s)
    have := (c s).a_le
    have := (d s).a_le
    simp only [mem_P] at h₂ ⊢
    by_cases hc : (c s).i < n
    · have := h₁ ⟨_, hc⟩ ⟨(c s).a, by omega⟩
      have := h₂ ⟨_, hc⟩
      grind
    · by_cases hd : (d s).i < n
      · have := h₁ ⟨_, hd⟩ ⟨(d s).a, by omega⟩
        grind
      · grind
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨h (.eq s t), h (.eqv₁ s t), h (.eqv₂ s t)⟩

/-- **Quantifier elimination.** For every formula `φ` there is a number `n` such that in all models
of the theory the truth of `φ(c)` depends only on the truth of the basic formulas with the bound `n`
for the tuple `c`. -/
theorem exists_forall_realize_iff (φ : lang.Formula ι) :
    ∃ n, ∀ (N : Type*) [lang.Structure N] [N ⊨ theory] (c d : ι → N),
      (∀ δ : BasicFormula ι n, δ.Holds c ↔ δ.Holds d) → (φ.Realize c ↔ φ.Realize d) := by
  obtain ⟨n, hn⟩ := exists_forall_realize_iff_point φ
  refine ⟨n, fun N _ _ c d h => ?_⟩
  obtain ⟨e, he⟩ := (elementarilyEquivalent_point N).symm.exists_forall_realize_iff
    (fun k : Option (BasicFormula ι n) × Bool =>
      (k.1.elim φ BasicFormula.toFormula).relabel (bif k.2 then Sum.inl else Sum.inr))
    (Sum.elim c d)
  have h₁ (δ : BasicFormula ι n) : δ.Holds (e ∘ Sum.inl) ↔ δ.Holds c := by
    simpa [BasicFormula.realize_toFormula] using he (some δ, true)
  have h₂ (δ : BasicFormula ι n) : δ.Holds (e ∘ Sum.inr) ↔ δ.Holds d := by
    simpa [BasicFormula.realize_toFormula] using he (some δ, false)
  have h₃ : φ.Realize (e ∘ Sum.inl) ↔ φ.Realize c := by simpa using he (none, true)
  have h₄ : φ.Realize (e ∘ Sum.inr) ↔ φ.Realize d := by simpa using he (none, false)
  exact h₃.symm.trans ((hn _ _ fun δ => (h₁ δ).trans ((h δ).trans (h₂ δ).symm)).trans h₄)

/-! ### Basic formulas in one variable -/

namespace BasicFormula

variable {N : Type*} [lang.Structure N] {l n : ℕ}

/-- To show that all sets that are defined by a basic formula in one variable `x` with parameters
have some property, it suffices to consider the empty set, the whole model, the classes of the three
equivalence relations, and the sets that are defined by basic formulas without parameters. -/
theorem induction_unary (hN : IsMarked N) {motive : Set N → Prop}
    (const : ∀ p : Prop, motive {_x | p}) (eq : ∀ y, motive {x | x = y})
    (eqv₁ : ∀ y, motive {x | E₁ N x y}) (eqv₂ : ∀ y, motive {x | E₂ N x y})
    (mark : ∀ i, motive (P N i))
    (count : ∀ i a, motive {x | {y | y ∈ P N i ∧ E₂ N x y}.ncard = a + 1})
    (b : Fin l → N) (δ : BasicFormula (Fin 1 ⊕ Fin l) n) :
    motive {x | δ.Holds (Sum.elim ![x] b)} := by
  have key (R : N → N → Prop) (hR : Equivalence R) (h : ∀ y, motive {x | R x y}) :
      ∀ s t, motive {x | R (Sum.elim ![x] b s) (Sum.elim ![x] b t)} := by
    rintro (s | s) (t | t)
    · simpa [Subsingleton.elim s t, hR.refl] using const True
    · simpa [Subsingleton.elim s 0] using h (b t)
    · have (x : N) : R (b s) x ↔ R x (b s) := ⟨hR.symm, hR.symm⟩
      simpa [Subsingleton.elim t 0, this] using h (b s)
    · exact const (R (b s) (b t))
  cases δ with
  | eq s t => exact key _ eq_equivalence eq s t
  | eqv₁ s t => exact key _ hN.equivalence₁ eqv₁ s t
  | eqv₂ s t => exact key _ hN.equivalence₂ eqv₂ s t
  | mark i s =>
    rcases s with s | s
    · simpa [Holds, Subsingleton.elim s 0] using mark i
    · exact const (b s ∈ P N i)
  | count i a s =>
    rcases s with s | s
    · simpa [Holds, Subsingleton.elim s 0] using count i a
    · exact const ({y | y ∈ P N i ∧ E₂ N (b s) y}.ncard = a + 1)

end BasicFormula

/-! ### Weak VC-minimality -/

/-- Two classes of an equivalence relation are equal or disjoint. So they are not independent. -/
theorem not_crosses_of_equivalence {X : Type*} {R : X → X → Prop} (hR : Equivalence R) (y z : X) :
    ¬ {x | R x y}.Crosses {x | R x z} := by
  rw [not_crosses_iff]
  by_cases h : R y z
  · exact Or.inr (Or.inl fun x hx => hR.trans hx h)
  · exact Or.inl (disjoint_left.2 fun x hx hx' => h (hR.trans (hR.symm hx) hx'))

/-- **The theory is weakly VC-minimal.** -/
theorem isWeaklyVCMinimal : theory.IsWeaklyVCMinimal := by
  intro M _ _ _ D hD
  obtain ⟨l, φ, b, rfl⟩ := hD.exists_eq_unarySet
  obtain ⟨n, hn⟩ := exists_forall_realize_iff φ
  refine BooleanSubalgebra.closure_le.2 ?_ (BooleanSubalgebra.mem_closure_range_of_forall
    (E := fun δ : BasicFormula (Fin 1 ⊕ Fin l) n => {x | δ.Holds (Sum.elim ![x] b)})
    fun x y h => hn M _ _ h)
  rintro _ ⟨δ, rfl⟩
  have key {l n : ℕ} (δ : BasicFormula (Fin 1 ⊕ Fin l) n) (b : Fin l → M)
      (hδ : ∀ (N : Type) [lang.Structure N] [N ⊨ theory] (b c : Fin l → N),
        ¬ {x | δ.Holds (Sum.elim ![x] b)}.Crosses {x | δ.Holds (Sum.elim ![x] c)}) :
      {x | δ.Holds (Sum.elim ![x] b)} ∈ BooleanSubalgebra.closure
        {A | ∃ (n : ℕ) (φ : lang.Formula (Fin 1 ⊕ Fin n)),
          theory.IndependenceDimensionLEOne φ ∧ ∃ b : Fin n → M, A = φ.unarySet b} := by
    have h (N : Type) [lang.Structure N] (b : Fin l → N) :
        {x | δ.Holds (Sum.elim ![x] b)} = δ.toFormula.unarySet b :=
      Set.ext fun x => (δ.realize_toFormula _).symm
    refine BooleanSubalgebra.subset_closure ⟨l, δ.toFormula, fun N _ _ _ b c => ?_, b, h M b⟩
    rw [← h, ← h]
    exact hδ N b c
  refine δ.induction_unary (isMarked M) (fun p => ?_) (fun y => ?_) (fun y => ?_) (fun y => ?_)
    (fun i => ?_) (fun i a => ?_) b
  · by_cases hp : p
    · have h : {_x : M | p} = ⊤ := by simp [hp]
      exact h ▸ BooleanSubalgebra.top_mem
    · have h : {_x : M | p} = ⊥ := by simp [hp]
      exact h ▸ BooleanSubalgebra.bot_mem
  · exact key (n := 0) (.eq (.inl 0) (.inr 0)) ![y] fun N _ _ b c =>
      not_crosses_of_equivalence eq_equivalence _ _
  · exact key (n := 0) (.eqv₁ (.inl 0) (.inr 0)) ![y] fun N _ _ b c =>
      not_crosses_of_equivalence (isMarked N).equivalence₁ _ _
  · exact key (n := 0) (.eqv₂ (.inl 0) (.inr 0)) ![y] fun N _ _ b c =>
      not_crosses_of_equivalence (isMarked N).equivalence₂ _ _
  · exact key (.mark (Fin.last i) (.inl 0)) ![] fun N _ _ b c => not_crosses_self _
  · exact key (n := i + a + 1) (.count ⟨i, by omega⟩ ⟨a, by omega⟩ (.inl 0)) ![]
      fun N _ _ b c => not_crosses_self _

/-! ### Convex orderability -/

/-- For every linear order on `X` and every function `f` on `X` there is a new linear order on `X`
such that the intersections of the old convex sets with the fibres of `f` are convex. We compare the
values of `f` first, for any linear order of these values, and then use the old order. -/
theorem exists_linearOrder_fiber {X A : Type*} (o : LinearOrder X) (f : X → A) :
    ∃ o' : LinearOrder X, ∀ C : Set X, @OrdConnected X o.toPartialOrder.toPreorder C →
      ∀ a, @OrdConnected X o'.toPartialOrder.toPreorder {x ∈ C | f x = a} := by
  obtain ⟨oA, -⟩ := exists_wellFoundedLT A
  refine ⟨LinearOrder.lift' (fun x => (toLex (f x, x) : A ×ₗ X))
    fun x y h => congrArg (fun p => (ofLex p).2) h, fun C hC a =>
      @OrdConnected.mk X (_) _ fun x hx z hz y hy => ?_⟩
  have h₁ : f x < f y ∨ f x = f y ∧ x ≤ y := Prod.Lex.toLex_le_toLex.1 hy.1
  have h₂ : f y < f z ∨ f y = f z ∧ y ≤ z := Prod.Lex.toLex_le_toLex.1 hy.2
  rw [hx.2] at h₁
  rw [hz.2] at h₂
  have h₃ : f y = a := by grind
  simp only [h₃, lt_irrefl, true_and, false_or] at h₁ h₂
  exact ⟨hC.out hx.1 hz.1 ⟨h₁, h₂⟩, h₃⟩

/-- The same for the classes of an equivalence relation. -/
theorem exists_linearOrder_class {X : Type*} (o : LinearOrder X) {R : X → X → Prop}
    (hR : Equivalence R) :
    ∃ o' : LinearOrder X, ∀ C : Set X, @OrdConnected X o.toPartialOrder.toPreorder C →
      ∀ y, @OrdConnected X o'.toPartialOrder.toPreorder {x ∈ C | R x y} := by
  obtain ⟨o', h⟩ := exists_linearOrder_fiber o fun x => {z | R x z}
  have key (x y : X) : {z | R x z} = {z | R y z} ↔ R x y :=
    ⟨fun h => hR.symm ((Set.ext_iff.1 h x).1 (hR.refl x)),
      fun h => Set.ext fun _ => ⟨hR.trans (hR.symm h), hR.trans h⟩⟩
  exact ⟨o', fun C hC y => by simpa only [key] using h C hC {z | R y z}⟩

/-- Every model has a linear order such that all sets that are defined by a basic formula in one
variable with parameters meet the union of the sets `Pᵢ`, and also its complement, in a convex set.
The order compares the following data of two elements, one after the other: whether they lie in one
of the sets `Pᵢ`, their `E₁`-classes, the numbers of elements of the sets `Pᵢ` in their
`E₂`-classes, their `E₂`-classes, and the elements themselves. -/
theorem IsMarked.exists_linearOrder {N : Type*} [lang.Structure N] (hN : IsMarked N) :
    ∃ _ : LinearOrder N, ∀ (l n : ℕ) (b : Fin l → N) (δ : BasicFormula (Fin 1 ⊕ Fin l) n),
      ({x | δ.Holds (Sum.elim ![x] b)} ∩ ⋃ i, P N i).OrdConnected ∧
        ({x | δ.Holds (Sum.elim ![x] b)} \ ⋃ i, P N i).OrdConnected := by
  obtain ⟨m, hm⟩ : ∃ m : N → ℕ, ∀ x, m x = {y | (∃ i, y ∈ P N i) ∧ E₂ N x y}.ncard :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨o₀, -⟩ := exists_wellFoundedLT N
  obtain ⟨o₁, h₁⟩ := exists_linearOrder_class o₀ hN.equivalence₂
  obtain ⟨o₂, h₂⟩ := exists_linearOrder_fiber o₁ m
  obtain ⟨o₃, h₃⟩ := exists_linearOrder_class o₂ hN.equivalence₁
  obtain ⟨o₄, h₄⟩ := exists_linearOrder_fiber o₃ fun x => ∃ i, x ∈ P N i
  have hconst (o : LinearOrder N) (p : Prop) :
      @OrdConnected N o.toPartialOrder.toPreorder {_x | p} :=
    @OrdConnected.mk N _ _ fun _ hx _ _ _ _ => hx
  have hm₂ {x y : N} (h : E₂ N x y) : m x = m y := by
    rw [hm, hm]
    congr 1 with z
    exact and_congr_right fun _ =>
      ⟨hN.equivalence₂.trans (hN.equivalence₂.symm h), hN.equivalence₂.trans h⟩
  have hm₁ {i : ℕ} {x y : N} (hy : y ∈ P N i) (h : E₁ N x y) :
      {z | z ∈ P N i ∧ E₂ N x z}.ncard = m x := by
    rw [hm]
    congr 1 with z
    refine ⟨fun hz => ⟨⟨i, hz.1⟩, hz.2⟩, fun ⟨⟨j, hj⟩, hz⟩ => ⟨?_, hz⟩⟩
    obtain rfl := hN.eq_of_eqv hj hy
      (hN.equivalence₁.trans (hN.equivalence₁.symm (hN.le hz)) h)
    exact hj
  suffices H : ∀ (l n : ℕ) (b : Fin l → N) (δ : BasicFormula (Fin 1 ⊕ Fin l) n) (p : Prop),
      @OrdConnected N o₄.toPartialOrder.toPreorder
        {x ∈ {x | δ.Holds (Sum.elim ![x] b)} | (∃ i, x ∈ P N i) = p} by
    refine ⟨o₄, fun l n b δ => ⟨?_, ?_⟩⟩
    · convert H l n b δ True using 1
      ext x
      simp
    · convert H l n b δ False using 1
      ext x
      simp
  refine fun l n b δ => δ.induction_unary hN (motive := fun A => ∀ p,
    @OrdConnected N o₄.toPartialOrder.toPreorder {x ∈ A | (∃ i, x ∈ P N i) = p})
    (fun p => ?_) (fun y => ?_) (fun y => ?_) (fun y => ?_) (fun i => ?_) (fun i a => ?_) b
  · exact h₄ _ (hconst o₃ p)
  · refine h₄ _ ?_
    convert h₃ _ (h₂ _ (h₁ {y} (@ordConnected_singleton N o₀.toPartialOrder y) y) (m y)) y using 1
    ext x
    refine ⟨?_, fun h => h.1.1.1⟩
    rintro rfl
    exact ⟨⟨⟨rfl, hN.equivalence₂.refl x⟩, rfl⟩, hN.equivalence₁.refl x⟩
  · refine h₄ _ ?_
    convert h₃ _ (hconst o₂ True) y using 1
    ext x
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  · refine h₄ _ ?_
    convert h₃ _ (h₂ _ (h₁ _ (hconst o₀ True) y) (m y)) y using 1
    ext x
    exact ⟨fun h => ⟨⟨⟨trivial, h⟩, hm₂ h⟩, hN.le h⟩, fun h => h.1.1.2⟩
  · intro p
    obtain ⟨y, -, hy⟩ := hN.exists_classes i.zero_le 1
    convert h₄ _ (h₃ _ (hconst o₂ p) (y 0)) p using 1
    ext x
    refine ⟨fun ⟨hx, hp⟩ => ⟨⟨hp.mp ⟨i, hx⟩, hN.eqv_of_mem hx (hy 0).1⟩, hp⟩, ?_⟩
    rintro ⟨⟨h, hx⟩, hp⟩
    obtain ⟨j, hj⟩ := hp.mpr h
    obtain rfl := hN.eq_of_eqv hj (hy 0).1 hx
    exact ⟨hj, hp⟩
  · refine h₄ _ ?_
    obtain ⟨y, -, hy⟩ := hN.exists_classes i.zero_le 1
    convert h₃ _ (h₂ _ (hconst o₁ True) (a + 1)) (y 0) using 1
    ext x
    refine ⟨fun hx => ?_, fun ⟨⟨_, h⟩, hx⟩ => (hm₁ (hy 0).1 hx).trans h⟩
    obtain ⟨z, hz, hxz⟩ : {y | y ∈ P N i ∧ E₂ N x y}.Nonempty :=
      nonempty_of_ncard_ne_zero (hx.trans_ne a.succ_ne_zero)
    have h : E₁ N x (y 0) := hN.equivalence₁.trans (hN.le hxz) (hN.eqv_of_mem hz (hy 0).1)
    exact ⟨⟨trivial, (hm₁ (hy 0).1 h).symm.trans hx⟩, h⟩

/-- **The theory is convexly orderable.** -/
theorem isConvexlyOrderable : theory.IsConvexlyOrderable := by
  intro M _ _ _
  obtain ⟨o, ho⟩ := (isMarked M).exists_linearOrder
  refine ⟨o, fun l φ => ?_⟩
  obtain ⟨n, hn⟩ := exists_forall_realize_iff φ
  let A (b : Fin l → M) (δ : BasicFormula (Fin 1 ⊕ Fin l) n) : Set M :=
    {x | δ.Holds (Sum.elim ![x] b)}
  refine ⟨4 ^ Nat.card (BasicFormula (Fin 1 ⊕ Fin l) n ⊕ BasicFormula (Fin 1 ⊕ Fin l) n),
    fun b => exists_finset_ordConnected_of_forall
      (C := Sum.elim (fun δ => A b δ ∩ ⋃ i, P M i) fun δ => A b δ \ ⋃ i, P M i)
      (Sum.rec (fun δ => (ho l n b δ).1) fun δ => (ho l n b δ).2)
      fun x y h => hn M _ _ fun δ => ?_⟩
  have h₁ : x ∈ A b δ ∩ ⋃ i, P M i ↔ y ∈ A b δ ∩ ⋃ i, P M i := h (.inl δ)
  have h₂ : x ∈ A b δ \ ⋃ i, P M i ↔ y ∈ A b δ \ ⋃ i, P M i := h (.inr δ)
  change x ∈ A b δ ↔ y ∈ A b δ
  grind

end P0077
