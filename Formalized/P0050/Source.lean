module

public import Formalized.Common.Indiscernible
public import Formalized.P0050
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.IsLUB

/-!
# P0050: the question and the answer in the terms of Guingona and Hill

The file `Formalized.P0050` answers Open Question 1.3 of V. Guingona and C. D. Hill, *On
Vapnik–Chervonenkis density over indiscernible sequences*, Math. Log. Q. 60 (2014), 59–65,
arXiv:1108.2554. It uses the definitions of VC-density and dp-rank in `Formalized.Common.DpRank`.
These definitions speak about all models of a theory, and the dp-rank is defined by patterns of
formulas. Guingona and Hill define both notions in a monster model, and the dp-rank by indiscernible
sequences. In this file we write down the definitions as in their paper, we prove that they agree
with those in `Formalized.Common.DpRank`, and we state the answer in the terms of their paper.

## The definitions

Let `𝕄` be a monster model of a complete theory `T`, and let `p(x)` be a partial type.

* `P0050.Source.typesConsistentWith p φ B`: the set `S_φ(B) ∩ [p]` of all `φ`-types over the set `B`
  that are consistent with `p`. They are the maximal sets of formulas `φ(x; b)` and `¬φ(x; b)` with
  `b ∈ B` that are consistent with `p`.
* `P0050.Source.VCDensityLE 𝕄 p φ r`: the formula `φ(x; y)` has VC-density at most the real number
  `r` with respect to `p`. This is Definition 1.1 of the paper.
* `P0050.Source.DpRankLE 𝕄 p n`: the partial type `p` has dp-rank at most `n`. This is Definition
  2.1 of the paper.

They differ from the text of the paper in two points.

* The paper requires the inequality `|S_φ(B) ∩ [p]| ≤ K * |B| ^ r` for all finite sets `B`. Here `B`
  is not empty. For the empty set and `r > 0` the right side is zero, but the left side is one,
  because the empty type is consistent with `p`, unless `p` itself is inconsistent.
* The paper does not exclude partial types with parameters. Here `p` is a set of formulas without
  parameters. This is no restriction for the question, because parameters can be added to the
  language as new constants, and the question is about all complete theories.

A monster model is a `κ`-saturated and strongly `κ`-homogeneous model
(`FirstOrder.Language.IsMonster`), where `κ` is an arbitrary uncountable cardinal.

## Main results

* `P0050.Source.hasVCDensityLEOn_iff` and `P0050.Source.dpRankLE_iff`: the definitions of the paper
  agree with those in `Formalized.Common.DpRank`. For this it is enough that `𝕄` is saturated.
* `P0050.Source.dpRankLE_of_vcDensityLE`: Proposition 1.4 of the paper. If all formulas have
  VC-density at most `n` with respect to `p`, then `p` has dp-rank at most `n`.
* `P0050.Source.dpRankLE_zero_iff`: for `n = 0` the converse is true.
* `P0050.Source.exists_counterexample`: for `n = 1` the converse is false in every monster model of
  the theory of graphs that is constructed in `Formalized.P0050`.
* `P0050.Source.open_question_1_3` and `P0050.Source.open_question_1_3_dpMinimal`: the answer to the
  question, and the answer to the question about dp-minimal theories.

## The proofs

*VC-density.* The members of `S_φ(B) ∩ [p]` are the `φ`-types over `B` of the realizations of `p` in
`𝕄`. A finite set of tuples in an arbitrary model of `T` can be copied to `𝕄`, because `𝕄` is
saturated, and the number of types does not become smaller.

*dp-rank.* It is known that the two definitions agree. Guingona and Hill refer to P. Simon, *Lecture
notes on NIP theories* (2012), Proposition 4.20, and *On dp-minimal ordered structures*, J. Symbolic
Logic 76 (2011), 448–460, Lemma 1.4. Here is the idea of the proof below.

Let `b` be an indiscernible sequence, indexed by the rational numbers, and let `a` be a realization
of `p`. Let `C` be the set of all real numbers near which the type of `b i` over `a` changes. If `C`
has at most `n` elements, then `C` is the set that we need. Otherwise, near each of `n + 1` elements
of `C` some formula `φₖ(x; y)` changes its truth value. There we choose a sequence of pairs of
rational numbers such that the two truth values are different only in the pair with the number `j₀`.
Since `b` is indiscernible, we can move all these pairs to fixed places, for every choice of the
numbers `j₀`. So the formulas `¬(φₖ(x; y) ↔ φₖ(x; y'))` form a pattern of depth `n + 1`.

Conversely, suppose that there is such a pattern. By Ramsey's theorem and the compactness theorem
there is an indiscernible sequence that looks like the sequence of the columns of the pattern
(`FirstOrder.Language.IsSaturated.exists_isIndiscernibleSeq'`). Some realization `a` of `p`
satisfies the formula with the number `k` only at the place `k` of this sequence, for `k = 0, …, n`.
Then every set `C` as in Definition 2.1 contains the numbers `0, …, n`.
-/

@[expose] public section

universe u v w

open Cardinal Filter Set FirstOrder FirstOrder.Language
open scoped Topology

namespace P0050.Source

/-! ### The definitions of the paper -/

section Definitions

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {l m : ℕ}

/-- The formula `φ(x; b)`, where `b` is a tuple of elements of `𝕄`. It is a formula in the language
with new constants for the elements of `𝕄`. -/
noncomputable def inst (φ : L.Formula (Fin l ⊕ Fin m)) (b : Fin m → 𝕄) : L[[𝕄]].Formula (Fin l) :=
  ((L.lhomWithConstants 𝕄).onFormula φ).subst (Sum.elim Term.var fun i => (L.con (b i)).term)

/-- The set `{φ(x; b) : b ∈ B} ∪ {¬φ(x; b) : b ∈ B}`. -/
noncomputable def instances (φ : L.Formula (Fin l ⊕ Fin m)) (B : Set (Fin m → 𝕄)) :
    Set (L[[𝕄]].Formula (Fin l)) :=
  inst φ '' B ∪ (fun b => (inst φ b).not) '' B

/-- The set `S_φ(B) ∩ [p]` of all **`φ`-types over `B` that are consistent with the partial type
`p(x)`**: all maximal subsets of `{φ(x; b) : b ∈ B} ∪ {¬φ(x; b) : b ∈ B}` that are consistent with
`p(x)`. We use this for finite sets `B` and saturated structures `𝕄`. In this case a set `S` of such
formulas is consistent with `p(x)` if and only if some tuple `a` in `𝕄` satisfies all formulas in
`p` and in `S`. This is how consistency is expressed here. -/
def typesConsistentWith (p : Set (L.Formula (Fin l))) (φ : L.Formula (Fin l ⊕ Fin m))
    (B : Set (Fin m → 𝕄)) : Set (Set (L[[𝕄]].Formula (Fin l))) :=
  {S | Maximal (fun S => S ⊆ instances φ B ∧
    ∃ a : Fin l → 𝕄, (∀ χ ∈ p, χ.Realize a) ∧ ∀ ψ ∈ S, ψ.Realize a) S}

variable (𝕄) in
/-- **Definition 1.1 of Guingona and Hill.** Let `r` be a real number. The formula `φ(x; y)` has
**VC-density at most `r` with respect to `p(x)`** if there is a real number `K` such that
`|S_φ(B) ∩ [p]| ≤ K * |B| ^ r` for all finite nonempty sets `B` of tuples in the monster model `𝕄`.
The set `S_φ(B) ∩ [p]` is finite (`P0050.Source.finite_typesConsistentWith`), so `Set.ncard` is the
number of its elements. -/
def VCDensityLE (p : Set (L.Formula (Fin l))) (φ : L.Formula (Fin l ⊕ Fin m)) (r : ℝ) : Prop :=
  ∃ K : ℝ, ∀ B : Finset (Fin m → 𝕄), B.Nonempty →
    ((typesConsistentWith p φ (B : Set (Fin m → 𝕄))).ncard : ℝ) ≤ K * (B.card : ℝ) ^ r

/-- The relation `i ∼_C j` between rational numbers, where `C` is a set of real numbers: for all
`c ∈ C` we have `c ≤ i` if and only if `c ≤ j`, and `i ≤ c` if and only if `j ≤ c`. -/
def SameCut (C : Set ℝ) (i j : ℚ) : Prop :=
  ∀ c ∈ C, (c ≤ i ↔ c ≤ j) ∧ (i ≤ c ↔ j ≤ c)

variable (𝕄) in
/-- **Definition 2.1 of Guingona and Hill.** The partial type `p(x)` has **dp-rank at most `n`** if
for all realizations `a` of `p` in the monster model `𝕄` and all indiscernible sequences
`(b i : i ∈ ℚ)` of tuples there is a set `C` of at most `n` real numbers such that `b i` and `b j`
have the same type over `a` whenever `i ∼_C j`.

Here the tuples `b i` are finite. If `𝕄` is `κ`-saturated for an uncountable `κ`, then the condition
is also satisfied for infinite tuples with fewer than `κ` components, by `P0050.Source.dpRankLE_iff`
and `P0050.Source.exists_cuts`. -/
def DpRankLE (p : Set (L.Formula (Fin l))) (n : ℕ) : Prop :=
  ∀ a : Fin l → 𝕄, (∀ χ ∈ p, χ.Realize a) →
    ∀ (m : ℕ) (b : ℚ → Fin m → 𝕄), L.IsIndiscernibleSeq ∅ b →
      ∃ C : Set ℝ, C.encard ≤ n ∧ ∀ i j : ℚ, SameCut C i j →
        L.SameTypeOver (range a) (b i) (b j)

end Definitions

/-! ### VC-density -/

section Density

variable {L : Language.{u, v}} {l m : ℕ} {p : Set (L.Formula (Fin l))}
  {φ : L.Formula (Fin l ⊕ Fin m)}

theorem realize_inst {𝕄 : Type w} [L.Structure 𝕄] {b : Fin m → 𝕄} {a : Fin l → 𝕄} :
    (inst φ b).Realize a ↔ φ.Realize (Sum.elim a b) := by
  rw [inst, Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
    LHom.realize_onFormula]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  rcases i with i | i
  exacts [rfl, Term.realize_constants]

/-- If `B` is finite, then the set `S_φ(B) ∩ [p]` is finite. -/
theorem finite_typesConsistentWith {𝕄 : Type w} [L.Structure 𝕄] (B : Finset (Fin m → 𝕄)) :
    (typesConsistentWith p φ (B : Set (Fin m → 𝕄))).Finite :=
  ((B.finite_toSet.image _).union (B.finite_toSet.image _)).finite_subsets.subset
    fun _ ⟨hS, _⟩ => hS.1

/-- The members of `S_φ(B) ∩ [p]` are the types over `B` in the formula `φ` of the realizations of
`p`. -/
theorem typesConsistentWith_eq {𝕄 : Type w} [L.Structure 𝕄] (B : Set (Fin m → 𝕄)) :
    typesConsistentWith p φ B = (fun a => {ψ | ψ ∈ instances φ B ∧ ψ.Realize a}) ''
      {a : Fin l → 𝕄 | ∀ χ ∈ p, χ.Realize a} := by
  ext S
  constructor
  · rintro ⟨⟨hS, a, ha, haS⟩, hmax⟩
    have hle : S ≤ {ψ | ψ ∈ instances φ B ∧ ψ.Realize a} := fun ψ hψ => ⟨hS hψ, haS ψ hψ⟩
    exact ⟨a, ha, Subset.antisymm (hmax (y := {ψ | ψ ∈ instances φ B ∧ ψ.Realize a})
      ⟨fun _ hψ => hψ.1, a, ha, fun _ hψ => hψ.2⟩ hle) hle⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨fun _ hψ => hψ.1, a, ha, fun _ hψ => hψ.2⟩, ?_⟩
    rintro S ⟨hS, a', -, ha'⟩ hle ψ hψ
    refine ⟨hS hψ, by_contra fun hψa => ?_⟩
    -- otherwise `S` contains a formula and its negation
    obtain ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ := hS hψ
    · exact Formula.realize_not.1 (ha' _ (hle ⟨.inr ⟨b, hb, rfl⟩, Formula.realize_not.2 hψa⟩))
        (ha' _ hψ)
    · rw [Formula.realize_not, not_not] at hψa
      exact Formula.realize_not.1 (ha' _ hψ) (ha' _ (hle ⟨.inl ⟨b, hb, rfl⟩, hψa⟩))

/-- In `Formalized.Common.DpRank` a type over `B` in the formula `φ` is given by the set of all `b`
in `B` for which `φ(x; b)` belongs to it. This does not change the number of types. -/
theorem ncard_typesConsistentWith {𝕄 : Type w} [L.Structure 𝕄] (B : Set (Fin m → 𝕄)) :
    (typesConsistentWith p φ B).ncard =
      (φ.typeOver B '' {a : Fin l → 𝕄 | ∀ χ ∈ p, χ.Realize a}).ncard := by
  have key (a : Fin l → 𝕄) : {b | b ∈ B ∧ inst φ b ∈ {ψ | ψ ∈ instances φ B ∧ ψ.Realize a}} =
      φ.typeOver B a := by
    ext b
    exact and_congr_right fun hb =>
      ⟨fun h => realize_inst.1 h.2, fun h => ⟨.inl ⟨b, hb, rfl⟩, realize_inst.2 h⟩⟩
  rw [typesConsistentWith_eq, ← InjOn.ncard_image (f := fun S => {b | b ∈ B ∧ inst φ b ∈ S}),
    image_image]
  · simp only [key]
  · rintro _ ⟨a, -, rfl⟩ _ ⟨a', -, rfl⟩ h
    have h (b) (hb : b ∈ B) : (inst φ b).Realize a ↔ (inst φ b).Realize a' := by
      have := Set.ext_iff.1 ((key a).symm.trans (h.trans (key a'))) b
      simpa [Formula.mem_typeOver, hb, realize_inst] using this
    ext ψ
    refine and_congr_right ?_
    rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact h b hb
    · exact (Formula.realize_not.trans (not_congr (h b hb))).trans Formula.realize_not.symm

/-- The formula that says that the tuple `x` has the type `S` over the finite set `B`. Its other
variables stand for the components of the tuples in `B`. -/
private noncomputable def traceFormula {M : Type*} (φ : L.Formula (Fin l ⊕ Fin m))
    (B : Finset (Fin m → M)) (S : Set (Fin m → M)) : L.Formula ((B × Fin m) ⊕ Fin l) :=
  Formula.iInf fun b : B =>
    lit (b.1 ∈ S) (φ.relabel (Sum.elim Sum.inr fun i => Sum.inl (b, i)))

private theorem realize_traceFormula {M : Type*} {B : Finset (Fin m → M)} {S : Set (Fin m → M)}
    {N : Type w} [L.Structure N] {e : B × Fin m → N} {a : Fin l → N} :
    (traceFormula φ B S).Realize (Sum.elim e a) ↔
      ∀ b : B, φ.Realize (Sum.elim a fun i => e (b, i)) ↔ b.1 ∈ S := by
  have (b : B) : Sum.elim e a ∘ Sum.elim Sum.inr (fun i => Sum.inl (b, i)) =
      Sum.elim a fun i => e (b, i) := by ext (i | i) <;> rfl
  simp only [traceFormula, Formula.realize_iInf, realize_lit, Formula.realize_relabel, this]

/-- **Copying a finite set into a saturated model.** Let `𝕄` be a saturated structure that is
elementarily equivalent to `M`, and let `B` be a finite set of tuples in `M`. There is a finite set
`B'` of tuples in `𝕄`, not larger than `B`, such that there are at least as many `φ`-types over `B'`
of realizations of `p` as there are `φ`-types over `B` consistent with `p`. -/
theorem exists_finset_ncard_le {𝕄 : Type w} [L.Structure 𝕄] [Nonempty 𝕄] {κ : Cardinal.{w}}
    (hκ : ℵ₀ ≤ κ) (h𝕄 : L.IsSaturated κ 𝕄) {M : Type*} [L.Structure M] (hM : M ≅[L] 𝕄)
    (B : Finset (Fin m → M)) :
    ∃ B' : Finset (Fin m → 𝕄), B'.card ≤ B.card ∧ (B.Nonempty → B'.Nonempty) ∧
      (φ.typesOver p B).ncard ≤
        (φ.typeOver B' '' {a : Fin l → 𝕄 | ∀ χ ∈ p, χ.Realize a}).ncard := by
  classical
  have hempty : L.SameType (Empty.elim : Empty → M) (Empty.elim : Empty → 𝕄) := fun φ => by
    have := hM.realize_sentence φ
    rwa [Sentence.Realize, Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Empty → 𝕄) Empty.elim] at this
  -- `d` consists of the copies of the components of the tuples in `B`
  obtain ⟨d, hd⟩ := h𝕄.exists_sameType_sumElim hκ (lift_mk_lt_of_finite hκ)
    (lift_mk_lt_of_finite hκ) hempty fun x : B × Fin m => x.1.1 x.2
  replace hd : L.SameType (fun x : B × Fin m => x.1.1 x.2) d := hd.comp Sum.inr
  -- every type `S` over `B` that is consistent with `p` has a copy that is realized in `𝕄`
  have key (S) (hS : S ∈ φ.typesOver p B) : ∃ a : Fin l → 𝕄, (∀ χ ∈ p, χ.Realize a) ∧
      ∀ b : B, φ.Realize (Sum.elim a fun i => d (b, i)) ↔ b.1 ∈ S := by
    obtain ⟨a, ha⟩ := h𝕄.exists_realize_of_small hκ (lift_mk_lt_of_finite hκ)
      (lift_mk_lt_of_finite hκ) d
      {ψ | ∃ p₀ : Finset (L.Formula (Fin l)), ↑p₀ ⊆ p ∧ ∀ a : Fin l → 𝕄, (∀ χ ∈ p₀, χ.Realize a) →
        (traceFormula φ B S).Realize (Sum.elim d a) → ψ.Realize (Sum.elim d a)} fun s hs => by
          choose! P hP hPψ using hs
          obtain ⟨a₀, ha₀, haS⟩ := hS (s.biUnion P) (by simpa using hP)
          obtain ⟨a, ha⟩ := hd.exists_forall_realize_sumElim (x := a₀)
            (insert (traceFormula φ B S) ((s.biUnion P).image fun χ => χ.relabel Sum.inr)) (by
              simp only [Finset.forall_mem_insert, Finset.forall_mem_image, Formula.realize_relabel]
              exact ⟨realize_traceFormula.2 fun b => by
                simp [← haS, Formula.mem_typeOver], fun χ hχ => ha₀ χ hχ⟩)
          simp only [Finset.forall_mem_insert, Finset.forall_mem_image,
            Formula.realize_relabel] at ha
          exact ⟨a, fun ψ hψ => hPψ hψ a
            (fun χ hχ => ha.2 (Finset.mem_biUnion.2 ⟨ψ, hψ, hχ⟩)) ha.1⟩
    refine ⟨a, fun χ hχ => ?_, realize_traceFormula.1 (ha _ ⟨∅, by simp, fun _ _ h => h⟩)⟩
    simpa [Formula.realize_relabel] using ha (χ.relabel Sum.inr)
      ⟨{χ}, by simpa using hχ, fun a h _ => by simpa [Formula.realize_relabel] using h⟩
  choose! a hap ha using key
  refine ⟨Finset.univ.image fun (b : B) i => d (b, i), Finset.card_image_le.trans (by simp),
    fun ⟨b, hb⟩ => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨b, hb⟩)⟩, ?_⟩
  refine ncard_le_ncard_of_injOn (fun S => φ.typeOver _ (a S))
    (fun S hS => mem_image_of_mem _ (hap S hS)) (fun S hS S' hS' h => ?_)
    ((φ.finite_range_typeOver (Finset.finite_toSet _)).subset (image_subset_range _ _))
  ext b
  by_cases hb : b ∈ B
  · have := Set.ext_iff.1 h fun i => d (⟨b, hb⟩, i)
    simpa [Formula.mem_typeOver, ha S hS ⟨b, hb⟩, ha S' hS' ⟨b, hb⟩] using this
  · obtain ⟨_, rfl⟩ := φ.typesOver_subset p B hS
    obtain ⟨_, rfl⟩ := φ.typesOver_subset p B hS'
    simp [Formula.mem_typeOver, hb]

end Density

/-! ### Functions on the rational numbers -/

section Jumps

variable {α : Type*}

/-- The real numbers near which the function `P` on the rational numbers is not constant. -/
def jumps (P : ℚ → α) : Set ℝ :=
  {r | ¬ ∃ S, ∀ᶠ q : ℚ in comap (↑) (𝓝 r), P q = S}

/-- If `i ∼_C j`, where `C` is the set of the jumps of `P`, then `P i = P j`. This uses that the
interval between `i` and `j` in the real numbers is connected. -/
theorem eq_of_sameCut {P : ℚ → α} {i j : ℚ} (h : SameCut (jumps P) i j) : P i = P j := by
  wlog hij : i < j generalizing i j with H
  · rcases (not_lt.1 hij).eq_or_lt with rfl | hij
    · rfl
    · exact (H (fun c hc => ⟨(h c hc).1.symm, (h c hc).2.symm⟩) hij).symm
  -- no real number between `i` and `j` is a jump
  have hno (r : ℝ) (hr : r ∈ Icc (i : ℝ) j) : ∃ S, ∀ᶠ q : ℚ in comap (↑) (𝓝 r), P q = S := by
    by_contra hr'
    have := ((h r hr').2.1 hr.1).trans ((h r hr').1.2 hr.2)
    exact hij.not_ge (by exact_mod_cast this)
  let R (x y : ℝ) : Prop := ∃ S, (∀ᶠ q : ℚ in comap (↑) (𝓝 x), P q = S) ∧
    ∀ᶠ q : ℚ in comap (↑) (𝓝 y), P q = S
  have hR : R i j := by
    refine isPreconnected_Icc.induction₂ R (s := Icc (i : ℝ) j) (fun x hx => ?_)
      (fun x y z _ _ _ => ?_) (fun x y _ _ => ?_) (left_mem_Icc.2 (by exact_mod_cast hij.le))
      (right_mem_Icc.2 (by exact_mod_cast hij.le))
    · obtain ⟨S, hS⟩ := hno x hx
      refine mem_nhdsWithin_of_mem_nhds ((eventually_eventually_nhds.2 (eventually_comap.1 hS)).mono
        fun y hy => ⟨S, hS, eventually_comap.2 hy⟩)
    · rintro ⟨S, hx, hy⟩ ⟨S', hy', hz⟩
      have := Rat.isDenseEmbedding_coe_real.isDenseInducing.comap_nhds_neBot y
      obtain ⟨q, rfl, rfl⟩ := (hy.and hy').exists
      exact ⟨_, hx, hz⟩
    · rintro ⟨S, hx, hy⟩
      exact ⟨S, hy, hx⟩
  obtain ⟨S, hi, hj⟩ := hR
  exact ((eventually_comap.1 hi).self_of_nhds i rfl).trans
    ((eventually_comap.1 hj).self_of_nhds j rfl).symm

/-- Let `P q` be a set for every rational number `q`, and let `r` be a jump of `P` between `x` and
`y`. There is `φ` such that for every `j₀` we find rational numbers `g 0 < g 1 < g 2 < …` between
`x` and `y` with the following property: `φ` is in exactly one of the two sets `P (g (2 * j))` and
`P (g (2 * j + 1))` if and only if `j = j₀`. -/
theorem exists_strictMono_of_mem_jumps {P : ℚ → Set α} {r x y : ℝ} (hr : r ∈ jumps P) (hx : x < r)
    (hy : r < y) : ∃ φ : α, ∀ j₀ : ℕ, ∃ g : ℕ → ℚ, StrictMono g ∧ (∀ i, x < g i ∧ g i < y) ∧
      ∀ j, (φ ∈ P (g (2 * j)) ↔ φ ∈ P (g (2 * j + 1))) ↔ j ≠ j₀ := by
  classical
  -- two rational numbers `u < v` between `x` and `y` with `P u ≠ P v`
  obtain ⟨u, v, huv, hxu, hvy, hne⟩ : ∃ u v : ℚ, u < v ∧ x < u ∧ v < y ∧ P u ≠ P v := by
    obtain ⟨u, hxu, huy⟩ := exists_rat_btwn (hx.trans hy)
    by_contra! H
    refine hr ⟨P u, mem_of_superset (preimage_mem_comap (Ioo_mem_nhds hx hy)) fun v hv => ?_⟩
    rcases lt_trichotomy u v with huv | rfl | huv
    exacts [(H u v huv hxu hv.2).symm, rfl, H v u huv hv.1 huy]
  obtain ⟨φ, hφ⟩ : ∃ φ, ¬ (φ ∈ P u ↔ φ ∈ P v) := by
    by_contra! H
    exact hne (Set.ext H)
  obtain ⟨x', hx', hxu⟩ := exists_rat_btwn hxu
  obtain ⟨y', hvy, hy'⟩ := exists_rat_btwn hvy
  -- in every interval there is an infinite increasing sequence on which `φ ∈ P q` does not change
  have hseq {x y : ℚ} (h : x < y) : ∃ s : ℕ → ℚ, StrictMono s ∧ (∀ i, x < s i ∧ s i < y) ∧
      ∀ i j, φ ∈ P (s i) ↔ φ ∈ P (s j) := by
    obtain ⟨s, hs, hsxy, -⟩ := exists_seq_strictMono_tendsto' h
    obtain ⟨g, hg | hg⟩ := Nat.exists_subseq_of_forall_mem_union (s := {q | φ ∈ P q})
      (t := {q | φ ∉ P q}) s fun i => em _
    · exact ⟨s ∘ g, hs.comp g.strictMono, fun i => hsxy _, fun i j => iff_of_true (hg i) (hg j)⟩
    · exact ⟨s ∘ g, hs.comp g.strictMono, fun i => hsxy _, fun i j => iff_of_false (hg i) (hg j)⟩
  obtain ⟨s, hs, hsu, hsP⟩ := hseq (show x' < u by exact_mod_cast hxu)
  obtain ⟨t, ht, htv, htP⟩ := hseq (show v < y' by exact_mod_cast hvy)
  refine ⟨φ, fun j₀ => ?_⟩
  let g (i : ℕ) : ℚ :=
    if i < 2 * j₀ then s i else if i = 2 * j₀ then u else if i = 2 * j₀ + 1 then v else t i
  refine ⟨g, strictMono_nat_of_lt_succ fun i => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [g]
    split_ifs
    all_goals first
      | omega
      | exact hs i.lt_succ_self
      | exact (hsu i).2
      | exact (htv _).1
      | exact ht i.lt_succ_self
  · have hxu : x < u := hx'.trans hxu
    have hvy : v < y := hvy.trans hy'
    have huv : (u : ℝ) < v := by exact_mod_cast huv
    simp only [g]
    split_ifs
    · have : (x' : ℝ) < s i ∧ (s i : ℝ) < u := by exact_mod_cast hsu i
      constructor <;> linarith
    · constructor <;> linarith
    · constructor <;> linarith
    · have : (v : ℝ) < t i ∧ (t i : ℝ) < y' := by exact_mod_cast htv i
      constructor <;> linarith
  · simp only [g]
    split_ifs
    all_goals first
      | omega
      | exact iff_of_true (hsP _ _) (by omega)
      | exact iff_of_false hφ (by omega)
      | exact iff_of_true (htP _ _) (by omega)

end Jumps

/-! ### The agreement with the definitions in `Formalized.Common.DpRank` -/

section Agreement

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {l m n : ℕ} {p : Set (L.Formula (Fin l))}
  {φ : L.Formula (Fin l ⊕ Fin m)}

/-- **VC-density.** Let `𝕄` be a saturated model of the complete theory `T`. The condition
`T.HasVCDensityLEOn p φ n` of `Formalized.Common.DpRank` agrees with Definition 1.1 of the paper for
the exponent `n`. -/
theorem hasVCDensityLEOn_iff (hT : T.IsComplete) (hκ : ℵ₀ ≤ κ) (h𝕄 : L.IsSaturated κ 𝕄) :
    T.HasVCDensityLEOn p φ n ↔ VCDensityLE 𝕄 p φ n := by
  simp only [VCDensityLE, ncard_typesConsistentWith, Real.rpow_natCast]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, fun B hB => ?_⟩
    have : φ.typeOver B '' {a : Fin l → 𝕄 | ∀ χ ∈ p, χ.Realize a} ⊆ φ.typesOver p B := by
      rintro _ ⟨a, ha, rfl⟩
      exact φ.typeOver_mem_typesOver B ha
    exact_mod_cast (ncard_le_ncard this (φ.finite_typesOver p B)).trans (hK 𝕄 B hB)
  · rintro ⟨K, hK⟩
    refine ⟨⌈K⌉₊, fun M _ _ _ B hB => ?_⟩
    obtain ⟨B', hcard, hne, hle⟩ := exists_finset_ncard_le (p := p) (φ := φ) hκ h𝕄
      (hT.models_elementarily_equivalent M 𝕄) B
    refine hle.trans ?_
    have : ((φ.typeOver B' '' {a : Fin l → 𝕄 | ∀ χ ∈ p, χ.Realize a}).ncard : ℝ) ≤
        ⌈K⌉₊ * (B.card : ℝ) ^ n := by
      refine (hK B' (hne hB)).trans ?_
      gcongr
      exact Nat.le_ceil K
    exact_mod_cast this

/-- In the definition of `T.DpRankLE p n` the tuples `b i j` may be indexed by arbitrary finite
types. -/
theorem not_pattern (h : T.DpRankLE p n) {ι : Fin (n + 1) → Type} [∀ i, Finite (ι i)]
    (φ : ∀ i, L.Formula (Fin l ⊕ ι i)) (b : ∀ i, ℕ → ι i → 𝕄) :
    ¬ ∀ η : Fin (n + 1) → ℕ, ∃ a : Fin l → 𝕄, (∀ χ ∈ p, χ.Realize a) ∧
      ∀ i j, (φ i).Realize (Sum.elim a (b i j)) ↔ j = η i := by
  intro H
  let e i := Finite.equivFin (ι i)
  refine h 𝕄 (fun i => Nat.card (ι i)) (fun i => (φ i).relabel (Sum.map id (e i)))
    (fun i j => b i j ∘ (e i).symm) fun η => ?_
  obtain ⟨a, hap, ha⟩ := H η
  refine ⟨a, hap, fun i j => ?_⟩
  rw [← ha i j, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id, Function.comp_id]

/-- **The first implication for the dp-rank.** Let `𝕄` be a `κ`-saturated model of `T`, where `κ` is
uncountable. If `T.DpRankLE p n`, then the condition of Definition 2.1 is satisfied. The tuples in
the indiscernible sequence may be infinite, as long as they have fewer than `κ` components. -/
theorem exists_cuts (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄) (h : T.DpRankLE p n) {a : Fin l → 𝕄}
    (ha : ∀ χ ∈ p, χ.Realize a) {J : Type} (hJ : lift.{max u v} #J < lift.{0} κ) {b : ℚ → J → 𝕄}
    (hb : L.IsIndiscernibleSeq ∅ b) : ∃ C : Set ℝ, C.encard ≤ n ∧ ∀ i j : ℚ, SameCut C i j →
      L.SameTypeOver (range a) (b i) (b j) := by
  classical
  -- the formulas that are true for `a` and finitely many components of the tuple `b q`
  let P (q : ℚ) : Set (Σ F : Finset J, L.Formula (Fin l ⊕ F)) :=
    {φ | φ.2.Realize (Sum.elim a fun i => b q i)}
  have hP {i j : ℚ} (hij : P i = P j) : L.SameTypeOver (range a) (b i) (b j) := by
    refine sameTypeOver_range_iff.2 (SameType.of_finset fun s ψ => ?_)
    let ρ (x : s) : Fin l ⊕ s.toLeft := match x with
      | ⟨.inl y, hy⟩ => .inr ⟨y, Finset.mem_toLeft.2 hy⟩
      | ⟨.inr k, _⟩ => .inl k
    have hρ (q : ℚ) : (Sum.elim a fun i : s.toLeft => b q i) ∘ ρ = fun x : s =>
        Sum.elim (b q) a x := by
      ext ⟨x | x, hx⟩ <;> rfl
    have := Set.ext_iff.1 hij ⟨s.toLeft, ψ.relabel ρ⟩
    simpa only [P, mem_ofPred_eq, Formula.realize_relabel, hρ] using this
  refine ⟨jumps P, not_lt.1 fun hlt => ?_, fun i j hij => hP (eq_of_sameCut hij)⟩
  -- otherwise there are `n + 1` jumps `c 0 < … < c n`
  obtain ⟨c, hc, hcP⟩ : ∃ c : Fin (n + 1) → ℝ, StrictMono c ∧ ∀ k, c k ∈ jumps P := by
    obtain ⟨t, ht, hcard⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have hfin : t.Finite := finite_of_encard_eq_coe (k := n + 1) (by exact_mod_cast hcard)
    rw [hfin.encard_eq_coe_toFinset_card] at hcard
    exact ⟨_, (hfin.toFinset.orderEmbOfFin (by exact_mod_cast hcard)).strictMono,
      fun k => ht (hfin.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ _ k))⟩
  -- with disjoint neighbourhoods
  obtain ⟨ε, hgap, hε⟩ : ∃ ε : ℝ, (∀ q : Fin (n + 1) × Fin (n + 1),
      q.1 < q.2 → c q.1 + ε < c q.2 - ε) ∧ 0 < ε := by
    refine (Eventually.and (eventually_all.2 fun q => ?_) self_mem_nhdsWithin).exists (f := 𝓝[>] 0)
    by_cases hq : q.1 < q.2
    · have : {ε | c q.1 + ε < c q.2 - ε} ∈ 𝓝 0 :=
        (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using hc hq)
      exact mem_nhdsWithin_of_mem_nhds (mem_of_superset this fun _ h _ => h)
    · exact .of_forall fun _ h => (hq h).elim
  choose φ g hg hgc hgφ using fun k =>
    exists_strictMono_of_mem_jumps (hcP k) (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)
  -- For every function `η` we get `n + 1` sequences of rational numbers, one near every jump. The
  -- order of all these numbers does not depend on `η`.
  let N (η : Fin (n + 1) → ℕ) (x : Fin (n + 1) × ℕ) : ℚ := g x.1 (η x.1) x.2
  have hN (η) (x y : Fin (n + 1) × ℕ) :
      N η x < N η y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := by
    have hlt {x y : Fin (n + 1) × ℕ} (hxy : x.1 < y.1) : N η x < N η y := by
      have := ((hgc x.1 (η x.1) x.2).2.trans (hgap (x.1, y.1) hxy)).trans (hgc y.1 (η y.1) y.2).1
      exact_mod_cast this
    obtain ⟨k, i⟩ := x
    obtain ⟨k', i'⟩ := y
    rcases lt_trichotomy k k' with hk | rfl | hk
    · exact iff_of_true (hlt hk) (.inl hk)
    · simpa [N] using (hg k (η k)).lt_iff_lt
    · exact iff_of_false (hlt hk).not_gt (by rintro (h | h) <;> simp_all [hk.not_gt, hk.ne'])
  -- These numbers give a pattern. For `η` we use `a` and the sequences that belong to `η`, and we
  -- move the tuples `b q` to the places that belong to the function `0`.
  refine not_pattern (𝕄 := 𝕄) h (ι := fun k => (φ k).1 ⊕ (φ k).1)
    (fun k => (((φ k).2.relabel (Sum.map id Sum.inl)).iff
      ((φ k).2.relabel (Sum.map id Sum.inr))).not)
    (fun k j => Sum.elim (fun u => b (N 0 (k, 2 * j)) u) fun u => b (N 0 (k, 2 * j + 1)) u)
    fun η => ?_
  obtain ⟨a', ha'⟩ := h𝕄.exists_sameType_sumElim hκ.le
    (lift_mk_prod_lt hκ.le (lift_mk_lt_of_countable hκ) hJ) (lift_mk_lt_of_finite hκ.le)
    (sameTypeOver_empty_iff.1
      (hb.sameTypeOver fun x y => (hN η x y).trans (hN 0 x y).symm)) a
  refine ⟨a', fun χ hχ => ((ha'.comp Sum.inr) χ).1 (ha χ hχ), fun k j => ?_⟩
  have key (i : ℕ) : (φ k).2.Realize (Sum.elim a' fun u => b (N 0 (k, i)) u) ↔
      φ k ∈ P (N η (k, i)) := by
    have := ha'.comp (Sum.elim Sum.inr fun u : (φ k).1 => Sum.inl ((k, i), u.1)) (φ k).2
    rw [Sum.comp_elim, Sum.comp_elim] at this
    exact this.symm
  rw [Formula.realize_not, Formula.realize_iff, Formula.realize_relabel, Formula.realize_relabel,
    Sum.elim_comp_map, Sum.elim_comp_map, Function.comp_id, Sum.elim_comp_inl, Sum.elim_comp_inr,
    key, key, hgφ k (η k) j, not_not]

/-- **The second implication for the dp-rank.** If the condition of Definition 2.1 is satisfied in a
saturated model of the complete theory `T`, then `T.DpRankLE p n`. -/
theorem dpRankLE_of_source (hT : T.IsComplete) (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (h : DpRankLE 𝕄 p n) : T.DpRankLE p n := by
  classical
  intro M _ _ _ m φ b H
  choose a hap ha using H
  -- We put the `n + 1` tuples `b i j` with the same `j` together to one tuple `c j`.
  obtain ⟨N, ⟨e⟩⟩ : ∃ N, Nonempty ((Σ i, Fin (m i)) ≃ Fin N) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  let c (j : ℕ) (t : Fin N) : M := b (e.symm t).1 j (e.symm t).2
  have hc (i j) : (fun u => c j (e ⟨i, u⟩)) = b i j := funext fun u =>
    congrArg (fun s : Σ i, Fin (m i) => b s.1 j s.2) (e.symm_apply_apply ⟨i, u⟩)
  -- There is an indiscernible sequence `d` that looks like a subsequence of `c`.
  obtain ⟨d, hd, hdc, -⟩ := h𝕄.exists_isIndiscernibleSeq' hκ.le
    (hT.models_elementarily_equivalent M 𝕄) c (I := ℚ) (lift_mk_lt_of_countable hκ)
  -- We realize in `𝕄` all formulas that are true for the sequences `c (f q)` and the corresponding
  -- realizations of `p`, for all functions `f` that are strictly increasing on some finite set.
  obtain ⟨a', ha'⟩ := h𝕄.exists_realize_of_small hκ.le (lift_mk_lt_of_countable hκ)
    (lift_mk_lt_of_finite hκ.le) (fun x : ℚ × Fin N => d x.1 x.2)
    {ψ : L.Formula ((ℚ × Fin N) ⊕ Fin l) | ∃ F : Finset ℚ, ∀ f : ℚ → ℕ, StrictMonoOn f F →
      ψ.Realize (Sum.elim (fun x => c (f x.1) x.2) (a fun i => f i))} fun s hs => by
        choose! F hF using hs
        by_contra! H
        obtain ⟨f, hf, hfs⟩ := hdc
          ((Formula.iInf fun ψ : s => (ψ : L.Formula ((ℚ × Fin N) ⊕ Fin l))).iExs (Fin l)).not
          (s.biUnion F) (by simpa using H)
        refine Formula.realize_not.1 hfs ?_
        simp only [Formula.realize_iExs, Formula.realize_iInf, Subtype.forall]
        exact ⟨_, fun ψ hψ => hF hψ f (hf.mono (Finset.coe_subset.2
          (Finset.subset_biUnion_of_mem F hψ)))⟩
  -- So `a'` is a realization of `p` that satisfies `φᵢ(x; d q)` exactly for `q = i`.
  have hap' (χ) (hχ : χ ∈ p) : χ.Realize a' := by
    simpa [Formula.realize_relabel] using ha' (χ.relabel Sum.inr)
      ⟨∅, fun f _ => by simpa [Formula.realize_relabel] using hap _ χ hχ⟩
  have haφ (i : Fin (n + 1)) (q : ℚ) :
      (φ i).Realize (Sum.elim a' fun u => d q (e ⟨i, u⟩)) ↔ q = (i : ℕ) := by
    have := ha' (lit (q = (i : ℕ)) ((φ i).relabel
      (Sum.elim Sum.inr fun u => Sum.inl (q, e ⟨i, u⟩)))) ⟨{q, ((i : ℕ) : ℚ)}, fun f hf => by
        rw [realize_lit, Formula.realize_relabel, Sum.comp_elim]
        change (φ i).Realize (Sum.elim (a _) fun u => c (f q) (e ⟨i, u⟩)) ↔ _
        rw [hc, ha]
        exact hf.injOn.eq_iff (by simp) (by simp)⟩
    rw [realize_lit, Formula.realize_relabel, Sum.comp_elim] at this
    exact this
  -- Hence the numbers `0, …, n` are in every set `C` as in Definition 2.1.
  obtain ⟨C, hCn, hC⟩ := h a' hap' N d hd
  have hmem (i : Fin (n + 1)) : ((i : ℕ) : ℝ) ∈ C := by
    by_contra hi
    -- otherwise there is a rational number `q > i` with `i ∼_C q`
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (finite_of_encard_le_coe hCn).isClosed.isOpen_compl _ hi
    obtain ⟨q, hiq, hqε⟩ := exists_rat_btwn (lt_add_of_pos_right ((i : ℕ) : ℝ) hε)
    have hcut : SameCut C (i : ℕ) q := by
      intro x hx
      have : x < (i : ℕ) ∨ q < x := by
        by_contra! H
        refine hball ?_ hx
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      push_cast
      constructor <;> constructor <;> intro <;> rcases this with h | h <;> linarith
    have := sameTypeOver_range_iff.1 (hC _ _ hcut)
      ((φ i).relabel (Sum.elim Sum.inr fun u => Sum.inl (e ⟨i, u⟩)))
    rw [Formula.realize_relabel, Formula.realize_relabel, Sum.comp_elim, Sum.comp_elim] at this
    have hq : q = (i : ℕ) := (haφ i q).1 (this.1 ((haφ i _).2 rfl))
    exact hiq.ne (by exact_mod_cast hq.symm)
  have hinj : Function.Injective fun i : Fin (n + 1) => ((i : ℕ) : ℝ) :=
    Nat.cast_injective.comp Fin.val_injective
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ n := by
    calc ((n + 1 : ℕ) : ℕ∞) = (range fun i : Fin (n + 1) => ((i : ℕ) : ℝ)).encard := by
          rw [← image_univ, hinj.encard_image, encard_univ]
          simp
      _ ≤ C.encard := encard_le_encard (range_subset_iff.2 hmem)
      _ ≤ n := hCn
  exact absurd (by exact_mod_cast hle : n + 1 ≤ n) (by omega)

/-- **dp-rank.** Let `𝕄` be a `κ`-saturated model of the complete theory `T`, where `κ` is
uncountable. The condition `T.DpRankLE p n` of `Formalized.Common.DpRank` agrees with Definition 2.1
of the paper. -/
theorem dpRankLE_iff (hT : T.IsComplete) (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄) :
    T.DpRankLE p n ↔ DpRankLE 𝕄 p n :=
  ⟨fun h _ ha _ _ hb => exists_cuts hκ h𝕄 h ha (lift_mk_lt_of_finite hκ.le) hb,
    dpRankLE_of_source hT hκ h𝕄⟩

/-! ### The question -/

/-- **Proposition 1.4 of Guingona and Hill.** If every formula `φ(x; y)` has VC-density at most `n`
with respect to `p(x)`, then `p` has dp-rank at most `n`. -/
theorem dpRankLE_of_vcDensityLE (hT : T.IsComplete) (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (h : ∀ (m : ℕ) (φ : L.Formula (Fin l ⊕ Fin m)), VCDensityLE 𝕄 p φ n) : DpRankLE 𝕄 p n :=
  (dpRankLE_iff hT hκ h𝕄).1 (Theory.dpRankLE_of_hasVCDensityLEOn fun m φ =>
    (hasVCDensityLEOn_iff hT hκ.le h𝕄).2 (h m φ))

/-- **The case `n = 0`.** For `n = 0` the two conditions in Open Question 1.3 are equivalent. Both
say that `p(x)` has only finitely many realizations in the monster model. -/
theorem dpRankLE_zero_iff (hT : T.IsComplete) (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄) :
    DpRankLE 𝕄 p 0 ↔ ∀ (m : ℕ) (φ : L.Formula (Fin l ⊕ Fin m)), VCDensityLE 𝕄 p φ 0 := by
  refine ⟨fun h m φ => ?_, fun h => dpRankLE_of_vcDensityLE hT hκ h𝕄 (by simpa using h)⟩
  have hfin : {a : Fin l → 𝕄 | ∀ χ ∈ p, χ.Realize a}.Finite := by
    by_contra hinf
    -- infinitely many realizations and the formula `x = y` form a pattern of depth one
    let c := Set.Infinite.natEmbedding _ hinf
    refine not_pattern (𝕄 := 𝕄) ((dpRankLE_iff hT hκ h𝕄).2 h) (ι := fun _ => Fin l)
      (fun _ => Formula.iInf fun i => (Term.var (.inl i)).equal (Term.var (.inr i)))
      (fun _ j => (c j).1) fun η => ⟨(c (η 0)).1, (c (η 0)).2, fun i j => ?_⟩
    obtain rfl : i = 0 := Fin.ext (by omega)
    simp only [Formula.realize_iInf, Formula.realize_equal, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, ← funext_iff, Subtype.val_inj, c.injective.eq_iff]
    exact eq_comm
  refine ⟨{a : Fin l → 𝕄 | ∀ χ ∈ p, χ.Realize a}.ncard, fun B _ => ?_⟩
  rw [ncard_typesConsistentWith, Real.rpow_zero, mul_one]
  exact_mod_cast ncard_image_le hfin

end Agreement

/-- **The example in the terms of Guingona and Hill.** There is a complete theory `T` of graphs such
that in every monster model of `T` the partial type `x = x` in a single variable `x` has dp-rank at
most one, but the formula `E(x; y)` does not have VC-density at most one. -/
theorem exists_counterexample :
    ∃ T : Language.graph.Theory, Theory.simpleGraph ⊆ T ∧ T.IsComplete ∧
      ∀ κ : Cardinal.{0}, ℵ₀ < κ →
        ∀ (𝕄 : Type) [Language.graph.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T],
          Language.graph.IsMonster κ 𝕄 →
            DpRankLE 𝕄 (∅ : Set (Language.graph.Formula (Fin 1))) 1 ∧
              ¬ VCDensityLE 𝕄 ∅ edge 1 := by
  obtain ⟨T, hG, hT, hdp, hE⟩ := exists_dpMinimal_theory
  refine ⟨T, hG, hT, fun κ hκ 𝕄 _ _ _ h𝕄 => ⟨?_, fun h => hE ?_⟩⟩
  · exact (dpRankLE_iff hT hκ h𝕄.isSaturated).1 (Theory.isDpMinimal_iff_dpRankLE.1 hdp)
  · exact Theory.hasVCDensityLEOn_empty.1
      ((hasVCDensityLEOn_iff hT hκ.le h𝕄.isSaturated).2 (by exact_mod_cast h))

/-- **The answer for dp-minimal theories in the terms of Guingona and Hill.** The following is not
true for all complete theories `T` and all monster models `𝕄` of `T`: the theory `T` is dp-minimal,
that is, the partial type `x = x` in a single variable `x` has dp-rank at most one, if and only if
every formula `φ(x; y)` has VC-density at most the length `l` of the tuple `x`. -/
theorem open_question_1_3_dpMinimal :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete →
      ∀ κ : Cardinal.{0}, ℵ₀ < κ → ∀ (𝕄 : Type) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T],
        L.IsMonster κ 𝕄 →
          (DpRankLE 𝕄 (∅ : Set (L.Formula (Fin 1))) 1 ↔
            ∀ (l m : ℕ) (φ : L.Formula (Fin l ⊕ Fin m)), VCDensityLE 𝕄 ∅ φ l) := by
  intro H
  obtain ⟨T, -, hT, h⟩ := exists_counterexample
  obtain ⟨𝕄, h𝕄⟩ := hT.1.exists_isMonster.{0, 0, 0} (Order.succ ℵ₀)
  obtain ⟨hdp, hE⟩ := h _ (Order.lt_succ _) 𝕄 h𝕄
  have := (H _ T hT _ (Order.lt_succ _) 𝕄 h𝕄).1 hdp 1 1 edge
  exact hE (by exact_mod_cast this)

/-- **The answer to Open Question 1.3 in the terms of Guingona and Hill.** It is not true that for
all complete theories `T`, all monster models `𝕄` of `T`, all partial types `p(x)` and all `n` the
following conditions are equivalent: the partial type `p` has dp-rank at most `n` (Definition 2.1);
every formula `φ(x; y)` has VC-density at most `n` with respect to `p` (Definition 1.1). -/
theorem open_question_1_3 :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete →
      ∀ κ : Cardinal.{0}, ℵ₀ < κ → ∀ (𝕄 : Type) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T],
        L.IsMonster κ 𝕄 → ∀ (l : ℕ) (p : Set (L.Formula (Fin l))) (n : ℕ),
          DpRankLE 𝕄 p n ↔ ∀ (m : ℕ) (φ : L.Formula (Fin l ⊕ Fin m)), VCDensityLE 𝕄 p φ n := by
  intro H
  obtain ⟨T, -, hT, h⟩ := exists_counterexample
  obtain ⟨𝕄, h𝕄⟩ := hT.1.exists_isMonster.{0, 0, 0} (Order.succ ℵ₀)
  obtain ⟨hdp, hE⟩ := h _ (Order.lt_succ _) 𝕄 h𝕄
  have := (H _ T hT _ (Order.lt_succ _) 𝕄 h𝕄 1 ∅ 1).1 hdp 1 edge
  exact hE (by exact_mod_cast this)

end P0050.Source
