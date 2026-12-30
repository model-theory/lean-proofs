module

public import Formalized.P0038.GenericType

/-!
# P0038: a regular group has only one generic type

Let `C` be a group that is `κ`-saturated for an infinite cardinal `κ`. This file proves that `C` has
at most one global type `p` such that the pair `(p(x), x = x)` is strongly regular
(`P0038.eq_of_isStronglyRegularOver`). This is known. It follows from Theorem 2 of A. Pillay and
P. Tanović, *Generic stability, regularity, and quasiminimality* (in arXiv:0912.1115v2), on groups
that are definable in a monster model. The paper on P0038 quotes it from T. Gogacz and K. Krupiński,
*On regular groups and fields*, J. Symb. Log. 79 (2014), 826–844 (Theorem 1.8 (ii) in
arXiv:1211.3852v1). Here the group is the whole structure, in the language of groups.

In the literature a strongly regular type is invariant over some small set `A`, and the condition is
required only for the small sets `B` that contain `A`. This is `P0038.IsStronglyRegularOver κ A p`.
The definition of the paper on P0038 is the case where `A` is empty. The uniqueness is proved for
the wider notion. So the generic type of a sufficiently saturated elementary extension `C` of a
group with a homogeneous pregeometry is the only type that is strongly regular over some small set
(`P0038.eq_genericType`), and a regular group has exactly one strongly regular type
(`P0038.IsRegularGroup.existsUnique`).

*The proof.* Let `p` and `q` be strongly regular types. A realization of `p|_B` remains one if it is
multiplied by an element of `B` (`P0038.IsStronglyRegularOver.realizes_mul_left` and
`P0038.IsStronglyRegularOver.realizes_mul_right`). Let `a` realize `p|_B`, and let `b` realize
`q|_{B ∪ {a}}`. If `b` does not realize `p|_B`, then `a` realizes `p|_{B ∪ {b}}`, and so `a * b`
realizes `p|_B` and `q|_B`. In both cases `p|_B` and `q|_B` have a common realization, and so they
are equal.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open FirstOrder FirstOrder.Language Set
open scoped Cardinal

namespace P0038

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### Finitely many parameters -/

section Parameters

variable {L : Language.{u, v}} (U : Type w) [L.Structure U] {α : Type u₁} {β : Type u₂}

/-- Only finitely many of the variables `β` occur in a formula. -/
theorem exists_fin_formula (φ : L.Formula (α ⊕ β)) :
    ∃ (n : ℕ) (ψ : L.Formula (α ⊕ Fin n)) (e : Fin n → β), ∀ (a : α → U) (b : β → U),
      ψ.Realize (Sum.elim a (b ∘ e)) ↔ φ.Realize (Sum.elim a b) := by
  classical
  let s : Finset β := φ.freeVarFinset.toRight
  let g : φ.freeVarFinset → α ⊕ Fin s.card := fun i => match i with
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr c, h⟩ => .inr (s.equivFin ⟨c, Finset.mem_toRight.2 h⟩)
  refine ⟨s.card, φ.restrictFreeVar g, fun i => (s.equivFin.symm i : β), fun a b => ?_⟩
  refine BoundedFormula.realize_restrictFreeVar (φ := φ) (f := g) (Sum.elim a b) fun i => ?_
  rcases i with ⟨i | i, h⟩ <;> simp [g]

variable {U} {p q : L.GlobalType U α}

/-- Whether a formula with parameters belongs to a global type depends only on the set that it
defines. -/
theorem contains_congr {β' : Type u₃} {φ : L.Formula (α ⊕ β)} {b : β → U}
    {φ' : L.Formula (α ⊕ β')} {b' : β' → U}
    (h : ∀ a : α → U, φ.Realize (Sum.elim a b) ↔ φ'.Realize (Sum.elim a b')) :
    p.Contains φ b ↔ p.Contains φ' b' :=
  GlobalType.mem_congr fun a => (GlobalType.contains_iff_realize a).trans
    ((h a).trans (GlobalType.contains_iff_realize a).symm)

/-- It is enough to consider formulas with finitely many variables for the parameters. -/
theorem realizes_iff_fin {A : Set U} {a : α → U} : p.Realizes A a ↔
    ∀ (n : ℕ) (ψ : L.Formula (α ⊕ Fin n)) (b : Fin n → U), (∀ i, b i ∈ A) → p.Contains ψ b →
      ψ.Realize (Sum.elim a b) := by
  constructor
  · exact fun h n ψ b hb hψ => (h.realize_iff ψ b hb).1 hψ
  · intro h φ hφ
    obtain ⟨n, ψ, e, hψ⟩ := exists_fin_formula U φ
    refine (hψ _ _).1 (h n ψ _ (fun i => (e i).2) ?_)
    exact (contains_congr fun a => hψ a fun c : A => (c : U)).2 hφ

/-- A tuple realizes `p|_A` if it realizes `p|_B` for all finite subsets `B` of `A`. -/
theorem realizes_iff_finite {A : Set U} {a : α → U} :
    p.Realizes A a ↔ ∀ B ⊆ A, B.Finite → p.Realizes B a := by
  constructor
  · exact fun h B hB _ => h.mono hB
  · refine fun h => realizes_iff_fin.2 fun n ψ b hb hψ => ?_
    refine ((h (range b) ?_ (finite_range b)).realize_iff ψ b fun i => mem_range_self i).1 hψ
    rintro _ ⟨i, rfl⟩
    exact hb i

/-- Two global types are equal if they contain the same formulas `φ(x, b)`, where `b` is a finite
tuple. -/
theorem globalType_ext (h : ∀ (n : ℕ) (ψ : L.Formula (α ⊕ Fin n)) (b : Fin n → U),
    p.Contains ψ b ↔ q.Contains ψ b) : p = q := by
  have key (p : L.GlobalType U α) (φ : L.Formula (α ⊕ U)) : φ ∈ p.formulas ↔ p.Contains φ id :=
    GlobalType.mem_congr fun a => (GlobalType.contains_iff_realize a).symm
  have : p.formulas = q.formulas := by
    ext φ
    obtain ⟨n, ψ, e, hψ⟩ := exists_fin_formula U φ
    rw [key p, key q, ← contains_congr (p := p) fun a => hψ a id,
      ← contains_congr (p := q) fun a => hψ a id, h]
  cases p
  cases q
  cases this
  rfl

end Parameters

/-! ### Strongly regular types over a set -/

section Definitions

variable {L : Language.{u, v}} {U : Type w} [L.Structure U]

/-- The global type `p` in one variable `x` is **strongly regular over the set `A`**: it contains
the formula `x ≠ c` for every `c`, it is invariant over `A`, and for every set `B` that contains `A`
and has fewer than `κ` elements and every element `a`, either `a` realizes `p|_B` or
`p|_B ⊢ p|_{B ∪ {a}}`. In the literature the pair `(p(x), x = x)` is called strongly regular if this
holds for some set `A` with fewer than `κ` elements. -/
structure IsStronglyRegularOver (κ : Cardinal.{w}) (A : Set U) (p : L.GlobalType U Unit) :
    Prop where
  /-- The type contains the formula `x ≠ c`. -/
  contains_ne : ∀ c : U,
    p.Contains ((Term.var (.inl ())).equal (Term.var (.inr ()))).not fun _ : Unit => c
  /-- The type is invariant over `A`. -/
  isInvariant : p.IsInvariant A
  /-- An element that does not realize `p|_B` has no influence on `p|_B`. -/
  realizes_or : ∀ (B : Set U) (a : U), A ⊆ B → #B < κ →
    p.Realizes B (fun _ => a) ∨ RestrictionImplies p B (insert a B)

/-- The definition of the paper is the case where `A` is empty. -/
theorem isStronglyRegularOver_empty_iff {κ : Cardinal.{w}} {p : L.GlobalType U Unit} :
    IsStronglyRegularOver κ ∅ p ↔ IsStronglyRegular κ p :=
  ⟨fun h => ⟨h.contains_ne, h.isInvariant, fun B a => h.realizes_or B a (empty_subset B)⟩,
    fun h => ⟨h.contains_ne, h.isInvariant, fun B a _ => h.realizes_or B a⟩⟩

end Definitions

/-! ### Uniqueness -/

variable {C : Type w} [Group C] {κ : Cardinal.{w}} {A A' B : Set C}
  {p q : Language.group.GlobalType C Unit}

namespace IsStronglyRegularOver

/-- Let `g` and `a` be such that `c` is `g * a` or `a * g`, and let `ψ(x)` be the formula
`g * x ≠ c` or `x * g ≠ c`. If the type contains `ψ`, and if `g` belongs to `B`, then `c` realizes
`p|_B` whenever `a` does. -/
private theorem realizes_of_formula (hp : IsStronglyRegularOver κ A p) (hAB : A ⊆ B)
    (hB : #B < κ) {a c g : C} (hg : g ∈ B) (ha : p.Realizes B fun _ => a)
    (ψ : Language.group.Formula (Unit ⊕ (Unit ⊕ Unit)))
    (hψ : p.Contains ψ (Sum.elim (fun _ => g) fun _ => c))
    (hac : ¬ ψ.Realize (Sum.elim (fun _ => a) (Sum.elim (fun _ => g) fun _ => c))) :
    p.Realizes B fun _ => c := by
  refine (hp.realizes_or B c hAB hB).resolve_right fun h => hac ?_
  refine ((h.realizes ha).realize_iff ψ _ ?_).1 hψ
  rintro (i | i)
  · exact mem_insert_of_mem c hg
  · exact mem_insert c B

/-- If `a` realizes `p|_B` and `g` belongs to `B`, then `g * a` realizes `p|_B`. -/
theorem realizes_mul_left (hp : IsStronglyRegularOver κ A p) (hAB : A ⊆ B) (hB : #B < κ) {a g : C}
    (hg : g ∈ B) (ha : p.Realizes B fun _ => a) : p.Realizes B fun _ => g * a := by
  -- the formula `y * x ≠ z`
  refine hp.realizes_of_formula hAB hB hg ha
    (Term.equal (Term.var (.inr (.inl ())) * Term.var (.inl ())) (Term.var (.inr (.inr ())))).not
    ((contains_congr fun x => ?_).1 (hp.contains_ne (g⁻¹ * (g * a)))) ?_
  · rw [Formula.realize_not, Formula.realize_not, Formula.realize_equal, Formula.realize_equal,
      TauCeti.Group.realize_mul]
    exact not_congr (eq_inv_mul_iff_mul_eq (a := x ()))
  · rw [Formula.realize_not, Formula.realize_equal, TauCeti.Group.realize_mul, not_not]
    rfl

/-- If `a` realizes `p|_B` and `g` belongs to `B`, then `a * g` realizes `p|_B`. -/
theorem realizes_mul_right (hp : IsStronglyRegularOver κ A p) (hAB : A ⊆ B) (hB : #B < κ)
    {a g : C} (hg : g ∈ B) (ha : p.Realizes B fun _ => a) : p.Realizes B fun _ => a * g := by
  -- the formula `x * y ≠ z`
  refine hp.realizes_of_formula hAB hB hg ha
    (Term.equal (Term.var (.inl ()) * Term.var (.inr (.inl ()))) (Term.var (.inr (.inr ())))).not
    ((contains_congr fun x => ?_).1 (hp.contains_ne (a * g * g⁻¹))) ?_
  · rw [Formula.realize_not, Formula.realize_not, Formula.realize_equal, Formula.realize_equal,
      TauCeti.Group.realize_mul]
    exact not_congr (eq_mul_inv_iff_mul_eq (a := x ()))
  · rw [Formula.realize_not, Formula.realize_equal, TauCeti.Group.realize_mul, not_not]
    rfl

/-- The restrictions of two strongly regular types to a small set have a common realization. -/
theorem exists_realizes (hκ : ℵ₀ ≤ κ) (hC : Language.group.IsSaturated κ C)
    (hp : IsStronglyRegularOver κ A p) (hq : IsStronglyRegularOver κ A' q) (hAB : A ⊆ B)
    (hAB' : A' ⊆ B) (hB : #B < κ) :
    ∃ x : C, p.Realizes B (fun _ => x) ∧ q.Realizes B fun _ => x := by
  have hins (x : C) : #(insert x B : Set C) < κ :=
    Cardinal.mk_insert_le.trans_lt
      (Cardinal.add_lt_of_lt hκ hB (Cardinal.one_lt_aleph0.trans_le hκ))
  have hunit : Cardinal.lift.{w} #Unit < Cardinal.lift.{0} κ := by
    simpa using Cardinal.one_lt_aleph0.trans_le hκ
  obtain ⟨a, ha⟩ := GlobalType.exists_realizes hC hκ hunit hB p
  obtain ⟨b, hb⟩ := GlobalType.exists_realizes hC hκ hunit (hins (a ())) q
  rcases hp.realizes_or B (b ()) hAB hB with h | h
  · exact ⟨b (), h, hb.mono (subset_insert _ _)⟩
  · refine ⟨a () * b (), ?_, ?_⟩
    · exact (hp.realizes_mul_right (hAB.trans (subset_insert _ _)) (hins (b ()))
        (mem_insert _ _) (h.realizes ha)).mono (subset_insert _ _)
    · exact (hq.realizes_mul_left (hAB'.trans (subset_insert _ _)) (hins (a ()))
        (mem_insert _ _) hb).mono (subset_insert _ _)

end IsStronglyRegularOver

/-- **A group has at most one strongly regular type.** Let `C` be a group that is `κ`-saturated for
an infinite cardinal `κ`. Let `p` and `q` be global types that are strongly regular over sets with
fewer than `κ` elements. Then `p = q`. -/
theorem eq_of_isStronglyRegularOver (hκ : ℵ₀ ≤ κ) (hC : Language.group.IsSaturated κ C)
    (hA : #A < κ) (hA' : #A' < κ) (hp : IsStronglyRegularOver κ A p)
    (hq : IsStronglyRegularOver κ A' q) : p = q := by
  refine globalType_ext fun n ψ b => ?_
  -- a small set that contains `A`, `A'` and the parameters `b`
  have hB : #(A ∪ A' ∪ range b : Set C) < κ :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ
      ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ hA hA'))
      ((finite_range b).mk_lt_aleph0.trans_le hκ))
  obtain ⟨x, hx, hx'⟩ := hp.exists_realizes hκ hC hq
    (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left) hB
  have hb (i : Fin n) : b i ∈ A ∪ A' ∪ range b := .inr (mem_range_self i)
  rw [hx.realize_iff ψ b hb, hx'.realize_iff ψ b hb]

/-- **A regular group has exactly one strongly regular type.** -/
theorem IsRegularGroup.existsUnique (h : IsRegularGroup κ C) :
    ∃! p : Language.group.GlobalType C Unit, IsStronglyRegular κ p := by
  obtain ⟨hκ, hC, p, hp⟩ := h
  have h₀ : #(∅ : Set C) < κ := by simpa using Cardinal.aleph0_pos.trans hκ
  exact ⟨p, hp, fun q hq => eq_of_isStronglyRegularOver hκ.le hC.isSaturated h₀ h₀
    (isStronglyRegularOver_empty_iff.2 hq) (isStronglyRegularOver_empty_iff.2 hp)⟩

/-- **The generic type is the only strongly regular type.** Let `C` be an elementary extension of a
group `G` with a homogeneous pregeometry, and let `C` be `κ`-saturated for an infinite cardinal `κ`.
Then every global type that is strongly regular over some set with fewer than `κ` elements is the
type of all formulas `φ(x)` such that every element of `C` is a product of two elements that satisfy
`φ`. -/
theorem eq_genericType {G : Type u} [Group G] {cl : ClosureOperator (Set G)}
    (h : IsHomogeneousPregeometry G cl) (f : G ↪ₑ[Language.group] C) (hκ : ℵ₀ ≤ κ)
    (hC : Language.group.IsSaturated κ C) (hA : #A < κ) (hq : IsStronglyRegularOver κ A q) :
    q = genericType h f :=
  eq_of_isStronglyRegularOver hκ hC hA (by simpa using Cardinal.aleph0_pos.trans_le hκ) hq
    (isStronglyRegularOver_empty_iff.2 (isStronglyRegular_genericType h f κ))

end P0038
