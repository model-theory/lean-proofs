module

public import Formalized.P0038.LargeSets
import Mathlib.Data.Finset.Sort

/-!
# P0038: the generic type of an elementary extension

Let `G` be a group with a pregeometry of infinite dimension that has property (H), and let `C` be an
elementary extension of `G`. Consider the formulas `φ(x)` with parameters from `C` for which every
element of `C` is a product of two elements that satisfy `φ`. This file contains Proposition 2.5 of
the paper: these formulas are a complete type over `C`, the *generic type*, and this type is
definable over the empty set, strongly regular and generically stable.

The definitions are those of the paper, for global types that are invariant under automorphisms:

* `P0038.IsDefinableOverEmpty p`: the global type `p` is definable over the empty set;
* `P0038.RestrictionImplies p A B`: `p|_A ⊢ p|_B`, that is, every formula in `p` with parameters
  from `B` follows from a formula in `p` with parameters from `A`;
* `P0038.IsStronglyRegular κ p`: the pair `(p(x), x = x)` is strongly regular, where a set is small
  if it has fewer than `κ` elements;
* `P0038.IsGenericallyStable p`: the global type `p` is generically stable;
* `P0038.IsRegularGroup κ C`: the group `C` is regular. It is a monster model for the uncountable
  cardinal `κ`, and it has a strongly regular type.

They follow A. Pillay and P. Tanović, *Generic stability, regularity, and quasiminimality*, in:
Models, logics, and higher-dimensional categories, CRM Proc. Lecture Notes 53 (2011), 189–211, in
the form in which T. Gogacz and K. Krupiński state them, *On regular groups and fields*, J. Symb.
Log. 79 (2014), 826–844, Section 1.

The main results are `P0038.genericType`, `P0038.contains_genericType_iff`,
`P0038.isDefinableOverEmpty_genericType`, `P0038.isStronglyRegular_genericType` and
`P0038.isGenericallyStable_genericType`. They hold for every elementary extension `C`. That `C` is
saturated is needed in the definition of a regular group, and for the theorem that a regular group
has only one generic type (`Formalized.P0038.Unique`).
-/

@[expose] public section

universe u v w u₁

open FirstOrder FirstOrder.Language Set
open scoped Cardinal Pointwise

namespace P0038

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### Definitions -/

section Definitions

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type u₁}

/-- The global type `p` is **definable over the empty set**: for every formula `φ(x, y)` without
parameters there is a formula `δ(y)` without parameters such that `φ(x, b)` belongs to `p` if and
only if `b` satisfies `δ`. -/
def IsDefinableOverEmpty (p : L.GlobalType U α) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)), ∃ δ : L.Formula (Fin n), ∀ b : Fin n → U,
    p.Contains φ b ↔ δ.Realize b

/-- `p|_A ⊢ p|_B`: every formula in the global type `p` with parameters from `B` follows from a
formula in `p` with parameters from `A`. (The formulas in `p` with parameters from `A` are closed
under finite conjunctions, so one formula is enough.) -/
def RestrictionImplies (p : L.GlobalType U α) (A B : Set U) : Prop :=
  ∀ ψ : L.Formula (α ⊕ B), p.Contains ψ (fun b => (b : U)) →
    ∃ θ : L.Formula (α ⊕ A), p.Contains θ (fun a => (a : U)) ∧
      ∀ x : α → U, θ.Realize (Sum.elim x fun a => (a : U)) →
        ψ.Realize (Sum.elim x fun b => (b : U))

/-- If `p|_A ⊢ p|_B`, then every realization of `p|_A` is a realization of `p|_B`. -/
theorem RestrictionImplies.realizes {p : L.GlobalType U α} {A B : Set U}
    (h : RestrictionImplies p A B) {x : α → U} (hx : p.Realizes A x) : p.Realizes B x := by
  intro ψ hψ
  obtain ⟨θ, hθ, hθψ⟩ := h ψ hψ
  exact hθψ x (hx θ hθ)

/-- The global type `p` in one variable `x` is **strongly regular**, more precisely, the pair
`(p(x), x = x)` is strongly regular. This means that `p` contains the formula `x ≠ c` for every `c`,
that `p` is invariant over the empty set, and that for every set `B` with fewer than `κ` elements
and every element `a`, either `a` realizes `p|_B` or `p|_B ⊢ p|_{B ∪ {a}}`. -/
structure IsStronglyRegular (κ : Cardinal.{w}) (p : L.GlobalType U Unit) : Prop where
  /-- The type contains the formula `x ≠ c`. -/
  contains_ne : ∀ c : U,
    p.Contains ((Term.var (.inl ())).equal (Term.var (.inr ()))).not fun _ : Unit => c
  /-- The type is invariant, that is, it is fixed by all automorphisms if the structure is strongly
  homogeneous (`P0038.isInvariant_empty_iff`). -/
  isInvariant : p.IsInvariant ∅
  /-- An element that does not realize `p|_B` has no influence on `p|_B`. -/
  realizes_or : ∀ (B : Set U) (a : U), #B < κ →
    p.Realizes B (fun _ => a) ∨ RestrictionImplies p B (insert a B)

/-- The global type `p`, which is invariant over the empty set, is **generically stable**: for every
formula `φ(x, b)` with parameters there is a number `n` such that for every Morley sequence
`a₀, a₁, …` of `p` over the empty set at most `n` elements `aᵢ` satisfy `φ(x, b)`, or at most `n`
elements `aᵢ` do not satisfy `φ(x, b)`. If the structure is `ℵ₁`-saturated, then there are Morley
sequences (`FirstOrder.Language.GlobalType.exists_isMorleySequence`). -/
def IsGenericallyStable (p : L.GlobalType U α) : Prop :=
  p.IsInvariant ∅ ∧ ∀ (m : ℕ) (φ : L.Formula (α ⊕ Fin m)) (b : Fin m → U), ∃ n : ℕ,
    ∀ a : ℕ → α → U, p.IsMorleySequence ∅ a →
      {i | φ.Realize (Sum.elim (a i) b)}.encard ≤ n ∨
        {i | ¬ φ.Realize (Sum.elim (a i) b)}.encard ≤ n

/-- The group `C` is **regular**, with respect to the uncountable cardinal `κ`: it is `κ`-saturated
and strongly `κ`-homogeneous, and it has a global type `p` such that `(p(x), x = x)` is strongly
regular. -/
def IsRegularGroup (κ : Cardinal.{w}) (C : Type w) [Group C] : Prop :=
  ℵ₀ < κ ∧ Language.group.IsMonster κ C ∧
    ∃ p : Language.group.GlobalType C Unit, IsStronglyRegular κ p

/-- A type that is definable over the empty set is invariant over the empty set. -/
theorem IsDefinableOverEmpty.isInvariant {p : L.GlobalType U α} (hp : IsDefinableOverEmpty p) :
    p.IsInvariant ∅ := by
  intro n φ b c hbc
  obtain ⟨δ, hδ⟩ := hp n φ
  rw [hδ, hδ]
  exact (hbc.comp Sum.inl) δ

/-- In a strongly homogeneous structure, a global type is invariant over the empty set if and only
if it is fixed by all automorphisms of the structure. -/
theorem isInvariant_empty_iff {κ : Cardinal.{w}} (hU : L.IsMonster κ U) (hκ : ℵ₀ ≤ κ)
    {p : L.GlobalType U α} : p.IsInvariant ∅ ↔ ∀ (σ : U ≃[L] U) (n : ℕ)
      (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → U), p.Contains φ (σ ∘ b) ↔ p.Contains φ b := by
  constructor
  · intro hp σ n φ b
    refine hp n φ _ _ fun ψ => ?_
    refine Iff.trans (iff_of_eq (congrArg _ ?_))
      (σ.sameType (Sum.elim b fun c : (∅ : Set U) => (c : U)) ψ).symm
    ext (i | c)
    · rfl
    · exact c.2.elim
  · intro hp n φ b c hbc
    obtain ⟨σ, hσ⟩ := hU.exists_equiv (ι := ULift.{w} (Fin n)) (b ∘ ULift.down) (c ∘ ULift.down)
      ((Cardinal.mk_lt_aleph0 _).trans_le hκ) ((hbc.comp Sum.inl).comp ULift.down)
    rw [← hp σ n φ b]
    exact iff_of_eq (congrArg _ (funext fun i => (hσ ⟨i⟩)))

end Definitions

/-! ### The generic type -/

variable {G : Type u} [Group G] {cl : ClosureOperator (Set G)} {C : Type w} [Group C]

/-- **The generic type** of an elementary extension `C` of `G`. It consists of all formulas `φ(x)`
with parameters from `C` such that every element of `C` is a product of two elements that satisfy
`φ`. -/
def genericType (h : IsHomogeneousPregeometry G cl) (f : G ↪ₑ[Language.group] C) :
    Language.group.GlobalType C Unit where
  formulas := {φ | solutions φ (id : C → C) * solutions φ (id : C → C) = univ}
  exists_realize t ht := by
    obtain ⟨x, hx⟩ := realize_commonFormula.1 (forall_realize f
      (fun b => realize_commonFormula.2 (h.exists_forall_mem_solutions t b)) id)
      fun φ hφ => (realize_prodFormula (b := id)).2 (ht hφ)
    exact ⟨fun _ => x, hx⟩
  mem_or_not_mem φ := by
    have hφ : ((prodFormula φ.not).iff (prodFormula φ).not).Realize (id : C → C) :=
      forall_realize f (fun b => Formula.realize_iff.2 (h.prodFormula_not φ b)) id
    rw [Formula.realize_iff, Formula.realize_not, realize_prodFormula, realize_prodFormula] at hφ
    exact or_iff_not_imp_left.2 hφ.2

variable (h : IsHomogeneousPregeometry G cl) (f : G ↪ₑ[Language.group] C)

/-- The formula `φ(x, b)` belongs to the generic type if and only if every element of the group is a
product of two elements that satisfy `φ(x, b)`. -/
theorem contains_genericType_iff {β : Type*} {φ : Language.group.Formula (Unit ⊕ β)} {b : β → C} :
    (genericType h f).Contains φ b ↔ solutions φ b * solutions φ b = univ := by
  have : solutions (φ.relabel (Sum.map id b)) (id : C → C) = solutions φ b := by
    ext x
    exact GlobalType.contains_iff_realize fun _ => x
  rw [← this]
  rfl

theorem contains_genericType_iff_realize {β : Type*} {φ : Language.group.Formula (Unit ⊕ β)}
    {b : β → C} : (genericType h f).Contains φ b ↔ (prodFormula φ).Realize b :=
  (contains_genericType_iff h f).trans realize_prodFormula.symm

/-- **The generic type is definable over the empty set.** -/
theorem isDefinableOverEmpty_genericType : IsDefinableOverEmpty (genericType h f) :=
  fun _ φ => ⟨prodFormula φ, fun _ => contains_genericType_iff_realize h f⟩

/-- **The generic type is strongly regular.** -/
theorem isStronglyRegular_genericType (κ : Cardinal.{w}) :
    IsStronglyRegular κ (genericType h f) where
  contains_ne c := (contains_genericType_iff_realize h f (φ := neFormula)).2
    (forall_realize f h.prodFormula_ne _)
  isInvariant := (isDefinableOverEmpty_genericType h f).isInvariant
  realizes_or B a _ := by
    classical
    refine or_iff_not_imp_left.2 fun ha ψ₀ hψ₀ => ?_
    -- a formula `θ` that `a` satisfies and that is not in the generic type
    simp only [GlobalType.Realizes, not_forall] at ha
    obtain ⟨θ, hθ, haθ⟩ := ha
    have hθ' : ¬ (prodFormula θ.not).Realize fun c : B => (c : C) := by
      rw [← contains_genericType_iff_realize h f, GlobalType.contains_not, not_not]
      exact hθ
    -- we write `ψ₀` as a formula `ψ(x, a, b)` with parameters `b` from `B`
    let r (c : (insert a B : Set C)) : Unit ⊕ B :=
      if hc : (c : C) ∈ B then .inr ⟨c, hc⟩ else .inl ()
    have hr : (Sum.elim (fun _ => a) (fun c : B => (c : C))) ∘ r =
        fun c : (insert a B : Set C) => (c : C) := by
      funext c
      by_cases hc : (c : C) ∈ B
      · simp [r, hc]
      · simpa [r, hc] using (c.2.resolve_right hc).symm
    let ψ : Language.group.Formula (Unit ⊕ (Unit ⊕ B)) := ψ₀.relabel (Sum.map id r)
    have hψ : solutions ψ (Sum.elim (fun _ => a) (fun c : B => (c : C))) =
        solutions ψ₀ fun c : (insert a B : Set C) => (c : C) := by
      ext x
      refine Formula.realize_relabel.trans (iff_of_eq (congrArg _ ?_))
      rw [Sum.elim_comp_map, hr]
      rfl
    -- the exceptions
    have hε : ¬ (prodFormula (exceptions θ.not ψ)).Realize fun c : B => (c : C) := by
      have := forall_realize f (χ := (prodFormula θ.not).not.imp
        (prodFormula (exceptions θ.not ψ)).not)
        (fun b => Formula.realize_imp.2 (h.not_prodFormula_exceptions θ.not ψ b))
        fun c : B => (c : C)
      exact Formula.realize_imp.1 this hθ'
    refine ⟨(exceptions θ.not ψ).not, ?_, fun x hx => ?_⟩
    · rwa [GlobalType.contains_not, contains_genericType_iff_realize]
    · by_contra hxψ
      have hx' : x () ∉ solutions (exceptions θ.not ψ) fun c : B => (c : C) := hx
      refine hx' (mem_solutions_exceptions.2 ⟨a, Formula.realize_not.2 haθ, ?_,
        fun hxψ' => hxψ (hψ.subset hxψ')⟩)
      rw [realize_prodFormula, hψ, ← contains_genericType_iff h f]
      exact hψ₀

/-- **Independent sequences and Morley sequences.** Let `a` be an injective sequence in `G` with an
independent image, and let `c₀, …, cₙ₋₁` be elements of `C` such that every `cᵢ` realizes the
restriction of the generic type to the set of all `cⱼ` with `j < i`. Then `a₀, …, aₙ₋₁` and
`c₀, …, cₙ₋₁` satisfy the same formulas. -/
theorem sameType_of_isIndependentOver {a : ℕ → G} (ha : Function.Injective a)
    (hind : cl.IsIndependentOver ∅ (range a)) {n : ℕ} {c : Fin n → C}
    (hc : ∀ i, (genericType h f).Realizes {x | ∃ j < i, x = c j} fun _ => c i) :
    Language.group.SameType (fun i : Fin n => a i) c := by
  induction n with
  | zero =>
    rw [show c = f ∘ fun i : Fin 0 => a i from Subsingleton.elim _ _]
    exact f.sameType _
  | succ n ih =>
    intro φ
    have ih' : Language.group.SameType (fun i : Fin n => a i) (c ∘ Fin.castSucc) := by
      refine ih fun i => (hc i.castSucc).mono ?_
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.2 hj, rfl⟩
    -- the last variable is separated from the others
    have hC := (hc (Fin.last n)).realize_iff (splitLast φ) (c ∘ Fin.castSucc)
      fun i => ⟨i.castSucc, Fin.castSucc_lt_last i, rfl⟩
    rw [contains_genericType_iff_realize h f, ← ih'] at hC
    refine Iff.trans ?_ (hC.trans mem_solutions_splitLast)
    refine (mem_solutions_splitLast (d := fun i : Fin (n + 1) => a i)).symm.trans ?_
    -- in `G`: the element `aₙ` is not in the closure of the elements before
    let A : Set G := range fun i : Fin n => a i
    have hA : a n ∉ cl A := by
      refine fun hn => hind.notMem_closure (mem_range_self n) (cl.monotone ?_ hn)
      rintro _ ⟨i, rfl⟩
      exact .inr ⟨mem_range_self _, fun hi => i.2.ne (ha hi)⟩
    obtain ⟨s, hs⟩ := h.exists_finset (splitLast φ)
    obtain ⟨hs₁, hs₂⟩ := hs (fun i : Fin n => a i) A (finite_range _) fun i _ =>
      cl.le_closure _ (mem_range_self i)
    refine ⟨fun hn => ?_, fun hn => hs₁.1 hn hA⟩
    by_contra hcon
    exact hA (hs₂.1 hcon hn)

/-- Let `c₀, c₁, …` be a Morley sequence of the generic type over the empty set, and let `b` be a
tuple of `m` elements. Then `cᵢ` satisfies `φ(x, b)` if and only if `φ(x, b)` belongs to the generic
type, with at most `m` exceptions `i`. -/
theorem encard_le_of_isMorleySequence {m : ℕ} (φ : Language.group.Formula (Unit ⊕ Fin m))
    (b : Fin m → C) {c : ℕ → Unit → C} (hc : (genericType h f).IsMorleySequence ∅ c) :
    {i | ¬ (φ.Realize (Sum.elim (c i) b) ↔ (genericType h f).Contains φ b)}.encard ≤ m := by
  classical
  by_contra hcon
  -- otherwise there are `m + 1` exceptions
  obtain ⟨t, ht, htm⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 hcon))
  have htf : t.Finite := finite_of_encard_eq_coe (k := m + 1) (by simpa using htm)
  have htc : htf.toFinset.card = m + 1 := by
    have := htf.encard_eq_coe_toFinset_card.symm.trans htm
    exact_mod_cast this
  let e := htf.toFinset.orderEmbOfFin htc
  have he (i : Fin (m + 1)) : e i ∈ t := htf.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ htc i)
  -- an independent sequence in `G`
  obtain ⟨I, hI, hind⟩ := h.exists_infinite
  let a (i : ℕ) : G := hI.natEmbedding I i
  have ha : Function.Injective a := Subtype.val_injective.comp (hI.natEmbedding I).injective
  have haI : range a ⊆ I := by
    rintro _ ⟨i, rfl⟩
    exact (hI.natEmbedding I i).2
  have hac : Language.group.SameType (fun i : Fin (m + 1) => a i) fun i => c (e i) () := by
    refine sameType_of_isIndependentOver h f ha (hind.mono haI) fun i => (hc (e i)).mono ?_
    rintro _ ⟨j, hj, rfl⟩
    exact .inr ⟨e j, e.lt_iff_lt.2 hj, (), rfl⟩
  -- a formula says that one of `m + 1` elements is not an exception
  have hG : (testFormula φ).Realize fun i : Fin (m + 1) => a i :=
    realize_testFormula.2 fun b => h.exists_mem_solutions_iff φ b
      (ha.comp Fin.val_injective) (hind.mono ((range_comp_subset_range _ a).trans haI))
  obtain ⟨i, hi⟩ := realize_testFormula.1 ((hac _).1 hG) b
  refine ht (he i) ?_
  rw [contains_genericType_iff_realize]
  exact hi

/-- **The generic type is generically stable.** For a formula `φ(x, b)`, the number `n` in the
definition is the number of the parameters `b`. -/
theorem isGenericallyStable_genericType : IsGenericallyStable (genericType h f) := by
  refine ⟨(isDefinableOverEmpty_genericType h f).isInvariant, fun m φ b => ⟨m, fun c hc => ?_⟩⟩
  have hm := encard_le_of_isMorleySequence h f φ b hc
  by_cases hφ : (genericType h f).Contains φ b
  · refine .inr ((encard_le_encard fun i hi => ?_).trans hm)
    exact fun hcon => hi (hcon.2 hφ)
  · refine .inl ((encard_le_encard fun i hi => ?_).trans hm)
    exact fun hcon => hφ (hcon.1 hi)

/-- **Sufficiently saturated elementary extensions are regular groups.** Let `C` be an elementary
extension of `G` that is `κ`-saturated and strongly `κ`-homogeneous for an uncountable cardinal `κ`.
Then `C` is a regular group. -/
theorem isRegularGroup (h : IsHomogeneousPregeometry G cl) (f : G ↪ₑ[Language.group] C)
    {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) (hC : Language.group.IsMonster κ C) : IsRegularGroup κ C :=
  ⟨hκ, hC, genericType h f, isStronglyRegular_genericType h f κ⟩

end P0038
