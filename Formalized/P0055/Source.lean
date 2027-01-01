module

public import Formalized.Common.DefinableGroupInfinite
public import Formalized.P0055
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.Bases.Basic
public import TauCeti.ModelTheory.Saturation.Basic

/-!
# P0055: the conjecture in the terms of its source

This file is not needed for the answer to the question. It is a check of the definitions. It states
the conjecture a second time, in the terms of the paper that it is taken from, and it proves that
this statement is equivalent to `P0055.Conjecture κ`. The paper is N. Yao and Z. Zhang, *On
definable f-generic groups and minimal flows in p-adically closed fields*, arXiv:2310.20110. The
definitions are on the pages 1, 2 and 5, and the conjecture is Conjecture 1.9 on page 4.

* A *definable group* is a definable set `X ⊆ Uⁿ` with a group operation whose graph is definable
  (`P0055.IsDefinableGroup`).
* It is *definably amenable* if there is a Keisler measure on it that is invariant under left
  translation (`P0055.IsDefinablyAmenable`).
* A *global type* is a complete type over the monster model `U` (`P0055.GlobalCompleteType`). Here
  this is a complete type in the sense of Mathlib, in the language that has a name for each element
  of `U`.
* A group is a *dfg group* if there are a global type on it and a small submodel `M₀` such that all
  left translates of the type are definable over `M₀`. It is an *fsg group* if there are a global
  type on it and a small submodel `M₀` such that all left translates of the type are finitely
  satisfiable in `M₀`. These notions are needed for a definable subgroup of `X`
  (`P0055.SubgroupDfg`) and for the quotient of `X` by a definable normal subgroup
  (`P0055.QuotientFsg`).

The definitions in `Formalized.Common.DefinableGroup` have another form. There, a definable group is
a group `Γ` with a bijection from a definable set onto `Γ`, or more generally a group that is
definable in `U^eq`, and a global type is an ultrafilter on the Boolean algebra of the definable
subsets of the group.

In the paper, an extension of a group `C` by a group `H` is given by a definable exact sequence
`1 → H → X → C → 1`. Here `C` is replaced by the quotient `X/H`, and it is not required that this
quotient is isomorphic to a group that is definable in `U`. This makes the conjecture weaker, and
its negation stronger.

## Main results

* `P0055.typeDfg_iff`, `P0055.typeFsg_iff`: for every group that is definable in `U` or in `U^eq`,
  the definitions of dfg groups and fsg groups with complete types over `U` are equivalent to the
  definitions in `Formalized.Common.DefinableGroup`.
* `P0055.sourceConjecture_iff`: the two statements of the conjecture are equivalent.
* `P0055.not_sourceConjecture`: the conjecture is false for every uncountable `κ`.
* `P0055.conclusion_holds`: the conclusion of the conjecture is true for some infinite groups, for
  example for the additive group of an infinite vector space over a finite prime field. So the
  conclusion does not fail for a trivial reason. There are more tests of the definitions in
  `Formalized.Common.DefinableGroupFinite` and `Formalized.Common.DefinableGroupInfinite`.
-/

@[expose] public section

universe u v w w'

open Cardinal FirstOrder FirstOrder.Language Set

namespace P0055

/-! ### Complete types over `U` -/

section Types

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {n : ℕ}

/-- The global types in `n` variables, that is, the complete types over the structure `U`, in the
sense of Mathlib. The language `L[[univ]]` has a name for each element of `U`. -/
abbrev GlobalCompleteType (L : Language.{u, v}) (U : Type w) [L.Structure U] (n : ℕ) :=
  (L[[(univ : Set U)]].completeTheory U).CompleteType (Fin n)

namespace GlobalCompleteType

/-- The formula `x ∈ S`, where `S ⊆ Uⁿ` is definable with parameters from `U`, belongs to the type:
one of the formulas that define `S` is in it. -/
def Contains (p : GlobalCompleteType L U n) (S : Set (Fin n → U)) : Prop :=
  ∃ ψ : L[[(univ : Set U)]].Formula (Fin n), S = {x | ψ.Realize x} ∧ Formula.equivSentence ψ ∈ p

theorem Contains.definable {p : GlobalCompleteType L U n} {S : Set (Fin n → U)}
    (h : p.Contains S) : (univ : Set U).Definable L S :=
  h.imp fun _ h => h.1

/-- Types are complete. -/
theorem contains_or_contains_compl (p : GlobalCompleteType L U n) {S : Set (Fin n → U)}
    (hS : (univ : Set U).Definable L S) : p.Contains S ∨ p.Contains Sᶜ := by
  obtain ⟨ψ, rfl⟩ := hS
  exact (p.mem_or_not_mem (Formula.equivSentence ψ)).imp (fun h => ⟨ψ, rfl, h⟩)
    fun h => ⟨ψ.not, by ext x; simp, h⟩

variable [Nonempty U]

/-- Types are finitely satisfiable in `U`. -/
theorem Contains.exists_mem {p : GlobalCompleteType L U n} {S₁ S₂ S₃ : Set (Fin n → U)}
    (h₁ : p.Contains S₁) (h₂ : p.Contains S₂) (h₃ : p.Contains S₃) :
    ∃ x ∈ S₁, x ∈ S₂ ∧ x ∈ S₃ := by
  classical
  obtain ⟨ψ₁, rfl, h₁⟩ := h₁
  obtain ⟨ψ₂, rfl, h₂⟩ := h₂
  obtain ⟨ψ₃, rfl, h₃⟩ := h₃
  obtain ⟨x, hx⟩ := p.exists_forall_mem_typeOf
    {Formula.equivSentence ψ₁, Formula.equivSentence ψ₂, Formula.equivSentence ψ₃}
    (by simp [insert_subset_iff, h₁, h₂, h₃])
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
    Theory.CompleteType.formula_mem_typeOf] at hx
  exact ⟨x, hx⟩

/-- It does not matter which formula is used to define the set. -/
theorem contains_setOf_realize {p : GlobalCompleteType L U n}
    {ψ : L[[(univ : Set U)]].Formula (Fin n)} :
    p.Contains {x | ψ.Realize x} ↔ Formula.equivSentence ψ ∈ p := by
  refine ⟨fun h => (p.mem_or_not_mem _).resolve_right fun h' => ?_, fun h => ⟨ψ, rfl, h⟩⟩
  have h' : p.Contains {x | ψ.Realize x}ᶜ := ⟨ψ.not, by ext; simp, h'⟩
  obtain ⟨x, hx, hx', -⟩ := h.exists_mem h' h
  exact hx' hx

/-- Types are closed under consequences. -/
theorem Contains.of_forall {p : GlobalCompleteType L U n} {S₁ S₂ S : Set (Fin n → U)}
    (h₁ : p.Contains S₁) (h₂ : p.Contains S₂) (hS : (univ : Set U).Definable L S)
    (h : ∀ x ∈ S₁, x ∈ S₂ → x ∈ S) : p.Contains S :=
  (p.contains_or_contains_compl hS).resolve_right fun h' =>
    let ⟨x, hx₁, hx₂, hx⟩ := h₁.exists_mem h₂ h'
    hx (h x hx₁ hx₂)

/-- For every ultrafilter on `Uⁿ` there is a type over `U` that consists of the formulas that hold
for almost all tuples. It is the type of a tuple in an ultrapower of `U`. -/
theorem exists_contains_iff_mem (F : Ultrafilter (Fin n → U)) : ∃ p : GlobalCompleteType L U n,
    ∀ S, (univ : Set U).Definable L S → (p.Contains S ↔ S ∈ F) := by
  have key (L' : Language) [L'.Structure U] : ∃ p : (L'.completeTheory U).CompleteType (Fin n),
      ∀ ψ : L'.Formula (Fin n), Formula.equivSentence ψ ∈ p ↔ {x | ψ.Realize x} ∈ F := by
    have : Nonempty ((F : Filter (Fin n → U)).Product fun _ => U) :=
      Ultraproduct.Product.instNonempty
    have : (F : Filter (Fin n → U)).Product (fun _ => U) ⊨ L'.completeTheory U :=
      (Theory.model_iff _).2 fun φ hφ =>
        (Ultraproduct.sentence_realize φ).2 (.of_forall fun _ => hφ)
    let a (i : Fin n) : (F : Filter (Fin n → U)).Product fun _ => U :=
      ((fun x => x i : (Fin n → U) → U) : _)
    exact ⟨(L'.completeTheory U).typeOf (M := (F : Filter (Fin n → U)).Product fun _ => U) a,
      fun ψ => Theory.CompleteType.formula_mem_typeOf.trans (Ultraproduct.realize_formula_cast ψ _)⟩
  obtain ⟨p, hp⟩ := key L[[(univ : Set U)]]
  refine ⟨p, fun S hS => ⟨fun ⟨ψ, h, hψ⟩ => h ▸ (hp ψ).1 hψ, fun h => ?_⟩⟩
  obtain ⟨ψ, rfl⟩ := hS
  exact ⟨ψ, rfl, (hp ψ).2 h⟩

end GlobalCompleteType

end Types

/-! ### The definitions of dfg groups and fsg groups with complete types -/

section Groups

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {Γ : Type w'} [Group Γ]
  (D : L.InterpGroup U Γ) (κ : Cardinal.{w})

/-- The usual definition of a **dfg group**: there are a complete type `p` over `U` that contains
the formula `x ∈ Γ` and a small elementary substructure `M₀` of `U` such that all left translates
`g p` are definable over `M₀`. This means that for every formula `φ(x, y)` without parameters, the
set of all tuples `b` such that `φ(g x, b)` belongs to `p` is definable with parameters from `M₀`.
Here an element of `Γ` satisfies a formula if one of the tuples that represent it does. -/
def TypeDfg : Prop :=
  ∃ p : GlobalCompleteType L U D.n, p.Contains D.carrier ∧
    ∃ M₀ : L.ElementarySubstructure U, #M₀ < κ ∧
      ∀ (g : Γ) (m : ℕ) (φ : L.Formula (Fin D.n ⊕ Fin m)), (M₀ : Set U).Definable L
        {b : Fin m → U | p.Contains {x | x ∈ D.carrier ∧
          ∃ y, (y ∈ D.carrier ∧ φ.Realize (Sum.elim y b)) ∧ D.proj y = g * D.proj x}}

/-- The usual definition of an **fsg group**: there are a complete type `p` over `U` that contains
the formula `x ∈ Γ` and a small elementary substructure `M₀` of `U` such that all left translates
`g p` are finitely satisfiable in `M₀`. This means that for every definable subset `S` of `Γ` such
that the formula `g x ∈ S` belongs to `p`, there is an element of `S` that is represented by a tuple
from `M₀`. -/
def TypeFsg : Prop :=
  ∃ p : GlobalCompleteType L U D.n, p.Contains D.carrier ∧
    ∃ M₀ : L.ElementarySubstructure U, #M₀ < κ ∧
      ∀ (g : Γ) (S : Set Γ), D.IsDefinable S →
        p.Contains {x | x ∈ D.carrier ∧ g * D.proj x ∈ S} →
          ∃ a ∈ D.carrier, (∀ i, a i ∈ M₀) ∧ D.proj a ∈ S

variable {D κ} [Nonempty U]

/-- A complete type over `U` that contains the formula `x ∈ Γ` gives a global type in the sense of
`FirstOrder.Language.InterpGroup.GlobalType`. -/
def GlobalCompleteType.toGlobalType (p : GlobalCompleteType L U D.n) (hp : p.Contains D.carrier) :
    D.GlobalType where
  sets := {S | p.Contains {x | x ∈ D.carrier ∧ D.proj x ∈ S}}
  isDefinable h := h.definable
  empty_notMem h := let ⟨_, hx, _⟩ := h.exists_mem h h; hx.2
  inter_mem h h' := h.of_forall h'
    (InterpGroup.IsDefinable.inter h.definable h'.definable) fun _ hx hx' => ⟨hx.1, hx.2, hx'.2⟩
  mem_of_superset h hS hS' := h.of_forall h hS' fun _ hx _ => ⟨hx.1, hS hx.2⟩
  mem_or_compl_mem hS := (p.contains_or_contains_compl hS).imp_right fun h =>
    hp.of_forall h hS.compl fun _ hx (hx' : ¬ _) => ⟨hx, fun h => hx' ⟨hx, h⟩⟩

/-- Every global type in the sense of `FirstOrder.Language.InterpGroup.GlobalType` is given by a
complete type over `U`. -/
theorem exists_globalCompleteType (q : D.GlobalType) : ∃ p : GlobalCompleteType L U D.n,
    p.Contains D.carrier ∧
      ∀ S, D.IsDefinable S → (S ∈ q.sets ↔ p.Contains {x | x ∈ D.carrier ∧ D.proj x ∈ S}) := by
  have huniv : (univ : Set Γ) ∈ q.sets := by
    have hd : D.IsDefinable univ := by simpa [InterpGroup.IsDefinable] using D.definable_carrier
    exact (q.mem_or_compl_mem hd).resolve_right (compl_univ (α := Γ) ▸ q.empty_notMem)
  -- There is an ultrafilter `F` on the group that contains the sets in `q`.
  let B : FilterBasis Γ := ⟨q.sets, ⟨univ, huniv⟩, fun h h' => ⟨_, q.inter_mem h h', Subset.rfl⟩⟩
  have : B.filter.NeBot := B.hasBasis.neBot_iff.2 fun hS =>
    ne_empty_iff_nonempty.1 fun h => q.empty_notMem (h ▸ hS)
  let F := Ultrafilter.of B.filter
  have hF {S : Set Γ} (hS : S ∈ q.sets) : S ∈ F := Ultrafilter.of_le _ (B.mem_filter_of_mem hS)
  -- Its image under a choice of representatives gives the type.
  choose r hr hr' using fun g => D.surjOn (mem_univ g)
  obtain ⟨p, hp⟩ := GlobalCompleteType.exists_contains_iff_mem (L := L) (F.map r)
  refine ⟨p, (hp _ D.definable_carrier).2 (Ultrafilter.mem_map.2 (Filter.univ_mem' hr)),
    fun S hS => ?_⟩
  have hS' : r ⁻¹' {x | x ∈ D.carrier ∧ D.proj x ∈ S} = S := by
    ext g
    simp [hr, hr']
  rw [hp _ hS, Ultrafilter.mem_map, hS']
  exact ⟨hF, fun h => (q.mem_or_compl_mem hS).resolve_right fun h' =>
    Ultrafilter.compl_mem_iff_notMem.1 (hF h') h⟩

/-- **The definition of dfg groups in `Formalized.Common.DefinableGroup` is equivalent to the usual
one**, for every group that is definable in `U` or in `U^eq`. -/
theorem typeDfg_iff : TypeDfg D κ ↔ D.IsDfg κ := by
  constructor
  · rintro ⟨p, hp, M₀, hM₀, h⟩
    exact ⟨p.toGlobalType hp, M₀, hM₀, h⟩
  · rintro ⟨q, M₀, hM₀, h⟩
    obtain ⟨p, hp, hq⟩ := exists_globalCompleteType q
    refine ⟨p, hp, M₀, hM₀, fun g m φ => ?_⟩
    convert h g m φ using 1
    ext b
    exact (hq _ ((D.isDefinable_image (definable_realize_elim φ b)).preimage_mul_left g)).symm

/-- **The definition of fsg groups in `Formalized.Common.DefinableGroup` is equivalent to the usual
one**, for every group that is definable in `U` or in `U^eq`. -/
theorem typeFsg_iff : TypeFsg D κ ↔ D.IsFsg κ := by
  constructor
  · rintro ⟨p, hp, M₀, hM₀, h⟩
    exact ⟨p.toGlobalType hp, M₀, hM₀, h⟩
  · rintro ⟨q, M₀, hM₀, h⟩
    obtain ⟨p, hp, hq⟩ := exists_globalCompleteType q
    exact ⟨p, hp, M₀, hM₀, fun g S hS h' => h g S hS ((hq _ (hS.preimage_mul_left g)).2 h')⟩

end Groups

/-! ### The conjecture -/

section Definitions

variable (L : Language.{u, v}) {U : Type w} [L.Structure U] {n : ℕ} {X : Set (Fin n → U)}

/-- The subset `S` of `X ⊆ Uⁿ` is definable with parameters from `U`. -/
def IsDefinableSubset (S : Set X) : Prop :=
  (univ : Set U).Definable L (Subtype.val '' S)

variable (X) [Group X]

/-- The set `X ⊆ Uⁿ` with the given multiplication is a **definable group**: `X` and the graph of
the multiplication are definable with parameters from `U`. -/
def IsDefinableGroup : Prop :=
  (univ : Set U).Definable L X ∧
    (univ : Set U).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → U | ∃ a b : X,
      z ∘ Sum.inl ∘ Sum.inl = a ∧ z ∘ Sum.inl ∘ Sum.inr = b ∧ z ∘ Sum.inr = (a * b : X)}

/-- The definable group `X` is **definably amenable**: there is a Keisler measure on `X`, that is, a
finitely additive probability measure on the definable subsets of `X`, that is invariant under left
translation. -/
def IsDefinablyAmenable : Prop :=
  ∃ μ : Set X → ℝ, μ univ = 1 ∧ (∀ S, IsDefinableSubset L S → 0 ≤ μ S) ∧
    (∀ S S', IsDefinableSubset L S → IsDefinableSubset L S' → Disjoint S S' →
      μ (S ∪ S') = μ S + μ S') ∧
    ∀ (g : X) (S : Set X), IsDefinableSubset L S → μ ((g * ·) '' S) = μ S

variable {X} (H : Subgroup X) (κ : Cardinal.{w})

/-- The definable subgroup `H` of `X` is a **dfg group**: there are a complete type `p` over `U`
that contains the formula `x ∈ H` and a small elementary substructure `M₀` of `U` such that for all
`g ∈ H` the left translate `g p` is definable over `M₀`. This means that for every formula `φ(x, y)`
without parameters, the set of all tuples `b` such that the formula `φ(g x, b)` belongs to `p` is
definable with parameters from `M₀`. -/
def SubgroupDfg : Prop :=
  ∃ p : GlobalCompleteType L U n, p.Contains (Subtype.val '' (H : Set X)) ∧
    ∃ M₀ : L.ElementarySubstructure U, #M₀ < κ ∧
      ∀ g ∈ H, ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)), (M₀ : Set U).Definable L
        {b : Fin m → U | p.Contains (Subtype.val ''
          {x : X | x ∈ H ∧ φ.Realize (Sum.elim ((g * x : X) : Fin n → U) b)})}

/-- The quotient `X/H` of `X` by the definable normal subgroup `H` is an **fsg group**: there are a
complete type `p` over `U` that contains the formula `x ∈ X` and a small elementary substructure
`M₀` of `U` such that all left translates of the type of the coset `x H` are finitely satisfiable in
`M₀`. This means that for every `g ∈ X` and every definable set `S` of cosets such that the formula
`g x H ∈ S` belongs to `p`, one of the cosets in `S` has a representative in `M₀`. If `M₀` contains
the parameters that are used in the definitions of `X` and `H`, then the cosets with a
representative in `M₀` are the cosets that belong to `M₀^eq`. -/
def QuotientFsg : Prop :=
  ∃ p : GlobalCompleteType L U n, p.Contains X ∧
    ∃ M₀ : L.ElementarySubstructure U, #M₀ < κ ∧
      ∀ (g : X) (S : Set (X ⧸ H)), IsDefinableSubset L (QuotientGroup.mk ⁻¹' S : Set X) →
        p.Contains (Subtype.val '' {x : X | ((g * x : X) : X ⧸ H) ∈ S}) →
          ∃ a : X, (∀ i, (a : Fin n → U) i ∈ M₀) ∧ (a : X ⧸ H) ∈ S

end Definitions

/-- **The conjecture in the terms of its source.** Let `T` be a complete NIP theory in a language
with fewer than `κ` symbols, let `U` be a monster model of `T`, that is, a model that is
`κ`-saturated and strongly `κ`-homogeneous, and let `X ⊆ Uⁿ` be a definable group. If `X` is
definably amenable, then `X` has a definable normal subgroup `H` such that `H` is a dfg group and
the quotient `X/H` is an fsg group. The small submodels are those with fewer than `κ` elements. -/
def SourceConjecture (κ : Cardinal.{0}) : Prop :=
  ∀ (L : Language.{0, 0}) (T : L.Theory), L.card < κ → T.IsComplete → T.IsNIP →
    ∀ (U : Type) [L.Structure U] [Nonempty U] [U ⊨ T], L.IsMonster κ U →
      ∀ (n : ℕ) (X : Set (Fin n → U)) [Group X], IsDefinableGroup L X → IsDefinablyAmenable L X →
        ∃ H : Subgroup X, H.Normal ∧ IsDefinableSubset L (H : Set X) ∧
          SubgroupDfg L H κ ∧ QuotientFsg L H κ

section Transfer

/-! ### The equivalence of the two statements

Let `f` be an isomorphism from a group `X ⊆ Uⁿ` onto a group `Γ` that is given by the set `X`, such
that every tuple in `X` represents its image. First it is shown that the notions for `X` that are
defined in this file correspond to the notions for `Γ` in `Formalized.Common.DefinableGroup`. -/

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {κ : Cardinal.{w}} {Γ : Type w'}
  [Group Γ] {D : L.InterpGroup U Γ} {X : Set (Fin D.n → U)} [Group X] (hX : D.carrier = X)
  (f : X ≃* Γ) (hf : ∀ x : X, D.proj x = f x)
include hX hf

/-- The preimage of `S` under `f` consists of the tuples that represent the elements of `S`. -/
theorem image_val_preimage (S : Set Γ) :
    Subtype.val '' (f ⁻¹' S) = {x | x ∈ D.carrier ∧ D.proj x ∈ S} := by
  subst hX
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, (hf x).symm ▸ hx⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, (hf ⟨x, hx⟩ ▸ h : f ⟨x, hx⟩ ∈ S), rfl⟩

/-- The definable subsets of `X` are the preimages of the definable subsets of `Γ`. -/
theorem isDefinableSubset_preimage_iff {S : Set Γ} :
    IsDefinableSubset L (f ⁻¹' S) ↔ D.IsDefinable S :=
  iff_of_eq (congrArg _ (image_val_preimage hX f hf S))

/-- The group `X` is definably amenable if and only if `Γ` is. -/
theorem isDefinablyAmenable_iff : IsDefinablyAmenable L X ↔ D.DefinablyAmenable := by
  constructor
  · rintro ⟨μ, h₁, h₂, h₃, h₄⟩
    refine ⟨fun S => μ (f ⁻¹' S), h₁, fun S hS => h₂ _ ?_, fun S S' hS hS' h => ?_,
      fun g S hS => ?_⟩
    · exact (isDefinableSubset_preimage_iff hX f hf).2 hS
    · exact h₃ _ _ ((isDefinableSubset_preimage_iff hX f hf).2 hS)
        ((isDefinableSubset_preimage_iff hX f hf).2 hS') (h.preimage f)
    · beta_reduce
      rw [← h₄ (f.symm g)⁻¹ _ ((isDefinableSubset_preimage_iff hX f hf).2 hS), image_mul_left]
      congr 1
      ext x
      simp
  · rintro ⟨m, h₁, h₂, h₃, h₄⟩
    have hd {S : Set X} (hS : IsDefinableSubset L S) : D.IsDefinable (f '' S) :=
      (isDefinableSubset_preimage_iff hX f hf).1 (by rwa [preimage_image_eq _ f.injective])
    refine ⟨fun S => m (f '' S), ?_, fun S hS => h₂ _ (hd hS), fun S S' hS hS' h => ?_,
      fun g S hS => ?_⟩
    · beta_reduce
      rwa [image_univ_of_surjective f.surjective]
    · beta_reduce
      rw [image_union]
      exact h₃ _ _ (hd hS) (hd hS') ((disjoint_image_iff f.injective).2 h)
    · beta_reduce
      rw [← h₄ (f g)⁻¹ _ (hd hS), ← image_mul_left, image_image, image_image]
      simp

/-- A definable subgroup of `X` is a dfg group if and only if its image in `Γ` is. -/
theorem subgroupDfg_iff [Nonempty U] {H : Subgroup X} {H' : Subgroup Γ}
    (hH' : D.IsDefinable (H' : Set Γ)) (hH : ∀ x, x ∈ H ↔ f x ∈ H') :
    SubgroupDfg L H κ ↔ (D.subgroup H' hH').IsDfg κ := by
  subst hX
  have hc : (D.subgroup H' hH').carrier = Subtype.val '' (H : Set D.carrier) := by
    rw [show (H : Set D.carrier) = f ⁻¹' H' from Set.ext hH]
    exact (image_val_preimage rfl f hf H').symm
  have key (g : D.carrier) (hg : g ∈ H) (S : Set (Fin D.n → U)) :
      Subtype.val '' {x : D.carrier | x ∈ H ∧ ((g * x : D.carrier) : Fin D.n → U) ∈ S} =
        {x | x ∈ (D.subgroup H' hH').carrier ∧ ∃ y, (y ∈ (D.subgroup H' hH').carrier ∧ y ∈ S) ∧
          (D.subgroup H' hH').proj y = ⟨f g, (hH g).1 hg⟩ * (D.subgroup H' hH').proj x} := by
    have hmul (x y : D.carrier) (hx : x ∈ H) (hy : y ∈ H) :
        (D.subgroup H' hH').proj (y : Fin D.n → U) =
          ⟨f g, (hH g).1 hg⟩ * (D.subgroup H' hH').proj (x : Fin D.n → U) ↔ y = g * x := by
      rw [← Subtype.val_inj, Subgroup.coe_mul,
        InterpGroup.coe_proj_subgroup hH' ((hf y).symm ▸ (hH y).1 hy),
        InterpGroup.coe_proj_subgroup hH' ((hf x).symm ▸ (hH x).1 hx), hf, hf, ← map_mul,
        f.injective.eq_iff]
    rw [hc]
    ext x
    constructor
    · rintro ⟨x, ⟨hx, hS⟩, rfl⟩
      have hgx := H.mul_mem hg hx
      exact ⟨⟨x, hx, rfl⟩, _, ⟨⟨_, hgx, rfl⟩, hS⟩, (hmul x _ hx hgx).2 rfl⟩
    · rintro ⟨⟨x, hx, rfl⟩, _, ⟨⟨y, hy, rfl⟩, hS⟩, h⟩
      exact ⟨x, ⟨hx, (hmul x y hx hy).1 h ▸ hS⟩, rfl⟩
  rw [← typeDfg_iff]
  refine exists_congr fun p => and_congr (iff_of_eq (congrArg p.Contains hc.symm)) <|
    exists_congr fun M₀ => and_congr_right fun _ => ⟨?_, fun h g hg m φ => ?_⟩
  · rintro h ⟨g, hg⟩ m φ
    obtain ⟨g, rfl⟩ := f.surjective g
    refine (congrArg _ (Set.ext fun b => ?_)).mp (h g ((hH g).2 hg) m φ)
    exact iff_of_eq (congrArg p.Contains (key g ((hH g).2 hg) {y | φ.Realize (Sum.elim y b)}))
  · refine (congrArg _ (Set.ext fun b => ?_)).mpr (h ⟨f g, (hH g).1 hg⟩ m φ)
    exact iff_of_eq (congrArg p.Contains (key g hg {y | φ.Realize (Sum.elim y b)}))

/-- The quotient of `X` by a normal subgroup is an fsg group if and only if the quotient of `Γ` by
the image of this subgroup is. -/
theorem quotientFsg_iff [Nonempty U] {H : Subgroup X} {H' : Subgroup Γ} [H'.Normal]
    (hH' : D.IsDefinable (H' : Set Γ)) (hH : ∀ x, x ∈ H ↔ f x ∈ H') :
    QuotientFsg L H κ ↔ (D.quotient H' hH').IsFsg κ := by
  subst hX
  -- The bijection between the sets of cosets that is given by `f`.
  let e : D.carrier ⧸ H ≃ Γ ⧸ H' := Quotient.congr f.toEquiv fun x y => by
    refine QuotientGroup.leftRel_apply.trans
      (((hH _).trans ?_).trans QuotientGroup.leftRel_apply.symm)
    rw [map_mul, map_inv]
    rfl
  have he (x : D.carrier) (S : Set (D.carrier ⧸ H)) :
      (f x : Γ ⧸ H') ∈ e.symm ⁻¹' S ↔ (x : D.carrier ⧸ H) ∈ S := by
    rw [mem_preimage, show (f x : Γ ⧸ H') = e x from rfl, e.symm_apply_apply]
  rw [← typeFsg_iff]
  refine exists_congr fun p => and_congr Iff.rfl <|
    exists_congr fun M₀ => and_congr_right fun _ => ?_
  rw [(QuotientGroup.mk_surjective.comp f.surjective).forall]
  refine forall_congr' fun g => ?_
  rw [e.symm.injective.preimage_surjective.forall]
  refine forall_congr' fun S => imp_congr ?_ (imp_congr ?_ ⟨?_, ?_⟩)
  · rw [InterpGroup.isDefinable_quotient_iff, ← isDefinableSubset_preimage_iff rfl f hf]
    exact iff_of_eq (congrArg _ (Set.ext fun x => (he x S).symm))
  · refine iff_of_eq (congrArg p.Contains (Eq.trans (congrArg _ ?_)
      (image_val_preimage rfl f hf {γ | ((f g * γ : Γ) : Γ ⧸ H') ∈ e.symm ⁻¹' S})))
    ext x
    rw [mem_ofPred_eq, ← he, map_mul]
    rfl
  · rintro ⟨a, ha, haS⟩
    refine ⟨(a : Fin D.n → U), a.2, ha, ?_⟩
    change (D.proj a : Γ ⧸ H') ∈ _
    rw [hf]
    exact (he a S).2 haS
  · rintro ⟨a, haX, ha, haS⟩
    exact ⟨⟨a, haX⟩, ha, (he ⟨a, haX⟩ S).1 ((hf ⟨a, haX⟩) ▸ haS)⟩

end Transfer

/-- The graph of the multiplication of `X`, if every tuple represents its image under `f`. -/
theorem graph_eq {U : Type w} {n : ℕ} {X : Set (Fin n → U)} [Group X] {Γ : Type w'} [Group Γ]
    (f : X ≃* Γ) {π : (Fin n → U) → Γ} (hπ : ∀ x : X, π x = f x) :
    {z : (Fin n ⊕ Fin n) ⊕ Fin n → U | ∃ a b : X,
      z ∘ Sum.inl ∘ Sum.inl = a ∧ z ∘ Sum.inl ∘ Sum.inr = b ∧ z ∘ Sum.inr = (a * b : X)} =
    {z | (z ∘ Sum.inl ∘ Sum.inl ∈ X ∧ z ∘ Sum.inl ∘ Sum.inr ∈ X ∧ z ∘ Sum.inr ∈ X) ∧
      π (z ∘ Sum.inl ∘ Sum.inl) * π (z ∘ Sum.inl ∘ Sum.inr) = π (z ∘ Sum.inr)} := by
  ext z
  constructor
  · rintro ⟨a, b, ha, hb, hc⟩
    refine ⟨⟨ha ▸ a.2, hb ▸ b.2, hc ▸ (a * b).2⟩, ?_⟩
    rw [ha, hb, hc, hπ, hπ, hπ, map_mul]
  · rintro ⟨⟨ha, hb, hc⟩, h⟩
    refine ⟨⟨_, ha⟩, ⟨_, hb⟩, rfl, rfl, congrArg Subtype.val (f.injective ?_ : ⟨_, hc⟩ = _)⟩
    rw [map_mul, ← hπ, ← hπ, ← hπ]
    exact h.symm

/-- A definable group `X ⊆ Uⁿ` as an `InterpGroup`: every tuple represents itself. -/
noncomputable abbrev toInterpGroup {L : Language.{u, v}} {U : Type w} [L.Structure U] {n : ℕ}
    {X : Set (Fin n → U)} [Group X] (hX : IsDefinableGroup L X) : L.InterpGroup U X where
  n := n
  carrier := X
  proj := Function.invFun Subtype.val
  surjOn x _ := ⟨x, x.2, Function.leftInverse_invFun Subtype.val_injective x⟩
  definable_carrier := hX.1
  definable_eq := by
    have h (i : Fin n) :
        (univ : Set U).Definable L {z : Fin n ⊕ Fin n → U | z (.inl i) = z (.inr i)} :=
      (empty_definable_iff.2
        ⟨(Term.var (Sum.inl i)).equal (Term.var (Sum.inr i)), by ext; simp⟩).mono (empty_subset _)
    have hπ (x : Fin n → U) (hx : x ∈ X) :
        Function.invFun (Subtype.val : X → Fin n → U) x = ⟨x, hx⟩ :=
      Function.leftInverse_invFun Subtype.val_injective (⟨x, hx⟩ : X)
    refine (congrArg _ (Set.ext fun z => and_congr_right fun ⟨hx, hy⟩ => ?_)).mp
      (((hX.1.preimage_comp Sum.inl).inter (hX.1.preimage_comp Sum.inr)).inter
        (definable_iInter_of_finite h))
    rw [hπ _ hx, hπ _ hy, Subtype.mk.injEq, funext_iff, mem_iInter]
    rfl
  definable_mul := graph_eq (.refl X) (Function.leftInverse_invFun Subtype.val_injective) ▸ hX.2

/-- **The two statements of the conjecture are equivalent.** -/
theorem sourceConjecture_iff {κ : Cardinal.{0}} : SourceConjecture κ ↔ Conjecture κ := by
  constructor
  · intro h L T hL hT hNIP U _ _ _ hU Γ _ D hD hm
    -- The group structure on the set of tuples.
    let e : D.carrier ≃ Γ := Equiv.ofBijective (fun x => D.proj x)
      ⟨fun x y hxy => Subtype.ext (hD x.2 y.2 hxy), fun g =>
        let ⟨x, hx, h⟩ := D.surjOn (mem_univ g)
        ⟨⟨x, hx⟩, h⟩⟩
    let : Group D.carrier := e.group
    let f : D.carrier ≃* Γ := e.mulEquiv
    have hf (x : D.carrier) : D.proj x = f x := rfl
    obtain ⟨H, hH, hHd, hdfg, hfsg⟩ := h L T hL hT hNIP U hU D.n D.carrier
      ⟨D.definable_carrier, (graph_eq f hf).symm ▸ D.definable_mul⟩
      ((isDefinablyAmenable_iff rfl f hf).2 hm)
    have hH' (x : D.carrier) : x ∈ H ↔ f x ∈ H.map f.toMonoidHom := by simp
    have hHd' : D.IsDefinable (H.map f.toMonoidHom : Set Γ) := by
      rw [← isDefinableSubset_preimage_iff rfl f hf]
      exact (congrArg _ (Set.ext hH')).mp hHd
    have := hH.map f.toMonoidHom f.surjective
    exact ⟨H.map f.toMonoidHom, this, hHd', (subgroupDfg_iff rfl f hf hHd' hH').1 hdfg,
      (quotientFsg_iff rfl f hf hHd' hH').1 hfsg⟩
  · intro h L T hL hT hNIP U _ _ _ hU n X _ hX hm
    have hc : (toInterpGroup hX).carrier = X := rfl
    have hf (x : X) : (toInterpGroup hX).proj (x : Fin n → U) = MulEquiv.refl X x :=
      Function.leftInverse_invFun Subtype.val_injective x
    have hD : (toInterpGroup hX).IsDefinableGroup := fun x hx y hy hxy =>
      congrArg Subtype.val (((hf ⟨x, hx⟩).symm.trans hxy).trans (hf ⟨y, hy⟩))
    obtain ⟨H, hH, hHd, hdfg, hfsg⟩ := h L T hL hT hNIP U hU X _ hD
      ((isDefinablyAmenable_iff hc (.refl X) hf).1 hm)
    exact ⟨H, hH, (isDefinableSubset_preimage_iff hc (.refl X) hf).2 hHd,
      (subgroupDfg_iff hc (.refl X) hf hHd fun _ => Iff.rfl).2 hdfg,
      (quotientFsg_iff hc (.refl X) hf hHd fun _ => Iff.rfl).2 hfsg⟩

/-- **The conjecture in the terms of its source is false** for every uncountable cardinal `κ`. -/
theorem not_sourceConjecture {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) : ¬ SourceConjecture κ :=
  fun h => not_conjecture hκ (sourceConjecture_iff.1 h)

/-! ### An infinite group for which the conclusion is true -/

attribute [local instance] TauCeti.Group.structureOfGroup in
/-- Let `Γ` be an infinite abelian group such that `x ^ p = 1` for all `x`, where `p` is a prime
number. The group `Γ` is a structure in the language of groups and a definable group in this
structure. The conclusion of `P0055.Conjecture` is true for it, with the trivial subgroup as `H`. -/
theorem conclusion_holds {Γ : Type} [CommGroup Γ] [Infinite Γ] {p : ℕ} [Fact p.Prime]
    (h : ∀ x : Γ, x ^ p = 1) {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) :
    (InterpGroup.ofGroup Γ).IsDefinableGroup ∧ (InterpGroup.ofGroup Γ).DefinablyAmenable ∧
      ∃ (H : Subgroup Γ) (_ : H.Normal) (hH : (InterpGroup.ofGroup Γ).IsDefinable (H : Set Γ)),
        ((InterpGroup.ofGroup Γ).subgroup H hH).IsDfg κ ∧
          ((InterpGroup.ofGroup Γ).quotient H hH).IsFsg κ := by
  have hH : (InterpGroup.ofGroup Γ).IsDefinable ((⊥ : Subgroup Γ) : Set Γ) :=
    InterpGroup.isDefinable_singleton _ 1
  have : Infinite (Γ ⧸ (⊥ : Subgroup Γ)) :=
    (QuotientGroup.quotientBot (G := Γ)).toEquiv.infinite_iff.2 inferInstance
  refine ⟨InterpGroup.isDefinableGroup_ofGroup Γ, InterpGroup.definablyAmenable _, ⊥, inferInstance,
    hH, InterpGroup.isDfg_of_finite _ hκ (InterpGroup.card_group_lt hκ),
    InterpGroup.isFsg_of_minimal _ (fun S hS => ?_) hκ (InterpGroup.card_group_lt hκ)⟩
  exact (InterpGroup.finite_or_finite_compl_of_isDefinable_ofGroup h
    ((InterpGroup.isDefinable_quotient_iff hH).1 hS)).imp
      (Set.Finite.of_preimage · QuotientGroup.mk_surjective)
      (Set.Finite.of_preimage · QuotientGroup.mk_surjective)

end P0055
