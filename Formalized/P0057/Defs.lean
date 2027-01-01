module

public import Formalized.Common.IndependenceProperty
public import Formalized.Common.Monster
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Order.Minimal
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Topology.Order

/-!
# P0057: the definitions

Let `U` be a monster model of an NIP theory, let `X ⊆ Uⁿ` be a definable group, and let `M` be a
small elementary substructure of `U` over which `X` is defined. This file contains the definitions
that are needed to state the Ellis group conjecture for `X` and `M`. They follow A. Chernikov,
A. Pillay and P. Simon, *External definability and groups in NIP theories*, arXiv:1307.4794,
Sections 1 and 5.

* `P0057.IsDefinableGroup`, `P0057.IsDefinablyAmenable`: definable groups, and the existence of an
  invariant Keisler measure.
* `P0057.connectedComponent`: the group `X⁰⁰`, the intersection of all type-definable subgroups of
  bounded index.
* `P0057.ExternalType`: the complete externally definable types on `X` over `M`. They are the
  ultrafilters on the Boolean algebra of the externally definable subsets of `X(M)`.
* `P0057.IsProduct`: the semigroup operation on the space of these types.
* `P0057.IsMinimalFlow`: the minimal flows of `X(M)` in this space.
* `P0057.ellisGroup`: the Ellis group `u𝓜` of a minimal flow `𝓜` and an idempotent `u` in it.
* `P0057.Realizes`: an element of `X` realizes the restriction of an external type to `M`. This
  gives the natural map from the external types to `X/X⁰⁰`.
-/

@[expose] public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language Set

namespace P0057

/-! ### Definable groups -/

section Group

variable (L : Language.{u, v}) {U : Type w} [L.Structure U] {n : ℕ}

/-- The subset `S` of `X ⊆ Uⁿ` is definable with parameters from `A`. -/
def IsDefinableSubset {X : Set (Fin n → U)} (A : Set U) (S : Set X) : Prop :=
  A.Definable L (Subtype.val '' S)

variable (X : Set (Fin n → U)) [Group X]

/-- The set `X ⊆ Uⁿ` with the given multiplication is a **definable group** over `A`: the set `X`
and the graph of the multiplication, which is the set of all triples `(a, b, ab)`, are definable
with parameters from `A`. In Lean such a triple of `n`-tuples is one tuple `z` with the index set
`(Fin n ⊕ Fin n) ⊕ Fin n`, and its three parts are `z ∘ Sum.inl ∘ Sum.inl`, `z ∘ Sum.inl ∘ Sum.inr`
and `z ∘ Sum.inr`. -/
def IsDefinableGroup (A : Set U) : Prop :=
  A.Definable L X ∧
    A.Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → U | ∃ a b : X,
      z ∘ Sum.inl ∘ Sum.inl = a ∧ z ∘ Sum.inl ∘ Sum.inr = b ∧ z ∘ Sum.inr = (a * b : X)}

/-- The definable group `X` is **definably amenable**: there is a finitely additive probability
measure `μ` on the definable subsets of `X`, a *Keisler measure*, that is invariant under left
translation. In Lean `μ` also has values for the other subsets, but nothing is said about them. -/
def IsDefinablyAmenable : Prop :=
  ∃ μ : Set X → ℝ, μ univ = 1 ∧ (∀ S, IsDefinableSubset L univ S → 0 ≤ μ S) ∧
    (∀ S S', IsDefinableSubset L univ S → IsDefinableSubset L univ S' → Disjoint S S' →
      μ (S ∪ S') = μ S + μ S') ∧
    ∀ (g : X) (S : Set X), IsDefinableSubset L univ S → μ ((g * ·) '' S) = μ S

/-- The subset `S` of `X` is **type-definable**: it is the intersection of a small family of
definable sets. *Small* means: with fewer than `κ` members. -/
def IsTypeDefinable (κ : Cardinal.{w}) (S : Set X) : Prop :=
  ∃ 𝓕 : Set (Set X), #𝓕 < κ ∧ (∀ S' ∈ 𝓕, IsDefinableSubset L univ S') ∧ ⋂₀ 𝓕 = S

/-- The group **`X⁰⁰`**: the intersection of all type-definable subgroups of bounded index. The
index is *bounded* if it is smaller than `κ`. -/
def connectedComponent (κ : Cardinal.{w}) : Subgroup X :=
  sInf {H | IsTypeDefinable L X κ (H : Set X) ∧ #(X ⧸ H) < κ}

end Group

/-! ### External types -/

section ExternalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {n : ℕ} (X : Set (Fin n → U))
  (M : L.ElementarySubstructure U)

/-- The set `X(M)` of the elements of `X` all of whose coordinates are in `M`. -/
def points : Set X := {g | ∀ i, (g : Fin n → U) i ∈ M}

/-- The subset `A` of `X(M)` is **externally definable**: it is the intersection of `X(M)` with a
subset of `X` that is definable with parameters from the monster model `U`. -/
def IsExternallyDefinable (A : Set X) : Prop :=
  ∃ S : Set X, IsDefinableSubset L univ S ∧ S ∩ points X M = A

/-- The **external types** on `X` over `M`, that is, the complete types over the structure `M` in
which all externally definable sets are added: the ultrafilters on the Boolean algebra of the
externally definable subsets of `X(M)`. -/
structure ExternalType where
  /-- The externally definable sets that belong to the type. -/
  sets : Set (Set X)
  isExternallyDefinable : ∀ {A}, A ∈ sets → IsExternallyDefinable X M A
  empty_notMem : ∅ ∉ sets
  inter_mem : ∀ {A B}, A ∈ sets → B ∈ sets → A ∩ B ∈ sets
  mem_of_superset : ∀ {A B}, A ∈ sets → A ⊆ B → IsExternallyDefinable X M B → B ∈ sets
  mem_or_diff_mem : ∀ {A}, IsExternallyDefinable X M A → A ∈ sets ∨ points X M \ A ∈ sets

/-- The topology on the space of the external types. The sets `{p | A ∈ p}` are a basis of it. -/
instance : TopologicalSpace (ExternalType X M) :=
  TopologicalSpace.generateFrom (range fun A : Set X => {p | A ∈ p.sets})

variable {X M}

/-- The element `g` of `X` **realizes the restriction of `p` to `M`**: for every subset `S` of `X`
that is definable with parameters from `M`, the element `g` belongs to `S` if and only if `S ∩ X(M)`
belongs to `p`. -/
def Realizes (g : X) (p : ExternalType X M) : Prop :=
  ∀ S : Set X, IsDefinableSubset L (M : Set U) S → (g ∈ S ↔ S ∩ points X M ∈ p.sets)

variable [Group X]

/-- The external type `q` is the left translate `gp` of the external type `p`: a set `A` belongs to
`q` if and only if `g⁻¹A = {h | gh ∈ A}` belongs to `p`. -/
def IsTranslate (g : X) (p q : ExternalType X M) : Prop :=
  ∀ A, IsExternallyDefinable X M A → (A ∈ q.sets ↔ {h | h ∈ points X M ∧ g * h ∈ A} ∈ p.sets)

/-- The external type `r` is the **product** `p * q`: a set `A` belongs to `r` if and only if the
set of all `g ∈ X(M)` such that `g⁻¹A = {h | gh ∈ A}` belongs to `q` is a member of `p`. This is the
operation that extends the multiplication of `X(M)` and is continuous in the first variable. -/
def IsProduct (p q r : ExternalType X M) : Prop :=
  ∀ A, IsExternallyDefinable X M A →
    (A ∈ r.sets ↔ {g | g ∈ points X M ∧ {h | h ∈ points X M ∧ g * h ∈ A} ∈ q.sets} ∈ p.sets)

/-- A **subflow** of the space of external types: a nonempty closed set `F` that is invariant under
the left translations by the elements of `X(M)`. -/
def IsSubflow (F : Set (ExternalType X M)) : Prop :=
  F.Nonempty ∧ IsClosed F ∧ ∀ g ∈ points X M, ∀ p ∈ F, ∀ q, IsTranslate g p q → q ∈ F

/-- A **minimal flow**: a subflow that does not contain a smaller one. -/
def IsMinimalFlow (F : Set (ExternalType X M)) : Prop := Minimal IsSubflow F

/-- The **Ellis group** `uF` of a minimal flow `F` and an idempotent `u` of `F`: the set of all
products `u * q` with `q ∈ F`. -/
def ellisGroup (F : Set (ExternalType X M)) (u : ExternalType X M) : Set (ExternalType X M) :=
  {p | ∃ q ∈ F, IsProduct u q p}

end ExternalType

end P0057
