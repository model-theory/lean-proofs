module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Order
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Order.Basic

/-!
# d-minimal structures and dimension functions: definitions

*Definable* means definable with parameters. The structures in this file have a linear order that is
part of the structure (`FirstOrder.Language.IsOrdered`, `FirstOrder.Language.OrderedStructure`), and
they carry the order topology. Powers `Fin n → M` carry the product topology.

* `P0080.DefinablyComplete`: every definable subset of `M` has a supremum and an infimum in
  `M ∪ {±∞}`.
* `P0080.IsDMinimal`: `M` is definably complete, and in every structure elementarily equivalent to
  `M`, every definable set in one variable is the union of an open set and finitely many discrete
  sets.
* `P0080.dimTop`: the topological dimension of a set `X` of `n`-tuples. This is the largest `d` such
  that the projection of `X` to some `d` coordinates has nonempty interior. The dimension of the
  empty set is `-∞`, which is the element `⊥` of `WithBot ℕ`.
* `P0080.IsDimensionFunction`: the axioms of van den Dries for a dimension function on the definable
  sets.
-/

@[expose] public section

open Set

namespace P0080

open FirstOrder FirstOrder.Language

universe u v w

/-- A structure `M` with a linear order is **definably complete** if every definable subset of `M`
has a supremum and an infimum in `M ∪ {±∞}`. In other words, a nonempty definable set with an upper
bound has a least upper bound, and a nonempty definable set with a lower bound has a greatest lower
bound. -/
def DefinablyComplete (L : Language) (M : Type*) [LinearOrder M] [L.Structure M] : Prop :=
  ∀ S : Set M, (univ : Set M).Definable₁ L S → S.Nonempty →
    (BddAbove S → ∃ c, IsLUB S c) ∧ (BddBelow S → ∃ c, IsGLB S c)

/-- A structure `M` with a linear order is **d-minimal** if it is definably complete and, in every
structure `N` that is elementarily equivalent to `M`, every definable subset of `N` is the union of
an open set and finitely many discrete sets.

Here `N` ranges over the structures in one universe that contains `M` and the language. By the
Löwenheim–Skolem theorem, this is no restriction. -/
structure IsDMinimal (L : Language.{u, v}) [L.IsOrdered] (M : Type w) [LinearOrder M]
    [L.Structure M] : Prop where
  definablyComplete : DefinablyComplete L M
  exists_eq_union (N : Type (max u v w)) [LinearOrder N] [TopologicalSpace N] [OrderTopology N]
    [L.Structure N] [L.OrderedStructure N] (h : M ≅[L] N) (S : Set N)
    (hS : (univ : Set N).Definable₁ L S) :
    ∃ (U : Set N) (k : ℕ) (D : Fin k → Set N),
      IsOpen U ∧ (∀ i, IsDiscrete (D i)) ∧ S = U ∪ ⋃ i, D i

open Classical in
/-- The **topological dimension** of a set `X` of `n`-tuples: the largest number of elements of a
set `I` of coordinates such that the projection of `X` to the coordinates in `I` has nonempty
interior. The set `I` may be empty, and then the projection is a map to a space with one point. So
the dimension of a nonempty set is a natural number, and the dimension of the empty set is `⊥`,
which stands for `-∞`. -/
noncomputable def dimTop {M : Type*} [TopologicalSpace M] {n : ℕ} (X : Set (Fin n → M)) :
    WithBot ℕ :=
  (Finset.univ.filter fun I : Finset (Fin n) => (interior (I.restrict '' X)).Nonempty).sup
    fun I => (I.card : WithBot ℕ)

/-- The fibre of a set `X ⊆ M ^ (n + 1)` over a point `a ∈ M ^ n`. It is a subset of `M`, which
we regard as `M ^ 1`. -/
def fiber {M : Type*} {n : ℕ} (X : Set (Fin (n + 1) → M)) (a : Fin n → M) :
    Set (Fin 1 → M) :=
  {y | (Fin.snoc a (y 0) : Fin (n + 1) → M) ∈ X}

/-- The set of all points in the projection of `X ⊆ M ^ (n + 1)` to `M ^ n` over which the fibre of
`X` has dimension `i`. -/
def fiberDimEq {M : Type*} (dim : ∀ {n : ℕ}, Set (Fin n → M) → WithBot ℕ) {n : ℕ}
    (X : Set (Fin (n + 1) → M)) (i : ℕ) : Set (Fin n → M) :=
  {a ∈ (Fin.init : (Fin (n + 1) → M) → Fin n → M) '' X | dim (fiber X a) = i}

/-- The axioms of van den Dries for a **dimension function** on the definable sets of a structure
`M`. Such a function assigns a natural number or `-∞` to every definable subset of every power of
`M`. It does not matter what values the function has on sets that are not definable. -/
structure IsDimensionFunction (L : Language) (M : Type*) [L.Structure M]
    (dim : ∀ {n : ℕ}, Set (Fin n → M) → WithBot ℕ) : Prop where
  /-- The empty set has dimension `-∞`. -/
  empty (n : ℕ) : dim (∅ : Set (Fin n → M)) = ⊥
  /-- The universe has dimension `1`. -/
  univ : dim (univ : Set (Fin 1 → M)) = 1
  /-- Points have dimension `0`. -/
  singleton (a : Fin 1 → M) : dim {a} = 0
  /-- The dimension of a union is the maximum of the dimensions. -/
  union {n : ℕ} {X Y : Set (Fin n → M)} (hX : (Set.univ : Set M).Definable L X)
    (hY : (Set.univ : Set M).Definable L Y) : dim (X ∪ Y) = max (dim X) (dim Y)
  /-- The dimension does not change under permutations of the coordinates. -/
  perm {n : ℕ} {X : Set (Fin n → M)} (hX : (Set.univ : Set M).Definable L X)
    (σ : Equiv.Perm (Fin n)) : dim ((fun x => x ∘ σ) '' X) = dim X
  /-- For `i ∈ {0, 1}`, the points over which the fibre of `X` has dimension `i` form a definable
  set. -/
  definable_fiberDimEq {n : ℕ} {X : Set (Fin (n + 1) → M)}
    (hX : (Set.univ : Set M).Definable L X) {i : ℕ} (hi : i ≤ 1) :
    (Set.univ : Set M).Definable L (fiberDimEq dim X i)
  /-- For `i ∈ {0, 1}`, the part of `X` that lies over these points has the expected dimension. -/
  fiber {n : ℕ} {X : Set (Fin (n + 1) → M)} (hX : (Set.univ : Set M).Definable L X)
    {i : ℕ} (hi : i ≤ 1) :
    dim (X ∩ (Fin.init : (Fin (n + 1) → M) → Fin n → M) ⁻¹' fiberDimEq dim X i) =
      dim (fiberDimEq dim X i) + i

end P0080
