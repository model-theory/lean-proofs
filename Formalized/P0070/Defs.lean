module

public import Formalized.Common.CMinimal
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Definability
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# C-minimal fields and the exchange property

A *C-minimal field* is a field `K` with a nontrivial valuation and possibly with more structure,
`(K, V, +, ·, …)`, such that in every elementarily equivalent structure each definable set in one
variable, with parameters, is a Boolean combination of balls and points.

* `P0070.IsCMinimalField`: the definition. The valuation is given by its valuation ring `V`. The
  C-relation of the valuation is `v (y - z) < v (x - y)`. The instances of this relation in one
  variable are open balls and the complements of closed balls. So the general notion of a C-minimal
  structure from `Formalized.Common.CMinimal` can be used.
* `P0070.acl`, `P0070.HasExchange`: the algebraic closure, and its exchange property.
* `P0070.IsGeometric`: geometric structures.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w

namespace P0070

/-- **C-minimal fields.** Let `K` be a field with a valuation ring `V` and with the structure of a
language `L`. This definition says that `V ≠ K`, that the addition, the multiplication and the
valuation of `K` are definable without parameters in the `L`-structure, and that the `L`-structure
is C-minimal with respect to the C-relation `v (y - z) < v (x - y)`, where `v` is the valuation that
belongs to `V`. The valuation is written multiplicatively: `v x` is small if `x` is close to `0`. -/
structure IsCMinimalField (L : Language.{u, v}) {K : Type w} [Field K] [L.Structure K]
    (V : ValuationSubring K) : Prop where
  /-- The valuation is not trivial. -/
  ne_top : V ≠ ⊤
  /-- The addition is definable without parameters. -/
  definable_add : (∅ : Set K).Definable L {z : Fin 3 → K | z 0 + z 1 = z 2}
  /-- The multiplication is definable without parameters. -/
  definable_mul : (∅ : Set K).Definable L {z : Fin 3 → K | z 0 * z 1 = z 2}
  /-- The C-relation of the valuation is defined by a formula without parameters, and the structure
  is C-minimal with respect to this C-relation. -/
  isCMinimal : ∃ c : L.Formula (Fin 3),
    (∀ x y z : K, c.rel₃ K x y z ↔ V.valuation (y - z) < V.valuation (x - y)) ∧
      IsCMinimal.{u, v, w, w} c K

/-- The **algebraic closure** of a set `A` in the structure `M`: the union of all finite sets that
are definable with parameters from `A`. -/
def acl (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M) : Set M :=
  {x | ∃ D : Set M, A.Definable₁ L D ∧ D.Finite ∧ x ∈ D}

/-- The algebraic closure in the structure `M` has the **exchange property**: if `c` is algebraic
over `A ∪ {b}` but not over `A`, then `b` is algebraic over `A ∪ {c}`. -/
def HasExchange (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (A : Set M) (b c : M), c ∈ acl L (insert b A) → c ∉ acl L A → b ∈ acl L (insert c A)

/-- **Geometric structures.** In every structure that is elementarily equivalent to `M` the
algebraic closure has the exchange property, and for every formula `φ(x, y)` in one variable `x`
there is a number `k` such that each of the sets `φ(M, b)` is infinite or has at most `k`
elements. -/
structure IsGeometric (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop where
  /-- The exchange property. -/
  hasExchange : ∀ (N : Type w) [L.Structure N], M ≅[L] N → HasExchange L N
  /-- There are no arbitrarily large finite sets in a definable family. -/
  exists_encard_le : ∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)), ∃ k : ℕ, ∀ b : Fin n → M,
    {x | φ.Realize (Sum.elim b fun _ => x)}.Infinite ∨
      {x | φ.Realize (Sum.elim b fun _ => x)}.encard ≤ k

end P0070
