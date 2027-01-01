module

public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# C-minimal fields have the exchange property

A *C-minimal field* is a field with a nontrivial valuation, possibly with more structure, such that
each definable set in one variable, with parameters, is a Boolean combination of balls and points.
This has to hold in all elementarily equivalent structures, too. C-minimality is an analogue of
o-minimality. In an o-minimal structure the algebraic closure has the exchange property: if `c` is
algebraic over `A ∪ {b}` but not over `A`, then `b` is algebraic over `A ∪ {c}`. D. Haskell and
D. Macpherson, *Cell decompositions of C-minimal structures*, Ann. Pure Appl. Logic 66 (1994),
113–162, Problem 6.4, asked:

*Does the algebraic closure have the exchange property in every C-minimal field?*

**The answer is yes.** This is a theorem of W. Johnson, *C-minimal fields have the exchange
property*, arXiv:2403.17478v2, Theorem 6.4.

* `P0070.exchange_property`: the answer to the question.
* `P0070.geometric`: every C-minimal field is a geometric structure (Corollary 6.6 in the paper).
* `P0070.valued_field`: every algebraically closed field with a nontrivial valuation is a C-minimal
  field. This is a theorem of D. Macpherson and C. Steinhorn. So the definition of C-minimal fields
  below is satisfied by the main example.

Haskell and Macpherson proved that every C-minimal field is algebraically closed (Theorem C of their
paper). So it does not matter whether this is a part of the definition of C-minimal fields. Here it
is not.

## Conventions

* From Mathlib: a `Language` is a set of function symbols and relation symbols. An instance of
  `L.Structure M` is a structure for the language `L` with the set `M` of elements.
  `L.Formula (Fin 3)` is the set of the first-order formulas with the variables `x₀`, `x₁`, `x₂`,
  and `c.Realize ![x, y, z]` says that the formula `c` is true for `x`, `y`, `z`.
* `M ≅[L] N` says that the structures `M` and `N` satisfy the same first-order sentences.
* `A.Definable L S` says that the set `S` of tuples of elements of a structure is definable by a
  first-order formula with parameters from the set `A`, and `A.Definable₁ L S` says the same for a
  set `S` of elements. `Set.univ` is the set of all elements and `∅` is the empty set of parameters.
* `BooleanSubalgebra.closure 𝒜` is the set of all Boolean combinations of the sets in `𝒜`.
* A `ValuationSubring K` is a valuation ring of the field `K`: a subring that contains `x` or `x⁻¹`
  for every `x ≠ 0` in `K`. The condition `V ≠ ⊤` says that `V` is not the whole field, so that the
  valuation is not trivial. The valuation `V.valuation` is written multiplicatively: `V` is the set
  of all `x` with `V.valuation x ≤ 1`, and the value is small if `x` is close to `0`.
* `insert b A` is the set `A ∪ {b}`. `Set.encard` is the number of elements of a set.
* `Sum.elim b fun _ => x` gives the values `b` to the parameters of a formula `φ(x, y)` and the
  value `x` to its variable.
* `Type w` is a universe of Lean. The language and the field may belong to any universes. The
  elementarily equivalent structures in the definitions belong to the universe of the field.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### C-minimal structures -/

/-- The sets in one variable `x` that are given by the instances `C(x; a, b)` and `C(a; x, b)` of
the ternary relation `C` and by the instances `x = a` of the equality. For a C-relation, the sets
that are given by the instances `C(a; b, x)` are the same as those given by `C(a; x, b)`. -/
def cInstances {M : Type*} (C : M → M → M → Prop) : Set (Set M) :=
  {S | ∃ a b, S = {x | C x a b} ∨ S = {x | C a x b} ∨ S = {a}}

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- The ternary relation on the structure `M` that is defined by the formula `c(x, y, z)`. -/
def Formula.rel₃ (c : L.Formula (Fin 3)) (M : Type*) [L.Structure M] (x y z : M) : Prop :=
  c.Realize ![x, y, z]

/-- **C-minimal structures.** Let the formula `c(x, y, z)` define a C-relation on the `L`-structure
`M`. The structure `M` is C-minimal if, for every `L`-structure `N` that is elementarily equivalent
to `M`, each subset of `N` that is definable with parameters is a Boolean combination of instances
of the C-relation and of the equality. -/
def IsCMinimal (c : L.Formula (Fin 3)) (M : Type w) [L.Structure M] : Prop :=
  ∀ (N : Type w') [L.Structure N], M ≅[L] N → ∀ S : Set N, (Set.univ : Set N).Definable₁ L S →
    S ∈ BooleanSubalgebra.closure (cInstances (c.rel₃ N))

end FirstOrder.Language

namespace P0070

/-! ### C-minimal fields -/

/-- **C-minimal fields.** Let `K` be a field with a valuation ring `V` and with the structure of a
language `L`. This definition says that `V ≠ K`, that the addition, the multiplication and the
valuation of `K` are definable without parameters in the `L`-structure, and that the `L`-structure
is C-minimal with respect to the C-relation `v (y - z) < v (x - y)`, where `v` is the valuation that
belongs to `V`. For this C-relation the sets `{x | C(a; x, b)}` are the open balls, the sets
`{x | C(x; a, b)}` are the complements of the closed balls, and the radii are all possible
values. -/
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

/-! ### The algebraic closure -/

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

/-! ### The theorems -/

variable {K : Type w} [Field K] {V : ValuationSubring K}

/-- **C-minimal fields have the exchange property** (W. Johnson). In every C-minimal field the
algebraic closure has the exchange property. This answers the question of Haskell and
Macpherson. -/
theorem exchange_property {L : Language.{u, v}} [L.Structure K] (hV : IsCMinimalField L V) :
    HasExchange L K := by
  sorry

/-- **Every C-minimal field is a geometric structure** (W. Johnson). -/
theorem geometric {L : Language.{u, v}} [L.Structure K] (hV : IsCMinimalField L V) :
    IsGeometric L K := by
  sorry

/-- **Algebraically closed valued fields** (D. Macpherson and C. Steinhorn). Let `K` be an
algebraically closed field with a valuation ring `V ≠ K`. There is a language `L` with a structure
on `K` such that `K` is a C-minimal field: the language of valued fields. -/
theorem valued_field [IsAlgClosed K] (hV : V ≠ ⊤) :
    ∃ (L : Language.{0, 0}) (_ : L.Structure K), IsCMinimalField L V := by
  sorry

end P0070
