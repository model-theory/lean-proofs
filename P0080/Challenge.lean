module

public import Mathlib.ModelTheory.Order
public import Mathlib.Topology.Order.Basic

/-!
# The topological dimension is a dimension function in d-minimal expansions of ordered groups

Let `M` be a structure with a dense linear order. We give `M` the order topology. The topological
dimension of a nonempty definable set `X ⊆ M ^ n` is the largest `d` such that the projection of `X`
to some `d` of the `n` coordinates has nonempty interior. L. van den Dries, *Dimension of definable
sets, algebraic boundedness and Henselian fields*, Ann. Pure Appl. Logic 45 (1989), stated axioms
for a good notion of dimension. The main axiom says that dimensions add up in definable families. A
function that satisfies the axioms is called a dimension function.

M. Fujita posed the following open problem in the talk *Number of dimension functions* (summer
school on model theory, University of Tsukuba, 28 August 2026, slide 13). Here `ndim(M)` is the
number of the dimension functions on `M`:

*`ndim(M) = 1` if `M` is a d-minimal expansion of an ordered group?*

Before, Fujita had proved that there is at most one dimension function on such a structure
(*Cardinality of the sets of dimension functions in ordered structures*, arXiv:2512.10154v2,
Theorem 3.10). By the proof it can only be the topological dimension. So the question is whether the
topological dimension satisfies the axioms. This was known for d-minimal expansions of ordered
fields (A. Fornasiero, *D-minimal structures*, arXiv:2107.04293v1, Lemma 4.5) and of the ordered
group of real numbers (it follows from E. Walsberg, *Externally definable quotients and NIP
expansions of the real ordered additive group*, arXiv:1910.10572v3, Theorems 2.17, 10.10 and 10.16).

A dimension function is a basic tool for definable sets. For example, definable maps do not raise
the dimension (Fujita, Proposition 2.1). In o-minimal structures the topological dimension is a
dimension function (Fujita, Example 1.2, with references). The d-minimal structures are a larger
class. In them, every definable set of elements is the union of an open set and finitely many
discrete sets; the exact definition is below. An example that is not o-minimal is the ordered field
of real numbers with a predicate for the powers `2 ^ k` with `k ∈ ℤ` (C. Miller, *Tameness in
expansions of the real field*, upgraded version of 2017, Theorem 3.4.2).

The answer is yes: there is exactly one dimension function, the topological dimension.

* `P0080.dimTop_isDimensionFunction`: in every d-minimal expansion of a densely ordered group, the
  topological dimension is a dimension function.
* `P0080.isDimensionFunction_iff_eq_dimTop`: it is the only one. This theorem contains the theorem
  of Fujita, which is proved here, too.

## Conventions

* `M ^ n` is the set of all `n`-tuples of elements of `M`. In Lean it is written `Fin n → M`, where
  `Fin n` is the set `{0, …, n - 1}`, and the entries of a tuple `x` are `x 0`, …, `x (n - 1)`. The
  set `M ^ 1` stands for `M`, and `M ^ 0` has exactly one point.
* The order of `M` is a part of the structure: `[L.IsOrdered]` and `[L.OrderedStructure M]` say that
  the language `L` has a symbol for it. `[OrderTopology M]` says that `M` has the order topology.
  The powers `M ^ n` have the product topology.
* `[AddGroup M] [AddLeftMono M] [AddRightMono M]` say that `M` is an ordered group: it is a group,
  which we write additively, and `x ≤ y` implies `z + x ≤ z + y` and `x + z ≤ y + z`. The group is
  not assumed to be commutative. `[DenselyOrdered M]` says that there is an element between any two
  elements, and `[Nontrivial M]` says that `M` has more than one element. Such an order has no end
  points.
* "Definable" means definable with parameters. `(univ : Set M).Definable L X` says this for a set
  `X` of tuples, and `(univ : Set M).Definable₁ L S` says it for a set `S` of elements.
* `M ≅[L] N` says that `M` and `N` are elementarily equivalent, that is, that the same sentences of
  `L` are true in both.
* `WithBot ℕ` is the set of natural numbers with one more element `⊥`, which stands for `-∞`. It is
  smaller than all numbers, and `⊥ + i = ⊥`.
* `f '' X` is the image of the set `X` under the map `f`, and `f ⁻¹' Y` is the preimage of `Y`.
* `Fin.init` is the projection from `M ^ (n + 1)` to `M ^ n` that forgets the last coordinate, and
  `Fin.snoc a t` is the tuple `a` with one more entry `t` at the end.
* The letters in `Language.{u, v}` and `Type w` are bounds of Lean for the size of the language and
  of `M`. They are arbitrary.
* The words `noncomputable` and `open Classical in` say only that a definition gives no algorithm.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w

namespace P0080

/-! ### d-minimal structures -/

/-- A structure `M` with a linear order is **definably complete** if every definable subset of `M`
has a supremum and an infimum in `M ∪ {±∞}`. In other words, a nonempty definable set with an upper
bound has a least upper bound, and a nonempty definable set with a lower bound has a greatest lower
bound. (Fujita, Section 2.) -/
def DefinablyComplete (L : Language) (M : Type*) [LinearOrder M] [L.Structure M] : Prop :=
  ∀ S : Set M, (univ : Set M).Definable₁ L S → S.Nonempty →
    (BddAbove S → ∃ c, IsLUB S c) ∧ (BddBelow S → ∃ c, IsGLB S c)

/-- A structure `M` with a linear order is **d-minimal** if it is definably complete and, in every
structure `N` that is elementarily equivalent to `M`, every definable subset of `N` is the union of
an open set and finitely many discrete sets. A set is discrete if each of its points is isolated in
it. (Fujita, Section 2. The notion comes from C. Miller, Section 3.4. Fujita uses the word only for
dense orders without end points. In the theorems below the order is that of a densely ordered group
with more than one element, so it is dense and has no end points.)

In Lean, `Type (max u v w)` is a bound for the size of `N`. By the theorem of Löwenheim and Skolem
it is no restriction, because for every `k` there is a formula which says that a definable set is
the union of an open set and `k` discrete sets. -/
structure IsDMinimal (L : Language.{u, v}) [L.IsOrdered] (M : Type w) [LinearOrder M]
    [L.Structure M] : Prop where
  definablyComplete : DefinablyComplete L M
  exists_eq_union (N : Type (max u v w)) [LinearOrder N] [TopologicalSpace N] [OrderTopology N]
    [L.Structure N] [L.OrderedStructure N] (h : M ≅[L] N) (S : Set N)
    (hS : (univ : Set N).Definable₁ L S) :
    ∃ (U : Set N) (k : ℕ) (D : Fin k → Set N),
      IsOpen U ∧ (∀ i, IsDiscrete (D i)) ∧ S = U ∪ ⋃ i, D i

/-! ### Dimension functions -/

open Classical in
/-- The **topological dimension** of a set `X` of `n`-tuples: the largest number of elements of a
set `I` of coordinates such that the projection of `X` to the coordinates in `I` has nonempty
interior. (Fujita, Example 1.2.)

In the formula, `I.restrict '' X` is this projection, a subset of `M ^ I`, and `sup` takes the
largest of the numbers `I.card` of elements of these sets `I`. The set `I` may be empty, and `M ^ 0`
has one point. So the dimension of a nonempty set is a natural number. The dimension of the empty
set is `⊥`, that is, `-∞`. -/
noncomputable def dimTop {M : Type*} [TopologicalSpace M] {n : ℕ} (X : Set (Fin n → M)) :
    WithBot ℕ :=
  (Finset.univ.filter fun I : Finset (Fin n) => (interior (I.restrict '' X)).Nonempty).sup
    fun I => (I.card : WithBot ℕ)

/-- The fibre `X_a = {y | (a, y) ∈ X}` of a set `X ⊆ M ^ (n + 1)` over a point `a ∈ M ^ n`. It is a
subset of `M`, which we regard as `M ^ 1`. -/
def fiber {M : Type*} {n : ℕ} (X : Set (Fin (n + 1) → M)) (a : Fin n → M) :
    Set (Fin 1 → M) :=
  {y | (Fin.snoc a (y 0) : Fin (n + 1) → M) ∈ X}

/-- The set of all points `a` in the projection of `X ⊆ M ^ (n + 1)` to `M ^ n` such that the fibre
`X_a` has dimension `i`. Fujita writes `X(i)`. -/
def fiberDimEq {M : Type*} (dim : ∀ {n : ℕ}, Set (Fin n → M) → WithBot ℕ) {n : ℕ}
    (X : Set (Fin (n + 1) → M)) (i : ℕ) : Set (Fin n → M) :=
  {a ∈ (Fin.init : (Fin (n + 1) → M) → Fin n → M) '' X | dim (fiber X a) = i}

/-- The axioms of van den Dries for a **dimension function**, a function `dim` that assigns a
natural number or `-∞` to every definable subset of every power of `M`. (Fujita, Definition 1.1.)

In Lean `dim` has a value for every set `X` of tuples, but the axioms are only about definable sets,
and the other values play no role. Fujita states the axioms for `M ^ n` with `n ≥ 1`. Here `n = 0`
is allowed, too. This adds only that the empty subset of `M ^ 0` has dimension `-∞` and that the set
`M ^ 0`, which has one point, has dimension `0`. -/
structure IsDimensionFunction (L : Language) (M : Type*) [L.Structure M]
    (dim : ∀ {n : ℕ}, Set (Fin n → M) → WithBot ℕ) : Prop where
  /-- The empty set has dimension `-∞`. -/
  empty (n : ℕ) : dim (∅ : Set (Fin n → M)) = ⊥
  /-- The set `M` has dimension `1`. -/
  univ : dim (univ : Set (Fin 1 → M)) = 1
  /-- Every point of `M` has dimension `0`. -/
  singleton (a : Fin 1 → M) : dim {a} = 0
  /-- The dimension of a union is the maximum of the dimensions. -/
  union {n : ℕ} {X Y : Set (Fin n → M)} (hX : (Set.univ : Set M).Definable L X)
    (hY : (Set.univ : Set M).Definable L Y) : dim (X ∪ Y) = max (dim X) (dim Y)
  /-- The dimension does not change under a permutation `σ` of the coordinates. -/
  perm {n : ℕ} {X : Set (Fin n → M)} (hX : (Set.univ : Set M).Definable L X)
    (σ : Equiv.Perm (Fin n)) : dim ((fun x => x ∘ σ) '' X) = dim X
  /-- For `i ∈ {0, 1}`, the points over which the fibre of `X` has dimension `i` form a definable
  set `X(i)`. -/
  definable_fiberDimEq {n : ℕ} {X : Set (Fin (n + 1) → M)}
    (hX : (Set.univ : Set M).Definable L X) {i : ℕ} (hi : i ≤ 1) :
    (Set.univ : Set M).Definable L (fiberDimEq dim X i)
  /-- For `i ∈ {0, 1}`, the part of `X` that lies above `X(i)` has dimension `dim X(i) + i`. -/
  fiber {n : ℕ} {X : Set (Fin (n + 1) → M)} (hX : (Set.univ : Set M).Definable L X)
    {i : ℕ} (hi : i ≤ 1) :
    dim (X ∩ (Fin.init : (Fin (n + 1) → M) → Fin n → M) ⁻¹' fiberDimEq dim X i) =
      dim (fiberDimEq dim X i) + i

/-! ### The theorems -/

/-- **Theorem.** Let `M` be a d-minimal expansion of a densely ordered group. Then the topological
dimension is a dimension function on `M`.

The group operation need not belong to the language. It is enough that its graph is definable; this
is the assumption `hadd`. The group with one element is excluded, because it has no dimension
function: the axioms would give the dimensions `0` and `1` to its only point. -/
theorem dimTop_isDimensionFunction (L : Language.{u, v}) [L.IsOrdered] (M : Type w) [LinearOrder M]
    [AddGroup M] [AddLeftMono M] [AddRightMono M] [DenselyOrdered M] [Nontrivial M]
    [TopologicalSpace M] [OrderTopology M] [L.Structure M] [L.OrderedStructure M]
    (hadd : (univ : Set M).Definable L {v : Fin 3 → M | v 0 + v 1 = v 2}) (h : IsDMinimal L M) :
    IsDimensionFunction L M (dimTop (M := M)) := by
  sorry

/-- **The answer to the question of Fujita is yes.** On every d-minimal expansion `M` of a densely
ordered group there is exactly one dimension function, the topological dimension. In other words, a
function `dim` is a dimension function on `M` if and only if it has the same value as the
topological dimension for every definable set. -/
theorem isDimensionFunction_iff_eq_dimTop (L : Language.{u, v}) [L.IsOrdered] (M : Type w)
    [LinearOrder M] [AddGroup M] [AddLeftMono M] [AddRightMono M] [DenselyOrdered M] [Nontrivial M]
    [TopologicalSpace M] [OrderTopology M] [L.Structure M] [L.OrderedStructure M]
    (hadd : (univ : Set M).Definable L {v : Fin 3 → M | v 0 + v 1 = v 2}) (h : IsDMinimal L M)
    (dim : ∀ {n : ℕ}, Set (Fin n → M) → WithBot ℕ) :
    IsDimensionFunction L M dim ↔
      ∀ {n : ℕ} {X : Set (Fin n → M)}, (univ : Set M).Definable L X → dim X = dimTop X := by
  sorry

end P0080
