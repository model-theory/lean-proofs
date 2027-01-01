module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.ModelTheory.Order

/-!
# Normal generators of perfect groups definable in o-minimal structures

A group is *perfect* if it is equal to its commutator subgroup. J. Wiegold asked whether every
finitely generated perfect group is the normal closure of one element, that is, whether it has an
element that lies in no proper normal subgroup. A. Conversano, *Definable rank, o-minimal groups,
and Wiegold's problem*, arXiv:2307.12474v2, studies the following analogue for groups that are
definable in an o-minimal structure. Only the definable normal subgroups matter, and there is no
condition in the place of "finitely generated":

*Let `G` be a perfect group that is definable in an o-minimal structure. Is there an element `x` of
`G` such that no proper definable normal subgroup of `G` contains `x`?*

Conversano calls such an element `x` a *normal generator* of `G`, and a group that has one *normally
monogenic* (Definition 1.2).

**The answer is yes.** This is Theorem E of Conversano.

* `P0068.exists_normal_generator_of_isPerfect`: the answer.
* `P0068.exists_normal_generator_of_no_commutative_quotient`: a slightly more general statement,
  which the proof gives as well. It is enough that no proper definable normal subgroup of `G` has a
  commutative quotient.

## Conventions

* `M` is a nonempty set with a linear order that is dense and has no end points. This is said by
  `LinearOrder M`, `DenselyOrdered M`, `NoMinOrder M`, `NoMaxOrder M` and `Nonempty M`. `L` is a
  first-order language, and `L.Structure M` says that `M` is a structure for `L`. The assumptions
  `L.IsOrdered` and `L.OrderedStructure M` say that `L` has a symbol for the order, and that this
  symbol is interpreted by the order of `M`.
* `Fin n` is the set `{0, …, n - 1}`, and `Fin n → M` is the set `M ^ n` of the `n`-tuples of
  elements of `M`.
* `(univ : Set M).Definable L S` says that the set `S` of tuples is definable in the structure `M`
  by a first-order formula of `L` with parameters from `M`. For a set `S` of elements of `M` this is
  `(univ : Set M).Definable₁ L S`. In this file, *definable* always means definable with parameters,
  as in the paper.
* The pair of two tuples `x` and `y` is written `Sum.elim x y`. It is a tuple whose set of indices
  is `Fin n ⊕ Fin n`, the disjoint union of the sets of indices of `x` and `y`. So
  `Sum.elim (Sum.elim x y) z` is the triple of the tuples `x`, `y` and `z`.
* For a subset `G` of `M ^ n`, `Group G` is a structure of a group on the elements of `G`. It need
  not have anything to do with the structure `M`, unless this is said.
* `Subgroup G` consists of the subgroups of `G`, `N.Normal` says that `N` is normal, and `⊤` is the
  subgroup that contains all elements of `G`.
* `Group.IsPerfect G` is the definition of Mathlib: the commutator subgroup of `G` is `⊤`.
* The letters `u`, `v` and `w` in `Language.{u, v}` and `Type w` are parameters of Lean for the size
  of the languages and structures. They are arbitrary.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w

/-! ### O-minimal structures -/

namespace Set

variable {M : Type*} [LinearOrder M]

/-- The set `I` is an **open interval**, which may be empty or unbounded: `∅`, the whole line,
`(-∞, b)`, `(a, ∞)` or `(a, b)`. -/
def IsOpenIntervalOrRay (I : Set M) : Prop :=
  I = ∅ ∨ I = Set.univ ∨ (∃ b : M, I = Set.Iio b) ∨ (∃ a : M, I = Set.Ioi a) ∨
    ∃ a b : M, I = Set.Ioo a b

/-- The set `S` is a **finite union of points and open intervals**: it is the union of a finite set
`P` of points and of the members of a finite set `ℐ` of open intervals. -/
def IsFiniteUnionOfPointsAndIntervals (S : Set M) : Prop :=
  ∃ (P : Set M) (ℐ : Set (Set M)),
    P.Finite ∧ ℐ.Finite ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧ S = P ∪ ⋃₀ ℐ

end Set

/-- A structure on a linearly ordered set `M` is **o-minimal** if every subset of `M` that is
definable with parameters from `M` is a finite union of points and open intervals. -/
class FirstOrder.Language.IsOMinimal (L : Language) (M : Type*) [LinearOrder M] [L.Structure M] :
    Prop where
  /-- Every definable subset of `M` is a finite union of points and open intervals. -/
  isFiniteUnionOfPointsAndIntervals_of_definable₁ :
    ∀ ⦃s : Set M⦄, (Set.univ : Set M).Definable₁ L s → s.IsFiniteUnionOfPointsAndIntervals

namespace P0068

/-! ### Definable groups and definable subgroups -/

section Definitions

variable (L : Language.{u, v}) {M : Type w} [L.Structure M] {n : ℕ}

/-- **Definable groups.** The group `G`, whose elements form a subset of `M ^ n`, is definable: this
subset and the graph of the multiplication are definable. The graph is the set of all triples
`(x, y, x * y)` with `x` and `y` in `G`. -/
def DefinableGroup (G : Set (Fin n → M)) [Group G] : Prop :=
  (univ : Set M).Definable L G ∧
    (univ : Set M).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → M |
      ∃ x y : G, z = Sum.elim (Sum.elim x y) (x * y : G)}

/-- **Definable subgroups.** The subgroup `N` of `G ⊆ M ^ n` is definable: its elements form a
definable subset of `M ^ n`. -/
def DefinableSubgroup {G : Set (Fin n → M)} [Group G] (N : Subgroup G) : Prop :=
  (univ : Set M).Definable L ((↑) '' (N : Set G) : Set (Fin n → M))

end Definitions

/-! ### The theorems -/

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

/-- **The answer to the question** (A. Conversano, Theorem E). Let `M` be an o-minimal expansion of
a dense linear order without end points, and let `G ⊆ M ^ n` be a definable group. If `G` is
perfect, then there is an element `x` of `G` that lies in no proper definable normal subgroup of
`G`. In other words, the only definable normal subgroup of `G` that contains `x` is `G` itself. -/
theorem exists_normal_generator_of_isPerfect {n : ℕ} (G : Set (Fin n → M)) [Group G]
    (hG : DefinableGroup L G) (hperfect : Group.IsPerfect G) :
    ∃ x : G, ∀ N : Subgroup G, N.Normal → DefinableSubgroup L N → x ∈ N → N = ⊤ := by
  sorry

/-- **A more general statement.** Let `M` be as before, and let `G ⊆ M ^ n` be a definable group.
Suppose that `G` is the only definable normal subgroup of `G` that contains all commutators
`x * y * x⁻¹ * y⁻¹`. In other words, for a definable normal subgroup `N` of `G` the group `G/N` is
commutative only if it is trivial. Then there is an element `x` of `G` that lies in no proper
definable normal subgroup of `G`.

If `G` is perfect, then every normal subgroup that contains all commutators is equal to `G`, whether
it is definable or not. So the first theorem follows from this one. -/
theorem exists_normal_generator_of_no_commutative_quotient {n : ℕ} (G : Set (Fin n → M)) [Group G]
    (hG : DefinableGroup L G)
    (hcomm : ∀ N : Subgroup G, N.Normal → DefinableSubgroup L N →
      (∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N) → N = ⊤) :
    ∃ x : G, ∀ N : Subgroup G, N.Normal → DefinableSubgroup L N → x ∈ N → N = ⊤ := by
  sorry

end P0068
