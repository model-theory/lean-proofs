module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.ModelTheory.Order

/-!
# Finite central extensions of o-minimal groups are definable

Let `M` be an o-minimal structure, for example the field of real numbers, and let `H` be a group
that is definable in `M`. Let `1 → Γ → G → H → 1` be a central extension of `H` by a finite group
`Γ`, where `G` is only an abstract group. Is this extension definable in `M` as well, up to
isomorphism? A. Berarducci, Y. Peterzil and A. Pillay, *Group covers, o-minimality, and
categoricity*, Confluentes Math. 2 (2010), arXiv:1009.5097v1, Section 2, ask it in these words:

> Let `M` be an o-minimal structure, let `H` be a definably connected group in `M` and let
> `π : G → H` be a finite central extension of `H`. We study the following problem:
> Problem 2.1. When is `(G, π, M)` (naturally) interpretable in `M`?

In their terminology, the extension is naturally interpretable in `M` with parameters if there are a
group `G₀` and a homomorphism `π₀ : G₀ → H`, both definable in `M` with parameters, and an
isomorphism from the extension `π` to the extension `π₀` that is the identity on `M`.

They proved that this is always so if `H` is commutative (Theorem 2.9), and they wrote that they did
not know the answer even for `H = SO₃(ℝ)` and a kernel with two elements. E. Baro and D. Palacín,
*Finite central extensions of o-minimal groups*, Math. Z. 310 (2025), arXiv:2407.16440v2, proved it
for all definably connected solvable groups (Theorem 3.4). They write in Section 1 that Berarducci,
Peterzil and Pillay conjectured it for all definably connected groups, and that it is true for many
groups that are definable in o-minimal expansions of the field of real numbers, because a conjecture
of J. Milnor on the homology of Lie groups is known for them. (For results of this kind see C.-H.
Sah, *Homology of classical Lie groups made discrete, I*, Comment. Math. Helv. 61 (1986), page 309.)
I. Amrani, *The Friedlander-Milnor conjectures*, arXiv:1511.06101v4 (preprint, 2021), states this
conjecture as a theorem for all Lie groups (Theorem 1.7). From it the answer follows for all
definably connected groups in o-minimal expansions of the field of real numbers.

The question is the o-minimal form of a question on Lie groups. A group `H` that is definable in an
o-minimal expansion of the field of real numbers is a Lie group. If `H` is definably connected, then
the extension is definable if and only if `G` has a topology that makes `π` a covering map of Lie
groups (Berarducci, Peterzil and Pillay, Proposition 2.2). Whether every finite central extension of
a compact connected Lie group is of this kind is related to Milnor's conjecture.

The answer is: always. The group `H` need not be definably connected, and the kernel of `π` need not
lie in the centre of `G`.

* `P0109.exists_equiv_definable_extension`: every central extension of a definable group by a finite
  group is equivalent to a definable one. This is the answer to the question.
* `P0109.exists_definable_group_of_finite_kernel`: if an abstract group has a homomorphism with a
  finite kernel onto a definable group, then, up to isomorphism, the group and the homomorphism are
  definable.

In the theorems the definable group is called `G`, and the group in the middle is called `E`.

## Conventions

* `M` is a nonempty set with a linear order that is dense and has no end points, as in the article
  of Baro and Palacín. This is said by `LinearOrder M`, `DenselyOrdered M`, `NoMinOrder M`,
  `NoMaxOrder M` and `Nonempty M`. `L` is a first-order language, and `L.Structure M` says that `M`
  is a structure for `L`. The assumptions `L.IsOrdered` and `L.OrderedStructure M` say that `L` has
  a symbol for the order, and that this symbol is interpreted by the order of `M`.
* `Fin n` is the set `{0, …, n - 1}`, and `Fin n → M` is the set `M ^ n` of the `n`-tuples of
  elements of `M`.
* `(univ : Set M).Definable L S` says that the set `S` of tuples is definable in the structure `M`
  by a first-order formula of `L` with parameters from `M`. For a set `S` of elements of `M` this is
  `(univ : Set M).Definable₁ L S`. In this file, *definable* always means definable with parameters.
* The pair of two tuples `x` and `y` is written `Sum.elim x y`. It is a tuple whose set of indices
  is `Fin m ⊕ Fin n`, the disjoint union of the sets of indices of `x` and `y`. So
  `Sum.elim (Sum.elim x y) z` is the triple of the tuples `x`, `y` and `z`.
* `Group E` says that `E` is a group, and `CommGroup Γ` says that `Γ` is a commutative group. For a
  subset `G` of `M ^ n`, `Group G` is a structure of a group on the elements of `G`.
* `E →* G` consists of the homomorphisms from the group `E` to the group `G`, and `E ≃* X` of the
  isomorphisms from `E` to `X`. `π.ker` is the kernel of `π`.
* `S : GroupExtension Γ E G` is an exact sequence `1 → Γ → E → G → 1` of groups. Its two
  homomorphisms are `S.inl : Γ →* E` and `S.rightHom : E →* G`. The extension is *central* if the
  image of `Γ` lies in the centre of `E`, that is, `S.inl.range ≤ Subgroup.center E`.
* Two extensions `S` and `S'` of `G` by `Γ` are *equivalent* if there is an isomorphism between the
  groups in the middle that respects the homomorphisms from `Γ` and to `G`. In Lean this is
  `Nonempty (S.Equiv S')`.
* The letters `u`, `v`, `w`, … in `Language.{u, v}` and `Type w` are parameters of Lean for the size
  of the languages, structures and groups. They are arbitrary.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w u₁ u₂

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
definable with parameters from `M` is a finite union of points and open intervals. (A. Berarducci,
Y. Peterzil and A. Pillay, Section 1. There the order is definable in the structure without
parameters. In the theorems below the language has a symbol for it.) -/
class FirstOrder.Language.IsOMinimal (L : Language) (M : Type*) [LinearOrder M] [L.Structure M] :
    Prop where
  /-- Every definable subset of `M` is a finite union of points and open intervals. -/
  isFiniteUnionOfPointsAndIntervals_of_definable₁ :
    ∀ ⦃s : Set M⦄, (Set.univ : Set M).Definable₁ L s → s.IsFiniteUnionOfPointsAndIntervals

namespace P0109

/-! ### Definable groups and definable maps -/

section Definitions

variable (L : Language.{u, v}) {M : Type w} [L.Structure M] {m n : ℕ}

/-- **Definable groups.** The group `G`, whose elements form a subset of `M ^ n`, is definable: this
subset and the graph of the multiplication are definable. The graph is the set of all triples
`(x, y, x * y)` with `x` and `y` in `G`. (A. Berarducci, Y. Peterzil and A. Pillay, Section 1: "when
we speak of a group `G` definable in an o-minimal structure `M`, we will tacitly assume that in fact
the universe of `G` is a subset of some `M ^ n`".) -/
def DefinableGroup (G : Set (Fin n → M)) [Group G] : Prop :=
  (univ : Set M).Definable L G ∧
    (univ : Set M).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → M |
      ∃ x y : G, z = Sum.elim (Sum.elim x y) (x * y : G)}

/-- **Definable maps.** The map `f` from the set `X ⊆ M ^ m` to the set `Y ⊆ M ^ n` is definable:
its graph, the set of all pairs `(x, f x)` with `x` in `X`, is definable. -/
def DefinableMap {X : Set (Fin m → M)} {Y : Set (Fin n → M)} (f : X → Y) : Prop :=
  (univ : Set M).Definable L {z : Fin m ⊕ Fin n → M | ∃ x : X, z = Sum.elim x (f x)}

end Definitions

/-! ### The theorems -/

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

/-- **The answer to the question: always.** Let `M` be an o-minimal expansion of a dense linear
order without end points, let `G ⊆ M ^ n` be a definable group, and let `Γ` be a finite commutative
group. Let `S` be a central extension `1 → Γ → E → G → 1` of abstract groups. Then there are a
definable group `X ⊆ M ^ m` and an extension `S'` of the form `1 → Γ → X → G → 1` such that the
homomorphism from `X` to `G` is definable and `S'` is equivalent to `S`.

In the question the group `G` is definably connected, that is, it has no definable subgroup of
finite index except itself. This is not needed. The homomorphism from `Γ` to `X` is a map from a
finite set to a power of `M`, so there is no condition on it. -/
theorem exists_equiv_definable_extension {n : ℕ} (G : Set (Fin n → M)) [Group G]
    (hG : DefinableGroup L G) {Γ : Type u₁} {E : Type u₂} [CommGroup Γ] [Finite Γ] [Group E]
    (S : GroupExtension Γ E G) (hS : S.inl.range ≤ Subgroup.center E) :
    ∃ (m : ℕ) (X : Set (Fin m → M)) (_ : Group X) (S' : GroupExtension Γ X G),
      DefinableGroup L X ∧ DefinableMap L S'.rightHom ∧ Nonempty (S.Equiv S') := by
  sorry

/-- **Kernels that are not central.** Let `M` and `G` be as before, and let `π` be a homomorphism
from an abstract group `E` onto `G` with a finite kernel. Then there are a definable group
`X ⊆ M ^ m`, an isomorphism `φ` from `E` to `X`, and a definable homomorphism `ρ` from `X` to `G`
such that `ρ (φ e) = π e` for all `e`.

The kernel need not lie in the centre of `E`, and it need not be commutative. The first theorem
follows from this one. -/
theorem exists_definable_group_of_finite_kernel {n : ℕ} (G : Set (Fin n → M)) [Group G]
    (hG : DefinableGroup L G) {E : Type u₂} [Group E] (π : E →* G) (hπ : Function.Surjective π)
    (hker : Finite π.ker) :
    ∃ (m : ℕ) (X : Set (Fin m → M)) (_ : Group X) (φ : E ≃* X) (ρ : X →* G),
      DefinableGroup L X ∧ DefinableMap L ρ ∧ ∀ e, ρ (φ e) = π e := by
  sorry

end P0109
