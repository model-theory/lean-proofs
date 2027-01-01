module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Quasi-isometry of finitely generated groups is a universal `K_σ` equivalence relation

An equivalence relation on a Polish space `X` is `K_σ` if it is, as a subset of `X × X`, a union of
countably many compact sets. Let `𝒢` be the Polish space of finitely generated groups with a marked
finite tuple of generators, where a tuple is identified with the one that is obtained by appending
the identity. S. Thomas, *On the complexity of the quasi-isometry and virtual isomorphism problems
for finitely generated groups*, Groups Geom. Dyn. 2 (2008), 281-307, proved that quasi-isometry is a
`K_σ` equivalence relation on `𝒢` (Theorem 3.2) and stated this conjecture (Conjecture 1.9):

*Quasi-isometry of finitely generated groups is a universal `K_σ` equivalence relation.*

That is: for every `K_σ` equivalence relation `E` on a Polish space `X` there is a Borel map
`f : X → 𝒢` such that `x` and `y` are equivalent if and only if the groups `f x` and `f y` are
quasi-isometric.

**The conjecture is true.** This is a theorem of M. Lupini, *Quasi-isometry of finitely generated
groups is universal among `K_σ` equivalence relations*, Zenodo (2026),
https://zenodo.org/records/24614278, Theorem A and Corollary B.

* `P0017.markedGroup_polishSpace`: the space `𝒢`, which is defined below, is a Polish space.
* `P0017.quasiIsometric_equivalence`: quasi-isometry is an equivalence relation on `𝒢`.
* `P0017.quasiIsometric_isSigmaCompact`: this relation is `K_σ`.
* `P0017.quasiIsometric_universal`: every `K_σ` equivalence relation on a Polish space is Borel
  reducible to it. With the three theorems before it this is the first part of Corollary B.
* `P0017.boundedDifference_reduction`: Theorem A. There is a continuous map from the product of the
  sets `{0, …, i}` into the space of groups with five marked generators, such that the groups that
  belong to `x` and `y` are quasi-isometric if and only if the numbers `|x i - y i|` are bounded.
  C. Rosendal proved that the relation of bounded difference is a universal `K_σ` equivalence
  relation (*Cofinal families of Borel equivalence relations and quasiorders*, J. Symb. Log. 70
  (2005), Proposition 19).

## Conventions

* `FreeGroup ι` is the free group on the letters `i : ι`, and `FreeGroup.of i` is the letter `i`.
  For an element `w` of it, `w.norm` is the length of the reduced word `w`, where a letter and its
  inverse have the length `1`.
* A group with the generators `gᵢ`, `i : ι`, is given by the kernel `N` of the homomorphism
  `FreeGroup ι → G` with `i ↦ gᵢ`. This is a normal subgroup, and the group is `FreeGroup ι ⧸ N`,
  in which the letter `i` represents `gᵢ`. In this way the normal subgroups of `FreeGroup ι`
  correspond to the groups with a marked generating family `(gᵢ)`, up to isomorphisms that respect
  the families. In the definitions below, `(w : FreeGroup ι ⧸ N)` is the element that the word `w`
  represents.
* A finite tuple `(g₀, …, gₘ₋₁)` of generators becomes an infinite sequence if we append the
  identity infinitely often. So the points of `𝒢` are given by the normal subgroups of
  `FreeGroup ℕ` that contain the letter `k` for all large `k`.
* The word metrics for two finite generating tuples of the same group are quasi-isometric. So it
  does not matter for the theorems which tuple is marked.
* `Fin (i + 1)` is the set `{0, …, i}`, and `(i : ℕ) → Fin (i + 1)` is the product of these sets for
  `i = 0, 1, 2, …`, with the product topology.
* From Mathlib: `PolishSpace X` says that the topology of `X` has a countable base and comes from a
  complete metric; `BorelSpace X`, that the measurable sets of `X` are the Borel sets;
  `IsSigmaCompact s`, that `s` is a union of countably many compact sets; and `Measurable f`, that
  the preimages of measurable sets under `f` are measurable. So here `Measurable` means Borel.
  `α ≃ β` is the type of the bijections between `α` and `β`.
-/

@[expose] public section

open Set

universe u

namespace P0017

/-! ### Word metrics and quasi-isometries -/

section QuasiIsometry

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The **length** of an element `g` of `FreeGroup ι ⧸ N`: the least length of a word in the letters
and their inverses that represents `g`. -/
noncomputable def wordLength (N : Subgroup (FreeGroup ι)) (g : FreeGroup ι ⧸ N) : ℕ :=
  sInf {n | ∃ w : FreeGroup ι, (w : FreeGroup ι ⧸ N) = g ∧ w.norm = n}

/-- The **word metric** on `FreeGroup ι ⧸ N`. -/
noncomputable def wordDist (N : Subgroup (FreeGroup ι)) [N.Normal] (g h : FreeGroup ι ⧸ N) : ℕ :=
  wordLength N (g⁻¹ * h)

/-- The groups `FreeGroup ι ⧸ N` and `FreeGroup κ ⧸ M` with their word metrics are
**quasi-isometric**: there are a map `φ` and constants `A ≥ 1` and `B ≥ 0` with
`A⁻¹ * d(g, h) - B ≤ d(φ g, φ h) ≤ A * d(g, h) + B`, such that every element has distance at most
`B` from the image of `φ`. -/
def QuasiIsometric (N : Subgroup (FreeGroup ι)) [N.Normal] (M : Subgroup (FreeGroup κ))
    [M.Normal] : Prop :=
  ∃ (φ : FreeGroup ι ⧸ N → FreeGroup κ ⧸ M) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
    (∀ g h, A⁻¹ * wordDist N g h - B ≤ wordDist M (φ g) (φ h) ∧
      (wordDist M (φ g) (φ h) : ℝ) ≤ A * wordDist N g h + B) ∧
    ∀ y, ∃ g, (wordDist M (φ g) y : ℝ) ≤ B

/-- The groups `FreeGroup ι ⧸ N` and `FreeGroup κ ⧸ M` with their word metrics are **bi-Lipschitz
equivalent**: there are a bijection `φ` and a constant `A ≥ 1` with
`A⁻¹ * d(g, h) ≤ d(φ g, φ h) ≤ A * d(g, h)`. -/
def BiLipschitzEquivalent (N : Subgroup (FreeGroup ι)) [N.Normal] (M : Subgroup (FreeGroup κ))
    [M.Normal] : Prop :=
  ∃ (φ : FreeGroup ι ⧸ N ≃ FreeGroup κ ⧸ M) (A : ℝ), 1 ≤ A ∧
    ∀ g h, A⁻¹ * wordDist N g h ≤ wordDist M (φ g) (φ h) ∧
      (wordDist M (φ g) (φ h) : ℝ) ≤ A * wordDist N g h

end QuasiIsometry

/-! ### The space of finitely generated marked groups -/

/-- A point of the space `𝒢`: a finitely generated group with a marked finite tuple of generators,
where a tuple is identified with the one that is obtained by appending the identity. It is given by
the kernel of the map from the free group on the letters `0, 1, 2, …`, which contains almost all
letters. -/
@[ext] structure MarkedGroup where
  /-- The words that are trivial in the group. -/
  ker : Subgroup (FreeGroup ℕ)
  normal : ker.Normal
  almost_all : ∃ m, ∀ k ≥ m, FreeGroup.of k ∈ ker

namespace MarkedGroup

/-- The words that are trivial in `G` form a normal subgroup, and so `FreeGroup ℕ ⧸ G.ker` is a
group. It is the group that the point `G` stands for. -/
instance (G : MarkedGroup) : G.ker.Normal := G.normal

/-- The set `𝒢ₘ` of the groups with at most `m` marked generators. -/
def withGenerators (m : ℕ) : Set MarkedGroup := {G | ∀ k ≥ m, FreeGroup.of k ∈ G.ker}

/-- The topology of `𝒢`, as the union of the spaces `𝒢₀ ⊆ 𝒢₁ ⊆ 𝒢₂ ⊆ …`. Each `𝒢ₘ` is a compact
space: it is a closed set of subsets of a countable free group, with the topology of pointwise
convergence. Moreover `𝒢ₘ` is open and closed in `𝒢ₘ₊₁`, and so it is open and closed in the union.
Here this topology is given by a subbase. It consists of the sets `{G | w ∈ G.ker}`, for a word `w`,
of their complements, and of the sets `𝒢ₘ`. -/
instance : TopologicalSpace MarkedGroup :=
  .generateFrom ({s | ∃ w, s = {G | w ∈ G.ker}} ∪ {s | ∃ w, s = {G | w ∉ G.ker}} ∪
    {s | ∃ m, s = withGenerators m})

/-- The Borel sets of `𝒢`. -/
instance : MeasurableSpace MarkedGroup := borel _

end MarkedGroup

/-! ### The theorems -/

/-- The space `𝒢` of the finitely generated marked groups is a **Polish space**. -/
theorem markedGroup_polishSpace : PolishSpace MarkedGroup := by
  sorry

/-- **Quasi-isometry of finitely generated groups is an equivalence relation** on `𝒢`. -/
theorem quasiIsometric_equivalence :
    Equivalence fun G H : MarkedGroup => QuasiIsometric G.ker H.ker := by
  sorry

/-- **Quasi-isometry of finitely generated groups is a `K_σ` relation** (S. Thomas, Theorem 3.2):
the set of the pairs of points of `𝒢` whose groups are quasi-isometric is a union of countably many
compact sets. -/
theorem quasiIsometric_isSigmaCompact :
    IsSigmaCompact {p : MarkedGroup × MarkedGroup | QuasiIsometric p.1.ker p.2.ker} := by
  sorry

/-- **Quasi-isometry of finitely generated groups is a universal `K_σ` equivalence relation** (a
theorem of M. Lupini; Conjecture 1.9 of S. Thomas). Let `E` be an equivalence relation on a Polish
space `X` that is, as a set of pairs, a union of countably many compact sets. Then there is a Borel
map `f` from `X` into the space `𝒢` of the finitely generated marked groups such that two points are
equivalent if and only if their images are quasi-isometric groups. -/
theorem quasiIsometric_universal {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (E : X → X → Prop) (hE : Equivalence E)
    (hK : IsSigmaCompact {p : X × X | E p.1 p.2}) :
    ∃ f : X → MarkedGroup, Measurable f ∧
      ∀ x y, E x y ↔ QuasiIsometric (f x).ker (f y).ker := by
  sorry

/-- **The relation of bounded difference** (Theorem A of M. Lupini). There is a continuous map `F`
from the product of the sets `{0, …, i}` into the space of groups with at most five marked
generators with the following properties. For all `x` and `y` the groups `F x` and `F y` are
quasi-isometric if and only if there is a natural number `D` with `|x i - y i| ≤ D` for all `i`. In
this case there is also a bi-Lipschitz bijection between `F x` and `F y`, for the word metrics of
the marked generators. (Here `i` runs through all natural numbers, and in the paper through the
numbers `i ≥ 1`. The factor for `i = 0` has one point only, so this makes no difference.) -/
theorem boundedDifference_reduction :
    ∃ F : ((i : ℕ) → Fin (i + 1)) → MarkedGroup, Continuous F ∧
      (∀ x, F x ∈ MarkedGroup.withGenerators 5) ∧
      (∀ x y, (∃ D : ℕ, ∀ i, |((x i : ℕ) : ℤ) - (y i : ℕ)| ≤ D) ↔
        QuasiIsometric (F x).ker (F y).ker) ∧
      ∀ x y, (∃ D : ℕ, ∀ i, |((x i : ℕ) : ℤ) - (y i : ℕ)| ≤ D) →
        BiLipschitzEquivalent (F x).ker (F y).ker := by
  sorry

end P0017
