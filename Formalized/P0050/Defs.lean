module

public import Formalized.Common.DpRank
public import Mathlib.ModelTheory.Graph

/-!
# P0050: the interfaces between the parts of the proof

The counterexample is the theory of a graph `M`, a disjoint union of finite graphs. This file
contains the formula for the edge relation and the properties by which the parts of the proof are
connected.

* `P0050.edge`: the formula `E(x; y)`.
* `P0050.IsFamily`: the properties of the graph `M` that are used in the proof that its theory is
  dp-minimal. The pieces have a large degree and no short cycles.
* `P0050.HasNoLinearBound`: the number of the sets `N(x) ∩ B`, where `N(x)` is the set of neighbours
  of the vertex `x`, is not bounded by a constant times the size of the finite set `B`.
* `P0050.HasGrid`: a finite part of a pattern that contradicts dp-minimality.

The general definitions of VC-density, dp-rank and dp-minimality are in
`Formalized.Common.VCMinimal` and `Formalized.Common.DpRank`.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

namespace P0050

/-- The formula `E(x; y)`, which says that the vertices `x` and `y` are adjacent. -/
def edge : Language.graph.Formula (Fin 1 ⊕ Fin 1) := adj.formula₂ (.var (.inl 0)) (.var (.inr 0))

/-- The properties of the graph `G` that are used in the model-theoretic half of the proof. The
graph is a disjoint union of finite graphs, one for each natural number `d`, and `idx x` is the
number `d` of the piece that contains the vertex `x`. In the piece with the number `d` every vertex
has at least `d` neighbours, and there is no cycle of length at most `d`. -/
structure IsFamily {M : Type*} (G : SimpleGraph M) (idx : M → ℕ) : Prop where
  /-- Adjacent vertices have the same index. -/
  idx_eq : ∀ {x y : M}, G.Adj x y → idx x = idx y
  /-- For every `d` there are only finitely many vertices of index `d`. -/
  finite_idx : ∀ d, {x | idx x = d}.Finite
  /-- For every `d` there is a vertex of index `d`. -/
  exists_idx : ∀ d, ∃ x, idx x = d
  /-- A vertex of index `d` has at least `d` neighbours. -/
  exists_adj : ∀ (y : M) (F : Finset M), F.card < idx y → ∃ x, G.Adj y x ∧ x ∉ F
  /-- A walk of length `l` with `1 ≤ l ≤ d` in the piece with index `d` that never turns back at
  once is not closed. -/
  ne_of_walk : ∀ (x : ℕ → M) (l : ℕ), 1 ≤ l → l ≤ idx (x 0) → (∀ i < l, G.Adj (x i) (x (i + 1))) →
    (∀ i, i + 2 ≤ l → x i ≠ x (i + 2)) → x l ≠ x 0

/-- There is no linear bound on the number of the traces of neighbourhoods on finite sets: for every
`K` there is a finite nonempty set `B` of vertices such that there are more than `K * |B|` different
sets of the form `N(x) ∩ B`, where `N(x)` is the set of neighbours of the vertex `x`. -/
def HasNoLinearBound {M : Type*} (G : SimpleGraph M) : Prop :=
  ∀ K : ℕ, ∃ B : Finset M, B.Nonempty ∧
    K * B.card < (Set.range fun x : M => {b : M | b ∈ B ∧ G.Adj x b}).ncard

/-- In the structure `M` there is a pattern of the formulas `φ(x; y)` and `ψ(x; z)` with `N` rows
and `N` columns: there are tuples `bᵢ` and `cⱼ` and elements `aᵢⱼ` for `i, j < N` such that `aᵢⱼ`
satisfies `φ(x; bₖ)` exactly for `k = i` and `ψ(x; cₗ)` exactly for `l = j`. -/
def HasGrid {L : Language.{u, v}} (M : Type w) [L.Structure M] {m₀ m₁ : ℕ}
    (φ : L.Formula (Fin 1 ⊕ Fin m₀)) (ψ : L.Formula (Fin 1 ⊕ Fin m₁)) (N : ℕ) : Prop :=
  ∃ (b : Fin N → Fin m₀ → M) (c : Fin N → Fin m₁ → M) (a : Fin N → Fin N → M), ∀ i j,
    (∀ k, a i j ∈ φ.unarySet (b k) ↔ k = i) ∧ ∀ l, a i j ∈ ψ.unarySet (c l) ↔ l = j

end P0050
