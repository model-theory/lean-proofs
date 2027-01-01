module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# The `K_k`-free EPPA numbers of graphs are superexponential but not doubly exponential

All graphs here are finite, and all subgraphs are induced. An *EPPA witness* for a graph `G` is a
graph `H` that contains `G` as a subgraph, such that every isomorphism between two subgraphs of `G`
extends to an automorphism of `H`. (EPPA stands for the extension property for partial
automorphisms.) A graph is *`K_k`-free* if it does not contain `k` pairwise adjacent vertices.

**The question.** D. Bradley-Williams, P. J. Cameron, J. Hubička and M. Konečný, *EPPA numbers of
graphs*, J. Combin. Theory Ser. B 170 (2025), arXiv:2311.07995v3, pose Problem 4.21: *Prove upper-
and lower- bounds on the size of `K_k`-free EPPA-witnesses for `K_k`-free graphs.*

Let `e_k(G)` be the least number of vertices of a `K_k`-free EPPA witness for the graph `G`, and let
`E_k(n)` be the maximum of `e_k(G)` over all `K_k`-free graphs `G` with `n` vertices.

**What was known.** E. Hrushovski proved in 1992 that every graph has an EPPA witness. B. Herwig
proved for `k = 3` in 1995, and for all `k ≥ 3` in 1998, that every `K_k`-free graph has an EPPA
witness that is `K_k`-free as well. By Section 4.4 of the paper on EPPA numbers, `E_k(n)` is at
least of the order of `2 ^ n / √n`, and at most `2 ^ (2 ^ (C * k * n))` for a constant `C`. The
upper bound comes from a construction that goes back to I. Hodkinson and M. Otto. If the witness
need not be `K_k`-free, then `n * 2 ^ (n - 1)` vertices are always enough (D. M. Evans, J. Hubička,
M. Konečný and J. Nešetřil).

**Why it matters.** Such witnesses are a tool for the automorphism groups of countable structures.
W. Hodges, I. Hodkinson, D. Lascar and S. Shelah used Hrushovski's theorem to prove the small index
property for the random graph, and Herwig's theorem gives it for the generic countable `K_k`-free
graph. A class of finite structures *has EPPA* if each of its members has a witness in the class.
M. Sabok asked whether there is a class with EPPA in which some members need witnesses of
superexponential size (M. Konečný, *Model theory and extremal combinatorics*, thesis, Prague 2023,
Question 2.0.9). The paper on EPPA numbers has an example, the 3-uniform hypergraphs (Observation
4.24). In Section 4.4 it has a stronger form of the question: is there a class in which, for every
`d`, some members with `n` points need witnesses with more than `2 ^ (n ^ d)` points? The
`K_k`-free graphs are named there as a candidate.

**The answer.** Both bounds are improved, and a gap between them remains. For every fixed `k ≥ 3`,
the number `E_k(n)` grows faster than `c ^ n` for every `c`, but it is at most
`2 ^ (C * n ^ (k - 1))` for a constant `C`. So the `K_k`-free graphs are another example for the
question of Sabok, but not for its stronger form.

* `P0081.eppaNumber_isLeast`: every `K_k`-free graph `G` has a `K_k`-free EPPA witness (this is
  Herwig's theorem), and `e_k(G)` is the least number of vertices of such a witness.
* `P0081.E_isGreatest`: `E_k(n)` is the greatest one of the numbers `e_k(G)`.
* `P0081.E_le_two_pow_mul_pow` and `P0081.E_le_choose_pow`: two explicit upper bounds for `E_k(n)`.
* `P0081.exists_E_le_two_pow`: for fixed `k` there is a constant `C` such that
  `E_k(n) ≤ 2 ^ (C * n ^ (k - 1))` for all `n`.
* `P0081.one_div_exp_le_liminf`: the lower limit of `(log log n) * E_k(n) ^ (1 / n) / n` for `n → ∞`
  is at least `1 / e`.
* `P0081.eventually_pow_le_E`: the same bound without a lower limit. If `0 < c < 1 / e`, then
  `E_k(n) ≥ (c * n / log log n) ^ n` for all sufficiently large `n`.
* `P0081.tendsto_E_div_pow_atTop`: `E_k(n) / c ^ n` tends to infinity for every `c > 0`.

## Conventions

* `G : SimpleGraph V` is an undirected graph without loops and without multiple edges, and `V` is
  the set of its vertices. `Fin n` is the set `{0, …, n - 1}`. So `G : SimpleGraph (Fin n)` is a
  graph with `n` vertices. Every graph with `n` vertices is isomorphic to such a graph.
* `G.CliqueFree k` says that `G` is `K_k`-free.
* If `A` is a set of vertices of `G`, then `G.induce A` is the subgraph of `G` with the vertices
  `A`. The elements of `G ≃g H` are the isomorphisms from `G` to `H`. So the elements of `H ≃g H`
  are the automorphisms of `H`. The elements of `G ↪g H` are the isomorphisms from `G` onto a
  subgraph of `H`.
* `sInf S` is the infimum and `sSup S` is the supremum of a set `S` of natural numbers. In Lean the
  infimum of the empty set is `0`, and so is the supremum of an unbounded set. The first two
  theorems say that this does not play a role here: the infimum in the definition of `e_k(G)` is a
  minimum, and the supremum in the definition of `E_k(n)` is a maximum. `IsLeast S a` says that `a`
  is the least element of `S`, and `IsGreatest S a` says that `a` is the greatest element of `S`.
* `a.choose b` is the binomial coefficient, the number of subsets with `b` elements of a set with
  `a` elements. It is `0` if `a < b`.
* For natural numbers, Lean has `0 - 1 = 0`. This plays no role either, because for `n = 0` both
  sides of the first upper bound are `0`.
* `Real.exp 1` is the number `e`, and `Real.log` is the logarithm to the base `e`. `ℝ` is the set of
  the real numbers, and `EReal` is this set together with `-∞` and `∞`. `(E k n : ℝ)` is the natural
  number `E k n`, considered as a real number.
* `atTop` stands for `n → ∞`. So `liminf f atTop` is the lower limit of `f n` for `n → ∞`, the
  condition `∀ᶠ n in atTop, …` means "for all sufficiently large `n`", and `Tendsto f atTop atTop`
  says that `f n` tends to infinity for `n → ∞`. For small `n`, the terms `log log n` and `1 / n`
  may have no meaning, and Lean gives them some value. This plays no role for the limits.
* The line `variable` below says that `V` and `W` stand for arbitrary sets (`V'` is not used). In
  the theorems all sets of vertices are finite.
-/

@[expose] public section

open Filter

namespace P0081

variable {V V' W : Type*}

/-! ### EPPA witnesses and their sizes -/

/-- The graph `H`, into which the graph `G` is embedded by `f`, is an **EPPA witness** for `G`:
every isomorphism `p` between two subgraphs of `G` extends to an automorphism `θ` of `H`. (D.
Bradley-Williams, P. J. Cameron, J. Hubička and M. Konečný, *EPPA numbers of graphs*, Section 1.
There `G` is a subgraph of `H`. Here `f` is an isomorphism from `G` onto a subgraph of `H`.) -/
def IsWitness (G : SimpleGraph V) (H : SimpleGraph W) (f : G ↪g H) : Prop :=
  ∀ (A B : Set V) (p : G.induce A ≃g G.induce B), ∃ θ : H ≃g H, ∀ a : A, θ (f a) = f (p a)

/-- The graph `G` has an EPPA witness with `m` vertices that is `K_k`-free. (*EPPA numbers of
graphs*, Section 4.4.) -/
def HasWitness (k : ℕ) (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (H : SimpleGraph (Fin m)) (f : G ↪g H), H.CliqueFree k ∧ IsWitness G H f

/-- The **`K_k`-free EPPA number** `e_k(G)`: the least number of vertices of a `K_k`-free EPPA
witness for `G`. (*EPPA numbers of graphs*, Sections 1 and 4.4. Section 1 defines the EPPA number of
a graph by arbitrary witnesses, and Section 4.4 is about those that are `K_k`-free.) -/
noncomputable def eppaNumber (k : ℕ) (G : SimpleGraph V) : ℕ := sInf {m | HasWitness k G m}

/-- The number `E_k(n)`: the maximum of `e_k(G)` over all `K_k`-free graphs `G` with `n` vertices.
(*EPPA numbers of graphs*, Section 1, has the same definition for arbitrary witnesses and all graphs
with `n` vertices.) -/
noncomputable def E (k n : ℕ) : ℕ :=
  sSup {m | ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ eppaNumber k G = m}

/-! ### The numbers are well defined -/

/-- **Herwig's theorem.** Let `k ≥ 3`. Every `K_k`-free graph `G` has a `K_k`-free EPPA witness, and
`e_k(G)` is the least number of vertices of such a witness. -/
theorem eppaNumber_isLeast {k n : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree k) :
    IsLeast {m | HasWitness k G m} (eppaNumber k G) := by
  sorry

/-- Let `k ≥ 3`. Among the numbers `e_k(G)` for the `K_k`-free graphs `G` with `n` vertices there is
a greatest one, and this is `E_k(n)`. (There are only finitely many graphs with the vertices
`0, …, n - 1`. So the theorem only says that the definition of `E_k(n)` has the right meaning.) -/
theorem E_isGreatest {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    IsGreatest {m | ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ eppaNumber k G = m} (E k n) := by
  sorry

/-! ### Upper bounds -/

/-- **The first upper bound.** Let `k ≥ 3`. For all `n`, the number `E_k(n)` is at most
`n * 2 ^ (n - 1) * (k - 1) ^ (2 ^ binom(k - 1, 2) * binom(n - 1, k - 1))`, where `binom(a, b)` is
the binomial coefficient. For triangle-free graphs, that is, for `k = 3`, this is
`n * 2 ^ ((n - 1) ^ 2)`. -/
theorem E_le_two_pow_mul_pow {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    E k n ≤ n * 2 ^ (n - 1) * (k - 1) ^ (2 ^ (k - 1).choose 2 * (n - 1).choose (k - 1)) := by
  sorry

/-- **The second upper bound.** Let `k ≥ 3`. For all `n ≥ k`, the number `E_k(n)` is at most
`n * binom(k * (k - 1) - 1, k - 1) ^ binom(n - 1, k - 1)`, where `binom(a, b)` is the binomial
coefficient. For `k ≥ 4` this is smaller than the first bound. For `k = 3` and `n ≥ 4` it is
larger. -/
theorem E_le_choose_pow {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    E k n ≤ n * ((k * (k - 1) - 1).choose (k - 1)) ^ (n - 1).choose (k - 1) := by
  sorry

/-- **`E_k(n)` is not doubly exponential.** Let `k ≥ 3`. There is a constant `C`, which depends on
`k`, such that `E_k(n) ≤ 2 ^ (C * n ^ (k - 1))` for all `n`. This follows from the first upper
bound. -/
theorem exists_E_le_two_pow {k : ℕ} (hk : 3 ≤ k) :
    ∃ C : ℕ, ∀ n, E k n ≤ 2 ^ (C * n ^ (k - 1)) := by
  sorry

/-! ### Lower bounds -/

/-- **The lower bound.** Let `k ≥ 3`. The lower limit of `(log log n) * E_k(n) ^ (1 / n) / n` for
`n → ∞` is at least `1 / e`. It is taken in the extended real numbers, because it is not known to be
finite. -/
theorem one_div_exp_le_liminf {k : ℕ} (hk : 3 ≤ k) :
    ((1 / Real.exp 1 : ℝ) : EReal) ≤ liminf (fun n : ℕ =>
      ((Real.log (Real.log n) * (E k n : ℝ) ^ (1 / (n : ℝ)) / n : ℝ) : EReal)) atTop := by
  sorry

/-- **The lower bound without a lower limit.** Let `k ≥ 3` and `0 < c < 1 / e`. Then
`E_k(n) ≥ (c * n / log log n) ^ n` for all sufficiently large `n`. -/
theorem eventually_pow_le_E {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc₀ : 0 < c) (hc : c < 1 / Real.exp 1) :
    ∀ᶠ n : ℕ in atTop, (c * n / Real.log (Real.log n)) ^ n ≤ (E k n : ℝ) := by
  sorry

/-- **`E_k(n)` is superexponential.** Let `k ≥ 3`. For every `c > 0` the quotient `E_k(n) / c ^ n`
tends to infinity for `n → ∞`. This follows from the lower bound. -/
theorem tendsto_E_div_pow_atTop {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (E k n : ℝ) / c ^ n) atTop atTop := by
  sorry

end P0081
