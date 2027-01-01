module

public import Formalized.P0081.Colour
public import Formalized.P0081.Lower
public import Formalized.P0081.Sets
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# P0081: sizes of EPPA witnesses for `K_k`-free graphs

Fix `k ≥ 3`. An *EPPA witness* for a finite `K_k`-free graph `G` is a finite `K_k`-free graph `H`
that contains `G` as an induced subgraph, such that every isomorphism between two induced subgraphs
of `G` extends to an automorphism of `H`. B. Herwig proved that there always is one, for `k = 3` in
*Extending partial isomorphisms on finite structures*, Combinatorica 15 (1995), 365–371, and for all
`k ≥ 3` in *Extending partial isomorphisms for the small index property of many ω-categorical
structures*, Israel J. Math. 107 (1998), 93–123. Let `e_k(G)` be the least number of vertices of an
EPPA witness for `G`, and let `E_k(n)` be the maximum of `e_k(G)` over all `K_k`-free graphs `G`
with `n` vertices.

D. Bradley-Williams, P. J. Cameron, J. Hubička and M. Konečný ask for upper and lower bounds on the
size of these witnesses (*EPPA numbers of graphs*, J. Combin. Theory Ser. B 170 (2025), 203–224,
Problem 4.21). The bounds that were known are in Section 4.4 of their paper. They are
`E_k(n) = Ω(2^n / √n)` and `E_k(n) ≤ 2^(2^(O(k n)))`, and the upper bound comes from a construction
that goes back to I. Hodkinson and M. Otto (*Finite conformal hypergraph covers and Gaifman cliques
in finite structures*, Bull. Symb. Log. 9 (2003), 387–405).

Here we prove the following bounds, which improve both of them. We write `C(a, b)` for the binomial
coefficient, in Lean `a.choose b`, and `log` for the natural logarithm, whose base is `e`.

* `E_k(n) ≤ n * 2^(n-1) * (k-1)^(2^(C(k-1, 2)) * C(n-1, k-1))` for all `n`. For `k = 3` this is
  `n * 2^((n-1)^2)`.
* `E_k(n) ≤ n * C(k(k-1) - 1, k-1)^(C(n-1, k-1))` for all `n ≥ k`.
* The lower limit of `(log log n) * E_k(n)^(1/n) / n` for `n → ∞` is at least `1 / e`. So for every
  `c` with `0 < c < 1 / e` and all sufficiently large `n` we have `E_k(n) ≥ (c n / log log n)^n`. In
  particular, `E_k(n)` grows faster than `c^n` for every `c`.

There are two upper bounds because the second one is smaller for `k ≥ 4`, but the first one is
smaller for `k = 3` and `n ≥ 4`. For fixed `k`, both are of the form `2^(O(n^(k-1)))`. A gap between
the bounds remains. They show that `log E_k(n)` is at least `(1 - o(1)) n log n` and at most
`O(n^(k-1))`, but its order of growth is not known, not even for `k = 3`. (The remarks in this
paragraph are not formalized.)

## The notions in Lean

A graph with `n` vertices is a `SimpleGraph (Fin n)`, and `G.CliqueFree k` means that `G` contains
no complete graph on `k` vertices. The other definitions are in `Formalized.P0081.Defs`.

* `P0081.IsWitness G H f`: the graph `G` is embedded into `H` as an induced subgraph by
  `f : G ↪g H`, and every isomorphism `G.induce A ≃g G.induce B` with sets `A` and `B` of vertices
  of `G` extends to an automorphism of `H`.
* `P0081.HasWitness k G m`: the graph `G` has an EPPA witness with `m` vertices that is `K_k`-free.
* `P0081.eppaNumber k G` is the number `e_k(G)`, the infimum of the set of all `m` with
  `P0081.HasWitness k G m`.
* `P0081.E k n` is the number `E_k(n)`, the supremum of the set of the numbers
  `P0081.eppaNumber k G` for the `K_k`-free graphs `G` with `n` vertices.

In Lean, the infimum of the empty set of natural numbers is `0`, and so is the supremum of an
unbounded set. Therefore the first two statements of `P0081.main` say that the infimum is a minimum
and that the supremum is a maximum.

## Main results

* `P0081.main`: the numbers `e_k(G)` and `E_k(n)` are a minimum and a maximum, and the three bounds
  hold.
* `P0081.hasWitness_eppaNumber_of_cliqueFree`, `P0081.isGreatest_E`, `P0081.E_le_colour`,
  `P0081.E_le_sets`, `P0081.le_liminf`: the single statements.
* `P0081.E_three_le`: the first upper bound for `k = 3`.
* `P0081.eventually_le_E`: the lower bound without a lower limit, that is,
  `E_k(n) ≥ (c n / log log n)^n` for `0 < c < 1 / e` and all sufficiently large `n`.
* `P0081.tendsto_E_div_pow`: the quotient `E_k(n) / c^n` tends to infinity for every `c > 0`.

## The proof

The proof follows the paper on P0081, *The `K_k`-free EPPA numbers of graphs are superexponential
but not doubly exponential*. It is divided into the following files, where the differences from the
paper are described.

* `Formalized.P0081.Defs`: the definitions.
* `Formalized.P0081.Blowup`, `Formalized.P0081.Colour`: the first upper bound. A vertex of the
  witness is a vertex of a known graph with a colour for every pattern that it fits.
* `Formalized.P0081.Sets`: the second upper bound. A vertex of the witness is given by a vertex of
  `G` and a system of finite sets.
* `Formalized.P0081.LowerCombinatorics`: the graph for the lower bound, and an inequality for the
  numbers of those vertices of a witness that have given neighbours in an independent set.
* `Formalized.P0081.Lower`: the estimates that give the lower bound.
-/

@[expose] public section

open Filter

namespace P0081

variable {k : ℕ}

/-- Every `K_k`-free graph `G` with `n` vertices has a `K_k`-free EPPA witness (this is Herwig's
theorem), and `e_k(G)` is the number of vertices of such a witness. -/
theorem hasWitness_eppaNumber_of_cliqueFree (hk : 3 ≤ k) {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree k) : HasWitness k G (eppaNumber k G) :=
  hasWitness_eppaNumber ⟨_, hasWitness_colour (by omega) G hG⟩

/-- The first upper bound, for all `n`. -/
theorem E_le_colour (hk : 3 ≤ k) (n : ℕ) :
    E k n ≤ n * 2 ^ (n - 1) * (k - 1) ^ (2 ^ (k - 1).choose 2 * (n - 1).choose (k - 1)) :=
  E_le fun G hG => ⟨_, le_rfl, hasWitness_colour (by omega) G hG⟩

/-- The second upper bound, for all `n ≥ k`. -/
theorem E_le_sets (hk : 3 ≤ k) {n : ℕ} (hn : k ≤ n) :
    E k n ≤ n * ((k * (k - 1) - 1).choose (k - 1)) ^ (n - 1).choose (k - 1) :=
  E_le fun G hG => ⟨_, le_rfl, hasWitness_sets (by omega) hn G hG⟩

/-- For triangle-free graphs, the first upper bound is `n * 2 ^ ((n - 1) ^ 2)`. -/
theorem E_three_le (n : ℕ) : E 3 n ≤ n * 2 ^ ((n - 1) ^ 2) := by
  refine (E_le_colour le_rfl n).trans_eq ?_
  have h (m : ℕ) : m + 2 * m.choose 2 = m ^ 2 := by
    cases m with
    | zero => rfl
    | succ m =>
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
        Nat.add_sub_cancel]
      ring
  norm_num [Nat.choose_self]
  rw [mul_assoc, ← pow_add, h]

/-- The lower bound: for every `c` with `0 < c < 1 / e` and all sufficiently large `n`, the number
`E_k(n)` is at least `(c n / log log n) ^ n`. -/
theorem eventually_le_E (hk : 3 ≤ k) {c : ℝ} (hc₀ : 0 < c) (hc : c < 1 / Real.exp 1) :
    ∀ᶠ n : ℕ in atTop, (c * n / Real.log (Real.log n)) ^ n ≤ (E k n : ℝ) := by
  filter_upwards [lower_bound hk hc₀ hc] with n ⟨G, hG, h⟩
  exact (h _ (hasWitness_eppaNumber_of_cliqueFree hk G hG)).trans
    (Nat.cast_le.2 (eppaNumber_le_E hG))

/-- The number `E_k(n)` grows faster than `c ^ n` for every `c`: the quotient `E_k(n) / c ^ n` tends
to infinity for every `c > 0`. -/
theorem tendsto_E_div_pow (hk : 3 ≤ k) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (E k n : ℝ) / c ^ n) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he : 1 / (2 * Real.exp 1) < 1 / Real.exp 1 :=
    one_div_lt_one_div_of_lt (Real.exp_pos 1) (by linarith [Real.exp_pos 1])
  -- it suffices to show that `E_k(n) ≥ (2 c) ^ n` for large `n`
  refine tendsto_atTop_mono' _ ?_ (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  filter_upwards [eventually_le_E hk (by positivity) he, hlog.eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.bound
      (by positivity : 0 < 1 / (2 * Real.exp 1) / (2 * c)))] with n h₁ h₂ h₃
  rw [le_div_iff₀ (by positivity), ← mul_pow]
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ n) h₁
  have h₄ : Real.log (Real.log n) ≤ Real.log n := Real.log_le_self (by linarith)
  have h₅ := (Real.le_norm_self _).trans h₃
  rw [id_eq, Real.norm_of_nonneg n.cast_nonneg, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at h₅
  rw [le_div_iff₀ (Real.log_pos h₂), mul_comm]
  exact (by gcongr : Real.log (Real.log n) * (2 * c) ≤ Real.log n * (2 * c)).trans h₅

/-- The lower bound as a lower limit in the extended real numbers. -/
theorem le_liminf (hk : 3 ≤ k) :
    ((1 / Real.exp 1 : ℝ) : EReal) ≤ liminf (fun n : ℕ =>
      ((Real.log (Real.log n) * (E k n : ℝ) ^ (1 / (n : ℝ)) / n : ℝ) : EReal)) atTop := by
  refine le_of_forall_lt fun y hy => ?_
  obtain ⟨z, hyz, hz⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  have hz' : z < 1 / Real.exp 1 := EReal.coe_lt_coe_iff.1 hz
  obtain ⟨c, hc₀, hzc, hc⟩ : ∃ c : ℝ, 0 < c ∧ z ≤ c ∧ c < 1 / Real.exp 1 :=
    ⟨max z (1 / Real.exp 1 / 2), lt_max_of_lt_right (by positivity), le_max_left _ _,
      max_lt hz' (half_lt_self (by positivity))⟩
  refine hyz.trans_le ((EReal.coe_le_coe_iff.2 hzc).trans ?_)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have hlog : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_le_E hk hc₀ hc, hlog.eventually_gt_atTop 0, eventually_gt_atTop 0]
    with n hn hl hn₀
  rw [EReal.coe_le_coe_iff]
  have hn₁ : (0 : ℝ) < n := Nat.cast_pos.2 hn₀
  have h₁ : c * n / Real.log (Real.log n) ≤ (E k n : ℝ) ^ (1 / (n : ℝ)) := by
    have h := Real.rpow_le_rpow (by positivity) hn (by positivity : 0 ≤ 1 / (n : ℝ))
    rwa [one_div, Real.pow_rpow_inv_natCast (by positivity) hn₀.ne', ← one_div] at h
  rw [le_div_iff₀ hn₁]
  rwa [div_le_iff₀ hl, mul_comm _ (Real.log _)] at h₁

/-- **An answer to Problem 4.21** of Bradley-Williams, Cameron, Hubička and Konečný: improved upper
and lower bounds for the numbers `E_k(n)`, where `k ≥ 3`.

1. Every `K_k`-free graph `G` has a `K_k`-free EPPA witness with `e_k(G)` vertices. So the number
   `e_k(G)`, which is defined as an infimum, is a minimum.
2. The number `E_k(n)`, which is defined as a supremum, is a maximum: it is the greatest one of the
   numbers `e_k(G)` for the `K_k`-free graphs `G` with `n` vertices.
3. The first upper bound. For `k = 3` it is `n * 2 ^ ((n - 1) ^ 2)`; see `P0081.E_three_le`.
4. The second upper bound. For `k ≥ 4` it is smaller than the first one.
5. The lower bound. The lower limit is taken in the extended real numbers, because it may be
   infinite. For the same bound without a lower limit see `P0081.eventually_le_E`. -/
theorem main (hk : 3 ≤ k) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree k → HasWitness k G (eppaNumber k G)) ∧
    (∀ n, IsGreatest {m | ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ eppaNumber k G = m} (E k n)) ∧
    (∀ n, E k n ≤ n * 2 ^ (n - 1) * (k - 1) ^ (2 ^ (k - 1).choose 2 * (n - 1).choose (k - 1))) ∧
    (∀ n, k ≤ n → E k n ≤ n * ((k * (k - 1) - 1).choose (k - 1)) ^ (n - 1).choose (k - 1)) ∧
    ((1 / Real.exp 1 : ℝ) : EReal) ≤ liminf (fun n : ℕ =>
      ((Real.log (Real.log n) * (E k n : ℝ) ^ (1 / (n : ℝ)) / n : ℝ) : EReal)) atTop :=
  ⟨fun _ G hG => hasWitness_eppaNumber_of_cliqueFree hk G hG, isGreatest_E (by omega),
    E_le_colour hk, fun _ hn => E_le_sets hk hn, le_liminf hk⟩

end P0081
