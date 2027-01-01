module

public import Formalized.P0158.PairBad

/-!
# The functional `Φ` on a set of pairs

Let `G` be a finite set of pairs `(x, y)`, and let `deg x` be the number of the pairs in `G` with
the first coordinate `x`. We consider the functional `Φ` of `Formalized.P0158.Pair` for the
probability distributions on `G`, the two coordinates `X` and `Y`, and the function `deg`:

`Φ(q) = lam * H(X) - H(Y) + (1 + C) * H(Y | X) - C * E[log deg(X)]`.

* `P0158.condEntropy_snd_le`: `H(Y | X) ≤ E[log deg(X)]`.
* `P0158.PhiG_le_of_fst`: if the distribution lives on a set `E₁` in which every `x` belongs to at
  most `k` pairs, then `Φ ≤ C * log (2 * k)`, under the assumptions of the paper on the degrees.
* `P0158.PhiG_le_of_snd`: if it lives on a set `E₂` in which every `y` belongs to at most `k`
  pairs, then `Φ ≤ log k`.
* `P0158.le_PhiG_uniform`: for the uniform distribution `Φ ≥ (lam - ξ) * log m - log 2`.
-/

@[expose] public section

open Finset FiniteEntropy

namespace P0158

variable {A B : Type*} [DecidableEq A] [DecidableEq B] (G : Finset (A × B))

/-- The number of the pairs in `G` with the first coordinate `x`. -/
def deg (x : A) : ℕ := (G.filter fun g => g.1 = x).card

/-- The functional `Φ` for a distribution on the set `G` of pairs. -/
noncomputable def PhiG (lam C : ℝ) (q : G → ℝ) : ℝ :=
  Phi lam C (fun x => (deg G x : ℝ)) q (fun g : G => g.1.1) fun g : G => g.1.2

variable {G} {q : G → ℝ} {lam C : ℝ}

/-- `H(Y | X) ≤ E[log deg(X)]`. -/
theorem condEntropy_snd_le (hq : ∀ g, 0 ≤ q g) :
    condEntropy q (fun g : G => g.1.2) (fun g : G => g.1.1) ≤
      ∑ g, q g * Real.log (deg G g.1.1) := by
  refine (condEntropy_le_sum_log hq (fun x => (G.filter fun g => g.1 = x).image Prod.snd)
    fun g _ => mem_image.2 ⟨g.1, mem_filter.2 ⟨g.2, rfl⟩, rfl⟩).trans ?_
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (hq g)
  · have : g.1.2 ∈ (G.filter fun g' => g'.1 = g.1.1).image Prod.snd :=
      mem_image.2 ⟨g.1, mem_filter.2 ⟨g.2, rfl⟩, rfl⟩
    exact_mod_cast card_pos.2 ⟨_, this⟩
  · exact_mod_cast card_image_le

omit [DecidableEq A] [DecidableEq B] in
theorem entropy_swap (q : G → ℝ) :
    entropy q (fun g : G => (g.1.1, g.1.2)) = entropy q fun g : G => (g.1.2, g.1.1) :=
  entropy_congr fun g g' => by simp only [Prod.mk.injEq, and_comm]

omit [DecidableEq A] [DecidableEq B] in
/-- If the distribution lives on a set in which every `y` belongs to at most `k` pairs, then
`H(X | Y) ≤ log k`; the same with `X` and `Y` exchanged. -/
theorem condEntropy_le_log {α β : Type*} [DecidableEq α] [DecidableEq β] (hq : ∀ g, 0 ≤ q g)
    (hq1 : ∑ g, q g = 1) (U : G → α) (V : G → β) (E : Finset G) {k : ℕ}
    (hE : ∀ g, 0 < q g → g ∈ E) (hk : ∀ v, (E.filter fun g => V g = v).card ≤ k) :
    condEntropy q U V ≤ Real.log k := by
  refine (condEntropy_le_sum_log hq (fun v => (E.filter fun g => V g = v).image U)
    fun g hg => mem_image.2 ⟨g, mem_filter.2 ⟨hE g hg, rfl⟩, rfl⟩).trans ?_
  have h : ∀ g, q g * Real.log ((E.filter fun g' => V g' = V g).image U).card ≤
      q g * Real.log k := by
    intro g
    rcases (hq g).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) h0.le
      · have : U g ∈ (E.filter fun g' => V g' = V g).image U :=
          mem_image.2 ⟨g, mem_filter.2 ⟨hE g h0, rfl⟩, rfl⟩
        exact_mod_cast card_pos.2 ⟨_, this⟩
      · exact_mod_cast card_image_le.trans (hk (V g))
  refine (sum_le_sum fun g _ => h g).trans (le_of_eq ?_)
  rw [← sum_mul, hq1, one_mul]

/-- On a set in which every `y` belongs to at most `k` pairs, `Φ ≤ log k`. -/
theorem PhiG_le_of_snd (hlam1 : lam ≤ 1) (hC : 0 ≤ C) (hq : ∀ g, 0 ≤ q g) (hq1 : ∑ g, q g = 1)
    (E : Finset G) {k : ℕ} (hE : ∀ g, 0 < q g → g ∈ E)
    (hk : ∀ y, (E.filter fun g => g.1.2 = y).card ≤ k) : PhiG G lam C q ≤ Real.log k := by
  have hX := entropy_nonneg hq hq1 fun g : G => g.1.1
  have hU := condEntropy_snd_le hq
  have hXY := condEntropy_le_log hq hq1 (fun g : G => g.1.1) (fun g : G => g.1.2) E hE hk
  have hsw := entropy_swap q
  simp only [condEntropy] at hU hXY
  simp only [PhiG, Phi, condEntropy]
  have h1 : (lam - 1) * entropy q (fun g : G => g.1.1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hX
  have h2 : C * (entropy q (fun g : G => (g.1.2, g.1.1)) - entropy q (fun g : G => g.1.1) -
      ∑ g, q g * Real.log (deg G g.1.1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hC (by linarith)
  linarith

/-- On a set in which every `x` belongs to at most `k` pairs, `Φ ≤ C * log (2 * k)`, if all
degrees are at least `m ^ (1 - ξ) / 2`, at most `m` elements occur as `x`, and
`lam ≤ C * (1 - ξ)`. -/
theorem PhiG_le_of_fst {ξ m : ℝ} (hlam0 : 0 ≤ lam) (hC : 0 ≤ C) (hlamC : lam ≤ C * (1 - ξ))
    (hm : 1 ≤ m) (hX : ((univ.image fun g : G => g.1.1).card : ℝ) ≤ m)
    (hdeg : ∀ g : G, m ^ (1 - ξ) / 2 ≤ deg G g.1.1) (hq : ∀ g, 0 ≤ q g)
    (hq1 : ∑ g, q g = 1) (E : Finset G) {k : ℕ} (hE : ∀ g, 0 < q g → g ∈ E)
    (hk : ∀ x, (E.filter fun g => g.1.1 = x).card ≤ k) :
    PhiG G lam C q ≤ C * Real.log (2 * k) := by
  have hm0 : 0 < m := by linarith
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm
  -- some point has positive probability
  obtain ⟨g₀, hg₀⟩ : ∃ g, 0 < q g := by
    by_contra h
    push Not at h
    have : ∑ g, q g = 0 := sum_eq_zero fun g _ => le_antisymm (h g) (hq g)
    rw [hq1] at this
    exact one_ne_zero this
  have hk1 : 1 ≤ k := by
    have : g₀ ∈ E.filter fun g => g.1.1 = g₀.1.1 := mem_filter.2 ⟨hE g₀ hg₀, rfl⟩
    exact (Nat.succ_le_of_lt (card_pos.2 ⟨g₀, this⟩)).trans (hk g₀.1.1)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hHX : entropy q (fun g : G => g.1.1) ≤ Real.log m := by
    refine (entropy_le_log_card hq hq1 (s := univ.image fun g : G => g.1.1)
      fun g _ => mem_image_of_mem _ (mem_univ g)).trans (Real.log_le_log ?_ hX)
    exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ g₀)⟩
  have hYX := condEntropy_le_log hq hq1 (fun g : G => g.1.2) (fun g : G => g.1.1) E hE hk
  have hY := condEntropy_le_entropy hq hq1 (fun g : G => g.1.2) fun g : G => g.1.1
  have hL : (1 - ξ) * Real.log m - Real.log 2 ≤ ∑ g, q g * Real.log (deg G g.1.1) := by
    have h : ∀ g, q g * ((1 - ξ) * Real.log m - Real.log 2) ≤
        q g * Real.log (deg G g.1.1) := by
      intro g
      refine mul_le_mul_of_nonneg_left ?_ (hq g)
      rw [← Real.log_rpow hm0, ← Real.log_div (Real.rpow_pos_of_pos hm0 _).ne' two_ne_zero]
      exact Real.log_le_log (by positivity) (hdeg g)
    refine le_trans (le_of_eq ?_) (sum_le_sum fun g _ => h g)
    rw [← sum_mul, hq1, one_mul]
  have hlog2k : Real.log (2 * k) = Real.log 2 + Real.log k :=
    Real.log_mul two_ne_zero hk0.ne'
  simp only [PhiG, Phi]
  rw [hlog2k]
  have h1 := mul_le_mul_of_nonneg_left hHX hlam0
  have h2 := mul_le_mul_of_nonneg_left hYX hC
  have h3 := mul_le_mul_of_nonneg_left hL hC
  have h4 : (lam - C * (1 - ξ)) * Real.log m ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hlogm
  linarith

omit [DecidableEq B] in
/-- The number of the elements of `G`, as a subtype, with the first coordinate `x`. -/
theorem card_filter_fst (x : A) : (univ.filter fun g : G => g.1.1 = x).card = deg G x := by
  rw [deg, ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext g
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
    Subtype.exists, exists_and_left, exists_prop, and_comm]
  constructor
  · rintro ⟨a, h1, rfl, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨g, h1, rfl, h2⟩

/-- **The uniform distribution.** If `G` has at least `m ^ (2 - ξ) / 2` elements and at most `m`
elements occur as `x` and as `y`, then `Φ ≥ (lam - ξ) * log m - log 2` for the uniform
distribution on `G`. -/
theorem le_PhiG_uniform {ξ m : ℝ} (hlam1 : lam ≤ 1) (hG : G.Nonempty) (hm : 1 ≤ m)
    (hcard : m ^ (2 - ξ) / 2 ≤ G.card) (hX : ((univ.image fun g : G => g.1.1).card : ℝ) ≤ m)
    (hY : ((univ.image fun g : G => g.1.2).card : ℝ) ≤ m) :
    (lam - ξ) * Real.log m - Real.log 2 ≤ PhiG G lam C fun _ => (G.card : ℝ)⁻¹ := by
  have hm0 : 0 < m := by linarith
  have hn : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  obtain ⟨g₀, hg₀⟩ := hG
  let u : G → ℝ := fun _ => (G.card : ℝ)⁻¹
  have hu : ∀ g, 0 ≤ u g := fun _ => by positivity
  have hu1 : ∑ g, u g = 1 := by
    simp only [u, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  -- the entropy of the pair
  have hpair : entropy u (fun g : G => (g.1.2, g.1.1)) = Real.log G.card := by
    have hpmf : ∀ g : G, pmf u (fun g : G => (g.1.2, g.1.1)) (g.1.2, g.1.1) = (G.card : ℝ)⁻¹ := by
      intro g
      have hc : (univ.filter fun ω : G => (ω.1.2, ω.1.1) = (g.1.2, g.1.1)).card = 1 := by
        refine card_eq_one.2 ⟨g, Finset.ext fun ω => ?_⟩
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
        exact ⟨fun h => Subtype.ext (Prod.ext h.2 h.1), fun h => h ▸ ⟨rfl, rfl⟩⟩
      simp only [pmf, u, sum_const, nsmul_eq_mul]
      convert one_mul ((G.card : ℝ)⁻¹) using 2
      rw [Nat.cast_eq_one]
      convert hc
    simp only [entropy, hpmf, Real.log_inv, neg_neg]
    rw [← sum_mul, hu1, one_mul]
  -- the entropy of the first coordinate
  have hfst : entropy u (fun g : G => g.1.1) =
      Real.log G.card - ∑ g, u g * Real.log (deg G g.1.1) := by
    have hpmf : ∀ x, pmf u (fun g : G => g.1.1) x = deg G x * (G.card : ℝ)⁻¹ := by
      intro x
      simp only [pmf, u, sum_const, nsmul_eq_mul]
      congr 1
      rw [Nat.cast_inj]
      convert card_filter_fst (G := G) x
    have hdeg : ∀ g : G, (0 : ℝ) < deg G g.1.1 := fun g => by
      have : g.1 ∈ G.filter fun g' => g'.1 = g.1.1 := mem_filter.2 ⟨g.2, rfl⟩
      exact_mod_cast card_pos.2 ⟨_, this⟩
    simp only [entropy, hpmf]
    rw [← mul_one (Real.log G.card), ← hu1, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [Real.log_mul (hdeg g).ne' (inv_ne_zero hn.ne'), Real.log_inv]
    ring
  have hHX : entropy u (fun g : G => g.1.1) ≤ Real.log m := by
    refine (entropy_le_log_card hu hu1 (s := univ.image fun g : G => g.1.1)
      fun g _ => mem_image_of_mem _ (mem_univ g)).trans (Real.log_le_log ?_ hX)
    exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ (⟨g₀, hg₀⟩ : G))⟩
  have hHY : entropy u (fun g : G => g.1.2) ≤ Real.log m := by
    refine (entropy_le_log_card hu hu1 (s := univ.image fun g : G => g.1.2)
      fun g _ => mem_image_of_mem _ (mem_univ g)).trans (Real.log_le_log ?_ hY)
    exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ (⟨g₀, hg₀⟩ : G))⟩
  have hlogG : (2 - ξ) * Real.log m - Real.log 2 ≤ Real.log G.card := by
    rw [← Real.log_rpow hm0, ← Real.log_div (Real.rpow_pos_of_pos hm0 _).ne' two_ne_zero]
    exact Real.log_le_log (by positivity) hcard
  have h1 : (1 - lam) * entropy u (fun g : G => g.1.1) ≤ (1 - lam) * Real.log m :=
    mul_le_mul_of_nonneg_left hHX (by linarith)
  show _ ≤ Phi lam C (fun x => (deg G x : ℝ)) u (fun g : G => g.1.1) fun g : G => g.1.2
  have h2 : C * entropy u (fun g : G => g.1.1) =
      C * Real.log G.card - C * ∑ g, u g * Real.log (deg G g.1.1) := by
    rw [hfst]
    ring
  simp only [Phi, condEntropy, hpair]
  linarith

end P0158
