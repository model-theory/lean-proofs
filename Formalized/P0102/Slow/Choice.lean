module

public import Formalized.P0102.Slow.Tuple
public import Formalized.P0102.PropertyU.Reembed.Choice
public import Formalized.P0102.V4.Defect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The choice of the degree for defects of slow growth

* `P0102.Slow.exists_admissible`: if the defects of `K` have slow growth, then for every tuple `a`
  there are numbers `c_n = o(n ^ (d + 1))` such that the defect in the rank `r_n = dim W_n` is at
  most `c_n` for infinitely many `n`. (In the paper these are the admissible `n`; see the proof
  of Lemma 5.7.)
* `P0102.Slow.exists_degree`: the choice of the degree `n` for the re-embedding lemma, among
  infinitely many given degrees, if the lower bound for the arithmetic Hilbert function holds for
  all large degrees.
-/

@[expose] public noncomputable section

open Filter Topology

universe w

namespace P0102.Slow

section Admissible

variable {e : ℝ} {K : Type w} {F : Type*} [Field K] [Field F] [Algebra K F] {H : GVFHeight e K}
  {ι : Type*} [Finite ι]

/-- If the defects of `K` have slow growth, then the defects in the ranks `dim W_n` of a tuple are
at most `c_n` for infinitely many `n`, with numbers `c_n = o(n ^ (d + 1))`. -/
theorem exists_admissible (hslow : H.SlowGrowth) (hF : Algebra.trdeg K F < Cardinal.aleph0)
    {a : ι → F} {i : ι} (hi : a i ≠ 0) :
    ∃ c : ℕ → ℝ, Tendsto (fun n : ℕ => c n / (n : ℝ) ^ (dimF K F + 1)) atTop (𝓝 0) ∧
      ∃ᶠ n : ℕ in atTop, H.DefectLE (secRank K a n) (c n) := by
  obtain ⟨C, hC⟩ := exists_secRank_le hF a
  set d := dimF K F with hd
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'0 : 0 ≤ C' := zero_le_one.trans hC'1
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 1 / (2 * (d : ℝ) + 2) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκdef, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hdκ : (d : ℝ) * κ ≤ 1 / 2 := by
    rw [hκdef, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  let c : ℕ → ℝ := fun n => C' ^ 2 * ((n : ℝ) + 2) ^ ((d : ℝ) + 1 / 2)
  -- the bound that comes from a rank `t < dim W_{n + 1}`
  have hbound (n : ℕ) : (C' * ((n : ℝ) + 2) ^ d) ^ (1 + κ) ≤ c n := by
    have hx1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hx0 : (0 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    rw [Real.mul_rpow hC'0 (pow_nonneg hx0 d)]
    have h1 : C' ^ (1 + κ) ≤ C' ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hC'1 (by linarith)
    have h2 : (((n : ℝ) + 2) ^ d) ^ (1 + κ) ≤ ((n : ℝ) + 2) ^ ((d : ℝ) + 1 / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
    exact mul_le_mul h1 h2 (Real.rpow_nonneg (pow_nonneg hx0 d) _) (by positivity)
  refine ⟨c, ?_, ?_⟩
  · -- `c_n / n ^ (d + 1) → 0`
    have h1 : Tendsto (fun n : ℕ => C' ^ 2 * (2 : ℝ) ^ ((d : ℝ) + 1 / 2) *
        (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 (C' ^ 2 * (2 : ℝ) ^ ((d : ℝ) + 1 / 2) * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul _
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · exact Eventually.of_forall fun n => div_nonneg
        (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)) (by positivity)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have h2 : ((n : ℝ) + 2) ^ ((d : ℝ) + 1 / 2) ≤
          (2 : ℝ) ^ ((d : ℝ) + 1 / 2) * (n : ℝ) ^ ((d : ℝ) + 1 / 2) := by
        rw [← Real.mul_rpow (by norm_num) hn0.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
      have h3 : (n : ℝ) ^ (d + 1) = (n : ℝ) ^ ((d : ℝ) + 1 / 2) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hn0, ← Real.rpow_natCast]
        congr 1
        push_cast
        ring
      have h4 : (0 : ℝ) < (n : ℝ) ^ ((d : ℝ) + 1 / 2) := Real.rpow_pos_of_pos hn0 _
      have h5 : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn0 _
      rw [div_le_iff₀ (by positivity), h3, Real.rpow_neg hn0.le]
      calc c n ≤ C' ^ 2 * ((2 : ℝ) ^ ((d : ℝ) + 1 / 2) * (n : ℝ) ^ ((d : ℝ) + 1 / 2)) := by
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by
            field_simp
  · -- infinitely many admissible degrees
    refine frequently_atTop.2 fun n₀ => ?_
    obtain ⟨t, ht, hΔ⟩ := hslow κ hκ (max (secRank K a n₀) 1)
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have htn₀ : secRank K a n₀ ≤ t := (le_max_left _ _).trans ht
    have hrC (n : ℕ) : (secRank K a (n + 1) : ℝ) ≤ C' * ((n : ℝ) + 2) ^ d := by
      refine (hC (n + 1)).trans ?_
      push_cast
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    by_cases hS : ∃ k : ℕ, t < secRank K a (n₀ + k + 1)
    · -- the largest `n ≥ n₀` with `dim W_n ≤ t`
      classical
      have hk := Nat.find_spec hS
      have hmin : secRank K a (n₀ + Nat.find hS) ≤ t := by
        rcases Nat.eq_zero_or_pos (Nat.find hS) with h0 | h0
        · rw [h0, add_zero]
          exact htn₀
        · have h1 := Nat.find_min hS (Nat.sub_lt h0 one_pos)
          rw [not_lt, show n₀ + (Nat.find hS - 1) + 1 = n₀ + Nat.find hS by omega] at h1
          exact h1
      refine ⟨n₀ + Nat.find hS, Nat.le_add_right _ _,
        ((hΔ.of_le (Reembed.secRank_pos hi _) hmin).mono ?_).mono (hbound _)⟩
      have h2 : (t : ℝ) ≤ C' * (((n₀ + Nat.find hS : ℕ) : ℝ) + 2) ^ d :=
        (by exact_mod_cast hk.le : (t : ℝ) ≤ (secRank K a (n₀ + Nat.find hS + 1) : ℝ)).trans
          (hrC _)
      exact Real.rpow_le_rpow (by positivity) h2 (by linarith)
    · -- all `dim W_n` are at most `t`
      rw [not_exists] at hS
      obtain ⟨k, hk⟩ := exists_nat_ge (((t : ℝ) ^ (1 + κ)) ^ 2)
      refine ⟨n₀ + k + 1, by omega,
        (hΔ.of_le (Reembed.secRank_pos hi _) (not_lt.1 (hS k))).mono ?_⟩
      have hx1 : (1 : ℝ) ≤ ((n₀ + k + 1 : ℕ) : ℝ) + 2 := by
        linarith [(Nat.cast_nonneg (n₀ + k + 1) : (0 : ℝ) ≤ ((n₀ + k + 1 : ℕ) : ℝ))]
      have ht0 : (0 : ℝ) ≤ (t : ℝ) ^ (1 + κ) := Real.rpow_nonneg (Nat.cast_nonneg t) _
      have h1 : (t : ℝ) ^ (1 + κ) ≤ (((n₀ + k + 1 : ℕ) : ℝ) + 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        refine Real.le_sqrt_of_sq_le ?_
        have : (k : ℝ) ≤ ((n₀ + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ n₀ + k + 1)
        linarith
      have h2 : (((n₀ + k + 1 : ℕ) : ℝ) + 2) ^ (1 / 2 : ℝ) ≤
          (((n₀ + k + 1 : ℕ) : ℝ) + 2) ^ ((d : ℝ) + 1 / 2) :=
        Real.rpow_le_rpow_of_exponent_le hx1
          (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
      have h3 : (((n₀ + k + 1 : ℕ) : ℝ) + 2) ^ ((d : ℝ) + 1 / 2) ≤ c (n₀ + k + 1) :=
        le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) (one_le_pow₀ hC'1)
      exact h1.trans (h2.trans h3)

end Admissible

/-- A degree `n`, among infinitely many given ones, for which the bounds of the re-embedding lemma
hold: the bound for the arithmetic Hilbert function of the new tuple is positive and at least
`(v₀ - (d + 1) s D - δ) (n + t) ^ (d + 1) / (d + 1)!`, and the bound for its height, divided by
`n + t`, is at most `La - s + δ`. Here `err n = o(n ^ (d + 1))` and `lg n = o(n)` are the two
error terms, and `v₀ ≤ (d + 1)! h n / n ^ (d + 1)` for all large `n`. -/
theorem exists_degree {d t : ℕ} {h r err lg : ℕ → ℝ} {D : ℝ}
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, d.factorial * r n / (n : ℝ) ^ d ≤ D + ε)
    {v₀ : ℝ} (hv : ∀ᶠ n : ℕ in atTop, v₀ ≤ (d + 1).factorial * h n / (n : ℝ) ^ (d + 1))
    {s : ℝ} (hs : 0 ≤ s) (hpos : 0 < v₀ - (d + 1 : ℕ) * s * D) {δ : ℝ} (hδ : 0 < δ)
    (herr : Tendsto (fun n : ℕ => (d + 1).factorial * err n / (n : ℝ) ^ (d + 1)) atTop (𝓝 0))
    (hlg : Tendsto (fun n : ℕ => lg n / (n : ℝ)) atTop (𝓝 0)) (La : ℝ) {P : ℕ → Prop}
    (hP : ∃ᶠ n : ℕ in atTop, P n) :
    ∃ n : ℕ, 0 < n ∧ P n ∧
      0 < h n - r n * (n * s) - err n ∧
      (v₀ - (d + 1 : ℕ) * s * D - δ) * ((n + t : ℕ) : ℝ) ^ (d + 1) ≤
        (d + 1).factorial * (h n - r n * (n * s) - err n) ∧
      (((n + t : ℕ) : ℝ) * La - n * s + 2 + lg n) / ((n + t : ℕ) : ℝ) ≤ La - s + δ := by
  set A := v₀ - (d + 1 : ℕ) * s * D with hA
  obtain ⟨μ, hμ, hμδ, hμA⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ δ ∧ μ ≤ A :=
    ⟨min δ A, lt_min hδ hpos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ (d + 1 : ℕ) * s * ε ≤ μ / 4 := by
    have h1 : 0 ≤ (d + 1 : ℕ) * s := by positivity
    refine ⟨μ / (4 * ((d + 1 : ℕ) * s + 1)), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the error term
  have h1 := herr.eventually_lt_const (by positivity : 0 < μ / 4)
  -- the shift by `t`
  have h2 : ∀ᶠ n : ℕ in atTop, (A - δ) * ((n + t : ℕ) : ℝ) ^ (d + 1) <
      (A - μ / 2) * (n : ℝ) ^ (d + 1) := by
    have h3 : Tendsto (fun n : ℕ => (A - δ) * (1 + (t : ℝ) / n) ^ (d + 1)) atTop
        (𝓝 ((A - δ) * (1 + 0) ^ (d + 1))) :=
      (((tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).const_add 1).pow (d + 1)).const_mul _
    rw [add_zero, one_pow, mul_one] at h3
    filter_upwards [h3.eventually_lt_const (by linarith : A - δ < A - μ / 2),
      eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    calc (A - δ) * ((n + t : ℕ) : ℝ) ^ (d + 1)
        = (A - δ) * (1 + (t : ℝ) / n) ^ (d + 1) * (n : ℝ) ^ (d + 1) := by
          rw [mul_assoc, ← mul_pow, add_mul, div_mul_cancel₀ _ hn0'.ne', one_mul, Nat.cast_add]
      _ < (A - μ / 2) * (n : ℝ) ^ (d + 1) := by gcongr
  -- the height
  have h4 : ∀ᶠ n : ℕ in atTop, t * s + 2 + lg n < δ * n := by
    have h5 : Tendsto (fun n : ℕ => (t * s + 2) / (n : ℝ) + lg n / n) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (t * s + 2)).add hlg
    filter_upwards [h5.eventually_lt_const hδ, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rwa [← add_div, div_lt_iff₀ hn0'] at hn
  obtain ⟨n, hPn, hvn, hn0, hrn, h1n, h2n, h4n⟩ := (hP.and_eventually
    (hv.and ((eventually_gt_atTop 0).and ((hr ε hε).and (h1.and (h2.and h4)))))).exists
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have key : (A - μ / 2) * (n : ℝ) ^ (d + 1) ≤
      (d + 1).factorial * (h n - r n * (n * s) - err n) := by
    rw [le_div_iff₀ (by positivity)] at hvn
    rw [div_le_iff₀ (by positivity)] at hrn
    rw [div_lt_iff₀ (by positivity)] at h1n
    have h6 : (d + 1).factorial * (r n * (n * s)) ≤
        (d + 1 : ℕ) * s * (D + ε) * (n : ℝ) ^ (d + 1) := by
      calc ((d + 1).factorial : ℝ) * (r n * (n * s))
          = (d + 1 : ℕ) * s * n * (d.factorial * r n) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            ring
        _ ≤ (d + 1 : ℕ) * s * n * ((D + ε) * (n : ℝ) ^ d) := by gcongr
        _ = _ := by ring
    have h7 : (d + 1 : ℕ) * s * ε * (n : ℝ) ^ (d + 1) ≤ μ / 4 * (n : ℝ) ^ (d + 1) := by gcongr
    rw [hA]
    linarith
  refine ⟨n, hn0, hPn, ?_, h2n.le.trans key, ?_⟩
  · have h8 : 0 < (A - μ / 2) * (n : ℝ) ^ (d + 1) := mul_pos (by linarith) (by positivity)
    exact pos_of_mul_pos_right (h8.trans_le key) (Nat.cast_nonneg _)
  · rw [div_le_iff₀ (by positivity)]
    have h9 : 0 ≤ δ * t := by positivity
    push_cast
    linarith

end P0102.Slow
