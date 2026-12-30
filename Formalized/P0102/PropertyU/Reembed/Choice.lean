module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The choice of the degree in the re-embedding lemma

A statement on sequences of real numbers. Let `h_n ≥ 0` (the arithmetic Hilbert function) and
`r_n ≥ 0` (the Hilbert function) be sequences with `d! r_n / n ^ d ≤ D + ε` for large `n`, for
every `ε > 0`, and `v₀ ≤ (d + 1)! h_n / n ^ (d + 1)` for infinitely many `n`. Let `s ≥ 0` with
`v₀ - (d + 1) s D > 0`, and `δ > 0`. Then for some `n > 0` the three inequalities hold that the
re-embedding lemma needs for the degree `n` and the shift `n s`, with error terms
`C r_n log (r_n + 1) + 1` and `2 + C log (r_n + 1)`.

* `P0102.Reembed.tendsto_log_add_one_div`: `log (r_n + 1) / n` tends to `0`.
* `P0102.Reembed.tendsto_error_div_pow`: the first error term divided by `n ^ (d + 1)` tends to `0`.
* `P0102.Reembed.exists_degree`: the degree.

Proof. For large `n`, `r_n ≤ (D + 1) n ^ d`, so the error terms are `O(n ^ d log n)` and
`O(log n)`. Then `(d + 1)! (h_n - r_n n s) ≥ n ^ (d + 1) (v₀ - (d + 1) s (D + ε))` for
infinitely many `n`, and `((n + t) / n) ^ (d + 1)` tends to `1`.
-/

@[expose] public noncomputable section

open Filter Topology

namespace P0102.Reembed

/-- If `r_n` grows at most like a power of `n`, then `log (r_n + 1) / n` tends to `0`. -/
theorem tendsto_log_add_one_div {d : ℕ} {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) {B : ℝ}
    (hr : ∀ᶠ n : ℕ in atTop, r n ≤ B * (n : ℝ) ^ d) :
    Tendsto (fun n : ℕ => Real.log (r n + 1) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log (|B| + 1) / n + d * (Real.log n / n)) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log (|B| + 1))).add
      (h2.const_mul (d : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · exact Eventually.of_forall fun n =>
      div_nonneg (Real.log_nonneg (by linarith [hr0 n])) (Nat.cast_nonneg _)
  · filter_upwards [hr, eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hp : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ hn1'
    have h4 : r n + 1 ≤ (|B| + 1) * (n : ℝ) ^ d := by nlinarith [le_abs_self B]
    have h5 : Real.log (r n + 1) ≤ Real.log (|B| + 1) + d * Real.log n := by
      rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by linarith [hr0 n]) h4
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right h5 (Nat.cast_nonneg _)

/-- If `r_n` grows at most like `n ^ d`, then the error term `c (C r_n log (r_n + 1) + 1)` is small
compared with `n ^ (d + 1)`. -/
theorem tendsto_error_div_pow {d : ℕ} {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) {B : ℝ}
    (hr : ∀ᶠ n : ℕ in atTop, r n ≤ B * (n : ℝ) ^ d) (c C : ℝ) :
    Tendsto (fun n : ℕ => c * (C * r n * Real.log (r n + 1) + 1) / (n : ℝ) ^ (d + 1)) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => r n * Real.log (r n + 1) / (n : ℝ) ^ (d + 1)) atTop (𝓝 0) := by
    have h2 := (tendsto_log_add_one_div hr0 hr).const_mul B
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · exact Eventually.of_forall fun n => div_nonneg
        (mul_nonneg (hr0 n) (Real.log_nonneg (by linarith [hr0 n]))) (by positivity)
    · filter_upwards [hr, eventually_gt_atTop 0] with n hn hn0
      have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hL : 0 ≤ Real.log (r n + 1) := Real.log_nonneg (by linarith [hr0 n])
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hn0']
      calc r n * Real.log (r n + 1) * n ≤ B * (n : ℝ) ^ d * Real.log (r n + 1) * n := by gcongr
        _ = B * Real.log (r n + 1) * (n : ℝ) ^ (d + 1) := by ring
  have h3 := ((h1.const_mul C).add
    (tendsto_const_div_pow (1 : ℝ) (d + 1) (Nat.succ_ne_zero d))).const_mul c
  rw [mul_zero, add_zero, mul_zero] at h3
  exact h3.congr fun n => by ring

/-- A degree `n` for which the bounds of the re-embedding lemma hold: the bound for the arithmetic
Hilbert function of the new tuple is positive and at least
`(v₀ - (d + 1) s D - δ) (n + t) ^ (d + 1) / (d + 1)!`, and the bound for its height, divided by
`n + t`, is at most `La - s + δ`. The signs of `h` and of `C` are not used. -/
theorem exists_degree {d t : ℕ} {h r : ℕ → ℝ} (_hh : ∀ n, 0 ≤ h n) (hr0 : ∀ n, 0 ≤ r n) {D : ℝ}
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, d.factorial * r n / (n : ℝ) ^ d ≤ D + ε)
    {v₀ : ℝ} (hv : ∃ᶠ n : ℕ in atTop, v₀ ≤ (d + 1).factorial * h n / (n : ℝ) ^ (d + 1))
    {s : ℝ} (hs : 0 ≤ s) (hpos : 0 < v₀ - (d + 1 : ℕ) * s * D) {δ : ℝ} (hδ : 0 < δ) {C : ℝ}
    (_hC : 0 ≤ C) (La : ℝ) :
    ∃ n : ℕ, 0 < n ∧
      0 < h n - r n * (n * s) - (C * r n * Real.log (r n + 1) + 1) ∧
      (v₀ - (d + 1 : ℕ) * s * D - δ) * ((n + t : ℕ) : ℝ) ^ (d + 1) ≤
        (d + 1).factorial * (h n - r n * (n * s) - (C * r n * Real.log (r n + 1) + 1)) ∧
      (((n + t : ℕ) : ℝ) * La - n * s + 2 + C * Real.log (r n + 1)) / ((n + t : ℕ) : ℝ) ≤
        La - s + δ := by
  set A := v₀ - (d + 1 : ℕ) * s * D with hA
  obtain ⟨μ, hμ, hμδ, hμA⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ δ ∧ μ ≤ A :=
    ⟨min δ A, lt_min hδ hpos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ (d + 1 : ℕ) * s * ε ≤ μ / 4 := by
    have h1 : 0 ≤ (d + 1 : ℕ) * s := by positivity
    refine ⟨μ / (4 * ((d + 1 : ℕ) * s + 1)), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hB : ∀ᶠ n : ℕ in atTop, r n ≤ (D + 1) * (n : ℝ) ^ d := by
    filter_upwards [hr 1 one_pos, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_le_iff₀ (by positivity)] at hn
    have h1 : (1 : ℝ) ≤ d.factorial := by exact_mod_cast d.factorial_pos
    nlinarith [hr0 n]
  -- the error term
  have h1 := (tendsto_error_div_pow hr0 hB ((d + 1).factorial : ℝ) C).eventually_lt_const
    (by positivity : 0 < μ / 4)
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
  have h4 : ∀ᶠ n : ℕ in atTop, t * s + 2 + C * Real.log (r n + 1) < δ * n := by
    have h5 : Tendsto (fun n : ℕ => (t * s + 2) / (n : ℝ) + C * (Real.log (r n + 1) / n)) atTop
        (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (t * s + 2)).add
        ((tendsto_log_add_one_div hr0 hB).const_mul C)
    filter_upwards [h5.eventually_lt_const hδ, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rwa [← mul_div_assoc, ← add_div, div_lt_iff₀ hn0'] at hn
  obtain ⟨n, hvn, hn0, hrn, h1n, h2n, h4n⟩ := (hv.and_eventually
    ((eventually_gt_atTop 0).and ((hr ε hε).and (h1.and (h2.and h4))))).exists
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have key : (A - μ / 2) * (n : ℝ) ^ (d + 1) ≤
      (d + 1).factorial * (h n - r n * (n * s) - (C * r n * Real.log (r n + 1) + 1)) := by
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
  refine ⟨n, hn0, ?_, h2n.le.trans key, ?_⟩
  · have h8 : 0 < (A - μ / 2) * (n : ℝ) ^ (d + 1) := mul_pos (by linarith) (by positivity)
    exact pos_of_mul_pos_right (h8.trans_le key) (Nat.cast_nonneg _)
  · rw [div_le_iff₀ (by positivity)]
    have h9 : 0 ≤ δ * t := by positivity
    push_cast
    linarith

end P0102.Reembed
