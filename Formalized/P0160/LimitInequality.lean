module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A limit of inequalities

`P0160.le_of_forall_inequality` is a statement on real numbers: the last step of the proof of the
symmetry for points of a curve in `Formalized.P0160.FamilySymmetry`. The quadratic form
`n m - (n (n - 1) + m (m - 1)) / 2` is at most `(n + m) / 2`; all terms except
`N (m Hc - n Hr)` are small in comparison with `N ^ 2` if `n` is a large multiple of `N`.
-/

@[expose] public section

open Filter Topology

namespace P0160

theorem logb_factorial_le (m : ℕ) : Real.logb 2 m.factorial ≤ m * Real.logb 2 m := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  calc Real.logb 2 m.factorial ≤ Real.logb 2 ((m : ℝ) ^ m) :=
        Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast m.factorial_pos) h1
    _ = m * Real.logb 2 m := by rw [Real.logb_pow]

/-- The limit of the inequalities that the determinants give, if they hold for `1 ≤ N ≤ n`. -/
theorem le_of_forall_inequality {Hr Hc Cc Cr h I : ℝ} (hCc : 0 ≤ Cc) (hh : 0 ≤ h)
    (hI : 0 ≤ I) (C : ℕ) (H : ∀ ε > 0, ∃ γ : ℝ, 0 ≤ γ ∧ ∀ N n : ℕ, 1 ≤ N → N ≤ n → ∃ m : ℕ,
      n ≤ m ∧ m ≤ n + C * N ∧ 0 ≤ N * (m * Hc - n * Hr) +
        (m * Cc + n * Cr + m * Real.logb 2 m * h) + (n * γ + n * (m * ε)) +
        (n * m * I - (n * (n - 1) * I + m * (m - 1) * I) / 2)) : Hr ≤ Hc := by
  by_contra hlt
  have hD : 0 < Hr - Hc := by linarith [not_le.1 hlt]
  set D := Hr - Hc with hDdef
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℕ, 1 ≤ M ∧ C * |Hc| ≤ M * D / 4 := by
    obtain ⟨M, hM⟩ := exists_nat_ge (4 * (C * |Hc|) / D)
    refine ⟨M + 1, by lia, ?_⟩
    have h1 := (div_le_iff₀ hD).1 hM
    push_cast
    nlinarith
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  set K : ℝ := M + C with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨γ, hγ, hH⟩ := H (D / (4 * K)) (by positivity)
  set A := K * Cc + M * Cr + K * Real.logb 2 K * h + M * γ + I * (M + K) / 2 with hA
  -- the inequality for one exponent
  have key (N : ℕ) (hN : 1 ≤ N) :
      M * D / 2 * N ≤ A + K * h * Real.logb 2 N := by
    obtain ⟨m, hnm, hmn, hle⟩ := hH N (M * N) hN (Nat.le_mul_of_pos_left N hM1)
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by linarith
    have hnm' : (M : ℝ) * N ≤ m := by exact_mod_cast hnm
    have hmn' : (m : ℝ) ≤ M * N + C * N := by exact_mod_cast hmn
    have hmK : (m : ℝ) ≤ K * N := by rw [hK]; linarith
    have hmpos : (1 : ℝ) ≤ m := by nlinarith
    have h1 : (m - M * N) * Hc ≤ N * (M * D / 4) := by
      calc (m - M * N) * Hc ≤ |(m - M * N) * Hc| := le_abs_self _
        _ = (m - M * N) * |Hc| := by rw [abs_mul, abs_of_nonneg (by linarith)]
        _ ≤ C * N * |Hc| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ N * (M * D / 4) := by nlinarith
    have h2 : m * Real.logb 2 m ≤ K * N * (Real.logb 2 K + Real.logb 2 N) := by
      rw [← Real.logb_mul hKpos.ne' hNpos.ne']
      exact mul_le_mul hmK (Real.logb_le_logb_of_le one_lt_two (by linarith) hmK)
        (Real.logb_nonneg one_lt_two hmpos) (by positivity)
    have h3 : (M * N : ℝ) * (m * (D / (4 * K))) ≤ M * N * (N * (D / 4)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (m : ℝ) * (D / (4 * K)) ≤ K * N * (D / (4 * K)) :=
            mul_le_mul_of_nonneg_right hmK (by positivity)
        _ = N * (D / 4) := by field_simp
    have h4 : (M * N * m * I - (M * N * (M * N - 1) * I + m * (m - 1) * I) / 2 : ℝ) ≤
        I * (M + K) / 2 * N := by
      have : (M * N * m * I - (M * N * (M * N - 1) * I + m * (m - 1) * I) / 2 : ℝ) =
          I / 2 * (M * N + m - (m - M * N) ^ 2) := by ring
      rw [this]
      calc I / 2 * (M * N + m - (m - M * N) ^ 2) ≤ I / 2 * (M * N + K * N) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [sq_nonneg ((m : ℝ) - M * N)]
        _ = _ := by ring
    have h5 : (m : ℝ) * Cc ≤ K * N * Cc := mul_le_mul_of_nonneg_right hmK hCc
    have h6 : m * Real.logb 2 m * h ≤ K * N * (Real.logb 2 K + Real.logb 2 N) * h :=
      mul_le_mul_of_nonneg_right h2 hh
    push_cast at hle
    have h7 : 0 ≤ N * (A + K * h * Real.logb 2 N - M * D / 2 * N) := by
      have h8 : (N : ℝ) * (m * Hc - M * N * Hr) = N * ((m - M * N) * Hc - M * N * D) := by
        rw [hDdef]
        ring
      have h9 : (N : ℝ) * ((m - M * N) * Hc) ≤ N * (N * (M * D / 4)) :=
        mul_le_mul_of_nonneg_left h1 hNpos.le
      rw [h8] at hle
      rw [hA]
      nlinarith
    have h10 := (mul_nonneg_iff_of_pos_left hNpos).1 h7
    linarith
  -- the right side is smaller than a multiple of `N`
  have h1 : Tendsto (fun N : ℕ => (A + K * h * Real.logb 2 N) / N) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun N : ℕ => A / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat A
    have h4 := h3.add (h2.const_mul (K * h / Real.log 2))
    simp only [mul_zero, add_zero] at h4
    refine h4.congr fun N => ?_
    rw [Real.logb]
    ring
  have h2 := (h1.eventually (gt_mem_nhds (show 0 < M * D / 2 by positivity))).and
    (eventually_ge_atTop 1)
  obtain ⟨N, hN, hN1⟩ := h2.exists
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [div_lt_iff₀ hNpos] at hN
  linarith [key N hN1]

end P0160
