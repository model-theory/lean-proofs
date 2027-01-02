module

public import Formalized.P0149.Defs

/-!
# Choosing the output dimension and the error tolerance

With error tolerance `p⁻ᵐ / 4`, the logarithm in the packing bound is `m + log_p(4C)`.
An integer bound on the absolute value of the constant term lets us fix the additive
gap `c` before making `m` large enough for evasion.
-/

@[expose] public section

namespace P0149

private theorem packing_log {p C : ℝ} (hp : 1 < p) (hC : 0 < C) (m : ℕ) :
    Real.logb p (C / ((p ^ m)⁻¹ / 4)) = Real.logb p (4 * C) + m := by
  have hpos : 0 < p := zero_lt_one.trans hp
  rw [div_div_eq_mul_div, div_inv_eq_mul, mul_comm C, Real.logb_mul (by positivity)
    (by positivity), Real.logb_pow, Real.logb_self_eq_one hp, mul_one]

private theorem square_lt_codim {x : ℝ} {d m : ℕ} (hx : |x| ≤ d)
    (hm : d ^ 2 + 2 * d + 2 < m) :
    (x + m) ^ 2 < (↑((m - 1) * (m + (2 * d + 1) + 1)) : ℝ) := by
  have hm' : (d : ℝ) ^ 2 + 2 * d + 2 < m := by exact_mod_cast hm
  calc
    _ ≤ ((d : ℝ) + m) ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) + m)]
      refine (abs_add_le _ _).trans (add_le_add hx ?_)
      exact (abs_of_nonneg (Nat.cast_nonneg m)).le
    _ < _ := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast
      linarith only [hm']

/-- Fix the gap and the bound on the number of matches, then choose the output dimension
so that evasion applies and the proposed codimension bound lies below the rank forced by
expansion on `m + c + 1` independent vectors. -/
theorem choose_parameters (p : ℕ) [Fact p.Prime] {C : ℝ} (hC : 0 < C) :
    ∃ c K m : ℕ, 8 * p ^ (c + 3) ≤ K ∧ 2 * ((c + 6) * (K + 1) + c + 10) ≤ m ∧
      (let ε := ((p : ℝ) ^ m)⁻¹ / 4
       0 < ε ∧ ε < 1 ∧ (Real.logb p (C / ε)) ^ 2 < (↑((m - 1) * (m + c + 1)) : ℝ)) := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨d, hd⟩ := exists_nat_gt |Real.logb p (4 * C)|
  let c := 2 * d + 1
  let K := 8 * p ^ (c + 3)
  let m := max (2 * ((c + 6) * (K + 1) + c + 10)) (d ^ 2 + 2 * d + 2 + 1)
  refine ⟨c, K, m, le_rfl, le_max_left _ _, ?_, ?_, ?_⟩
  · have hpos : 0 < (p : ℝ) := zero_lt_one.trans hp
    positivity
  · rw [div_lt_one (by norm_num : (0 : ℝ) < 4)]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hp.le)).trans_lt (by norm_num)
  · rw [packing_log hp hC]
    exact square_lt_codim hd.le (Nat.lt_of_succ_le (le_max_right _ _))

end P0149
