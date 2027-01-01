module

public import Formalized.Common.GenericJets.PowerSeries
public import Formalized.Common.GenericJets.Smooth
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two functions with the same expansion

For a function `g` on `[0, 1]` we consider the structure `(ℝ, ≤, +, ·, g)`, where `g` is extended by
zero to the real line. We prove that there is a function `g` such that this structure and the same
structure for the function `g s - s * log s` are both o-minimal and polynomially bounded
(`P0066.Poly.exists_pair`).

The function `g` is a series

    g s = c 0 + c 1 * ε 1 * s ^ (1 / 2) + c 2 * ε 2 * s ^ (2 / 3) + c 3 * ε 3 * s ^ (3 / 4) + ⋯ .

All exponents are smaller than `1`. So `s * log s` is smaller near `0` than all terms of the series,
and the two functions have the same expansion at `0`. For all sequences `c` outside of a meagre set
both functions are generic (`GenericJets.eventually_isGeneric`).
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language GenericJets Set Topology

namespace P0066.Poly

/-- The differences of the exponents `k / (k + 1)`. -/
def diff (k : ℕ) : ℚ := 1 / ((k + 1) * (k + 2))

theorem diff_pos (k : ℕ) : 0 < diff k := by
  unfold diff
  positivity

theorem expo_diff (k : ℕ) : expo diff k = k / (k + 1) := by
  induction k with
  | zero => simp [expo]
  | succ k ih =>
    rw [expo_succ, ih, diff]
    push_cast
    field_simp
    ring

/-- The exponent `1 - k / (k + 1)` is positive. -/
theorem one_sub_expo_pos (k : ℕ) : 0 < 1 - (expo diff k : ℝ) := by
  rw [expo_diff, sub_pos]
  push_cast
  exact (div_lt_one (by positivity)).2 (lt_add_one _)

/-- The coefficients in the chain of the function `-s * log s`. -/
def logCoeff : ℕ → ℚ × ℚ
  | 0 => (-1, 0)
  | k + 1 => ((1 - expo diff k) * (logCoeff k).1,
      (1 - expo diff k) * (logCoeff k).2 + (logCoeff k).1)

/-- The chain of the function `-s * log s`. -/
noncomputable def logChain (k : ℕ) (s : ℝ) : ℝ :=
  s ^ (1 - (expo diff k : ℝ)) * ((logCoeff k).1 * Real.log s + (logCoeff k).2)

theorem logChain_zero (s : ℝ) : logChain 0 s = -(s * Real.log s) := by
  simp [logChain, logCoeff, expo]

theorem isChain_logChain : IsChain 0 1 diff logChain := fun k s hs => by
  have hs0 : 0 < s := hs.1
  have h1 := ((hasDerivAt_id s).rpow_const (p := 1 - (expo diff k : ℝ)) (.inl hs0.ne')).mul
    (((Real.hasDerivAt_log hs0.ne').const_mul ((logCoeff k).1 : ℝ)).add_const ((logCoeff k).2 : ℝ))
  refine (h1.congr_deriv ?_).hasDerivWithinAt
  have h2 : s ^ (1 - (expo diff k : ℝ)) = s ^ (1 - (expo diff k : ℝ) - 1) * s := by
    rw [← Real.rpow_add_one hs0.ne', sub_add_cancel]
  have h3 : s ^ ((diff k : ℝ) - 1) * s ^ (1 - (expo diff (k + 1) : ℝ)) =
      s ^ (1 - (expo diff k : ℝ) - 1) := by
    rw [← Real.rpow_add hs0, expo_succ]
    congr 1
    push_cast
    ring
  simp only [id, logChain, logCoeff, sub_zero, one_mul]
  rw [← mul_assoc (s ^ ((diff k : ℝ) - 1)), h3, h2]
  push_cast
  field_simp
  ring

theorem continuousOn_logChain (k : ℕ) : ContinuousOn (logChain k) (Icc 0 1) := by
  have he := one_sub_expo_pos k
  set e : ℝ := 1 - (expo diff k : ℝ)
  have h1 : Continuous fun s : ℝ => s ^ e := Real.continuous_rpow_const he.le
  have h2 : ContinuousOn (fun s : ℝ => ((logCoeff k).1 : ℝ) * (e⁻¹ * (s ^ e * Real.log (s ^ e))) +
      (logCoeff k).2 * s ^ e) (Icc 0 1) :=
    ((continuous_const.mul (continuous_const.mul (Real.continuous_mul_log.comp h1))).add
      (continuous_const.mul h1)).continuousOn
  refine h2.congr fun s hs => ?_
  have h3 : s ^ e * Real.log (s ^ e) = e * (s ^ e * Real.log s) := by
    rcases hs.1.eq_or_lt with rfl | h
    · simp [Real.zero_rpow he.ne']
    · rw [Real.log_rpow h]
      ring
  simp only [logChain, h3, inv_mul_cancel_left₀ he.ne']
  ring

/-- There is a function `g` on `[0, 1]` such that the expansion of the field of real numbers by `g`
and the expansion by the function `g s - s * log s` are both o-minimal and polynomially bounded. -/
theorem exists_pair : ∃ g : ℝ → ℝ,
    (letI := realFieldWith fun v : Fin 1 → ℝ => (Icc (0 : ℝ) 1).indicator g (v 0);
      (realFieldLang 1).IsOMinimal ℝ ∧ (realFieldLang 1).IsPolynomiallyBounded) ∧
    letI := realFieldWith fun v : Fin 1 → ℝ =>
      (Icc (0 : ℝ) 1).indicator (fun s => g s - s * Real.log s) (v 0)
    (realFieldLang 1).IsOMinimal ℝ ∧ (realFieldLang 1).IsPolynomiallyBounded := by
  obtain ⟨ε, hε⟩ := exists_isFactor diff_pos
  have h0 : IsChain 0 1 diff fun _ _ => 0 := fun k s _ => by
    simpa using hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (0 : ℝ)
  have : Nonempty (Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨c, hc, hc'⟩ := (dense_of_mem_residual
    ((eventually_isGeneric hε diff_pos h0 fun _ => continuousOn_const).and
      (eventually_isGeneric hε diff_pos isChain_logChain continuousOn_logChain))).nonempty
  refine ⟨series diff ε (fun m => c m) 0, ?_, ?_⟩
  · have h2 := isOMinimal_isPolynomiallyBounded_of_isGeneric hc
    rwa [JetData.ofChain_f_zero, show (fun s => series diff ε (fun m => c m) 0 s + 0) =
      series diff ε (fun m => c m) 0 from funext fun s => add_zero _] at h2
  · have h2 := isOMinimal_isPolynomiallyBounded_of_isGeneric hc'
    have h3 : (fun s => series diff ε (fun m => c m) 0 s + logChain 0 s) =
        fun s => series diff ε (fun m => c m) 0 s - s * Real.log s :=
      funext fun s => by rw [logChain_zero, sub_eq_add_neg]
    rwa [JetData.ofChain_f_zero, h3] at h2

end P0066.Poly
