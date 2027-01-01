module

public import Formalized.P0066.Defs
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.OfScalars
public import PaperLib.Analysis.AnalyticOMinimality.WilkieExponential

/-!
# P0066: the real field with the exponential function and restricted analytic functions

Let `ℝ_an,exp` be the expansion of the real field by the exponential function and by all restricted
analytic functions. This structure is o-minimal, by a theorem of L. van den Dries, A. Macintyre and
D. Marker (*The elementary theory of restricted analytic fields with exponentiation*, Ann. of Math.
140 (1994), 183–205), which is proved in the library PaperLib. So its definable sets form an
o-minimal structure `Real.anExpOMinimalStructure` on the real field.

The exponential function is definable in this structure (`P0066.isDefinableFun_exp_anExp`). If the
sequence `c` is bounded, then the power series `∑ c j * 4 ^ (-j) * x ^ j` converges for `|x| < 4`.
So it is analytic near the unit interval, and therefore it is definable on the unit interval
(`P0066.isDefinableFun_tsum_anExp`).
-/

@[expose] public section

namespace P0066

open Set

/-- The power series with the coefficients `c j / 4 ^ j` is analytic near the unit interval if `c`
is bounded. -/
theorem analyticOnNhd_tsum {c : Seq} (hc : Bdd c) :
    AnalyticOnNhd ℝ (fun x : Fin 1 → ℝ ↦ ∑' j, c j * (4⁻¹ : ℝ) ^ j * x 0 ^ j) {x | |x 0| < 2} := by
  obtain ⟨C, hC⟩ := hc
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  let p := FormalMultilinearSeries.ofScalars ℝ fun j ↦ c j * (4⁻¹ : ℝ) ^ j
  have hr : ((2 : NNReal) : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 4⁻¹ ^ n), mul_assoc, ← mul_pow]
    refine (mul_le_mul (hC n) (pow_le_one₀ (by positivity) ?_) (by positivity) hC0).trans
      (mul_one C).le
    norm_num
  have hp := p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hr)
  have h1 : AnalyticOnNhd ℝ (fun t : ℝ ↦ ∑' j, c j * (4⁻¹ : ℝ) ^ j * t ^ j) (Metric.eball 0 2) := by
    refine (hp.analyticOnNhd.mono (Metric.eball_subset_eball hr)).congr Metric.isOpen_eball ?_
    intro t _
    change FormalMultilinearSeries.ofScalarsSum (fun j ↦ c j * (4⁻¹ : ℝ) ^ j) t = _
    simp only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul]
  intro x hx
  refine (h1 (x 0) ?_).comp (g := fun t : ℝ ↦ ∑' j, c j * (4⁻¹ : ℝ) ^ j * t ^ j)
    (f := fun x : Fin 1 → ℝ ↦ x 0) ?_
  · rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs,
      ENNReal.ofReal_lt_iff_lt_toReal (abs_nonneg _) (by simp)]
    simpa using hx
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticAt x

/-- The exponential function is definable in `ℝ_an,exp`. -/
theorem isDefinableFun_exp_anExp :
    Real.anExpOMinimalStructure.IsDefinableFun univ fun x : Fin 1 → ℝ ↦ Real.exp (x 0) :=
  Real.isExpansion_exp_anExpOMinimalStructure Real.expUnaryFun_mem_expFunctionFamily

/-- The power series with the coefficients `c j / 4 ^ j` is definable on the unit interval in
`ℝ_an,exp` if `c` is bounded. -/
theorem isDefinableFun_tsum_anExp (c : Seq) (hc : Bdd c) :
    Real.anExpOMinimalStructure.IsDefinableFun {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}
      fun x ↦ ∑' j, c j * (4⁻¹ : ℝ) ^ j * x 0 ^ j := by
  have h1 : {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} = Real.compactBox (fun _ ↦ 0) fun _ ↦ 1 := by
    ext x
    rw [Real.mem_compactBox_iff, Fin.forall_fin_one]
    exact Iff.rfl
  rw [h1]
  refine Real.isDefinableFun_compactBox_anExpOMinimalStructure (U := {x | |x 0| < 2}) ?_ ?_
    (analyticOnNhd_tsum hc)
  · exact isOpen_lt (by fun_prop) continuous_const
  · intro x hx
    have h2 := Real.mem_compactBox_iff.1 hx 0
    rw [mem_ofPred_eq, abs_of_nonneg h2.1]
    linarith [h2.2]

end P0066
