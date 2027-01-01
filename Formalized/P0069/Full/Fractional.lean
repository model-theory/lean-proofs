module

public import Formalized.Common.GenericJets.AffineFamily
public import Mathlib.Analysis.Convolution
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fractional integrals of smooth functions

Let `β > 0`. The fractional integral of order `β` of a function `w`, in the sense of Riemann and
Liouville, is the function

    x ↦ (1 / Γ(β)) * ∫ t in 0..x, (x - t) ^ (β - 1) * w t   (x > 0).

We consider smooth functions `w` with compact support that vanish on `(-∞, 0]`.

* The fractional integral of `w` is smooth, and its derivatives are the fractional integrals of the
  derivatives of `w` (`contDiff_fracInt`).
* Let `α + β = m` be a positive integer. Then the fractional integral of order `α` of the fractional
  integral of order `β` of the `m`th derivative of `w` is `w` (`fracInt_fracInt_iteratedDeriv`). So
  every smooth function is a fractional integral of order `α`.
* If `w` vanishes outside of an interval `(p, q)` and `z > q`, then `n` partial integrations show
  that the fractional integral of order `β` at `z` of the `n`th derivative of `w` is a multiple of
  `∫ t in p..q, (z - t) ^ (β - 1 - n) * w t` (`fracInt_iteratedDeriv_of_lt`). The factor is
  different from zero if `β` is not an integer.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ContDiff Convolution

namespace P0069

/-- The fractional integral of order `β`. -/
noncomputable def fracInt (β : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := riemannLiouvilleIntegral β 0 w x

/-! ### Smoothness -/

theorem contDiff_iteratedDeriv {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (i : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv i w) := by
  rw [iteratedDeriv_eq_iterate]
  exact hw.iterate_deriv i

/-- If a smooth function vanishes on `(-∞, a]`, then so do its derivatives. -/
theorem iteratedDeriv_eq_zero_of_le {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {a : ℝ}
    (h : ∀ x ≤ a, w x = 0) (i : ℕ) : ∀ x ≤ a, iteratedDeriv i w x = 0 := by
  have h1 : EqOn (iteratedDeriv i w) 0 (Iio a) := fun x hx => by
    have h2 : w =ᶠ[𝓝 x] 0 := eventually_of_mem (Iio_mem_nhds hx) fun y hy => h y (le_of_lt hy)
    rw [h2.iteratedDeriv_eq i]
    simp
  have h3 := h1.closure (hw.continuous_iteratedDeriv i
    (by exact_mod_cast (ENat.natCast_lt_top i).le)) continuous_zero
  rw [closure_Iio] at h3
  exact fun x hx => h3 hx

/-- The kernel of the fractional integral. -/
noncomputable def fracKernel (β : ℝ) : ℝ → ℝ :=
  (Ioi (0 : ℝ)).indicator fun r => r ^ (β - 1) / Real.Gamma β

theorem locallyIntegrable_fracKernel {β : ℝ} (hβ : 0 < β) : LocallyIntegrable (fracKernel β) := by
  refine (locallyIntegrable_iff).2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine IntegrableOn.mono_set (t := Ioc (-(|R| + 1)) (|R| + 1)) ?_ fun x hx => ?_
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [abs_nonneg R])]
    have h1 : IntervalIntegrable (fun r : ℝ => r ^ (β - 1) / Real.Gamma β) volume (-(|R| + 1))
        (|R| + 1) := (intervalIntegral.intervalIntegrable_rpow' (by linarith)).div_const _
    rw [intervalIntegrable_iff] at h1 ⊢
    exact h1.indicator measurableSet_Ioi
  · have h1 := abs_le.1 (by simpa using hR hx)
    exact ⟨by linarith [le_abs_self R], by linarith [le_abs_self R]⟩

/-- For functions that vanish on `(-∞, 0]` the fractional integral is a convolution. -/
theorem fracInt_eq_convolution (β : ℝ) {w : ℝ → ℝ} (h : ∀ x ≤ 0, w x = 0) :
    fracInt β w = fracKernel β ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] w := by
  funext x
  rw [convolution_mul_swap, fracInt, riemannLiouvilleIntegral_def]
  refine (setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_)
  · rw [fracKernel, indicator_of_mem (show x - t ∈ Ioi 0 from sub_pos.2 ht.2), smul_eq_mul]
  · by_cases h1 : t ≤ 0
    · rw [h t h1, mul_zero]
    · rw [fracKernel, indicator_of_notMem, zero_mul]
      exact fun h2 => ht ⟨not_le.1 h1, sub_pos.1 h2⟩

/-- The fractional integral of a smooth function with compact support that vanishes on `(-∞, 0]` is
smooth, and its derivatives are the fractional integrals of the derivatives. -/
theorem contDiff_fracInt {β : ℝ} (hβ : 0 < β) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (h : ∀ x ≤ 0, w x = 0) :
    ContDiff ℝ ∞ (fracInt β w) ∧
      ∀ i, iteratedDeriv i (fracInt β w) = fracInt β (iteratedDeriv i w) := by
  have h1 (i : ℕ) (x : ℝ) : HasDerivAt (fracInt β (iteratedDeriv i w))
      (fracInt β (iteratedDeriv (i + 1) w) x) x := by
    rw [fracInt_eq_convolution β (iteratedDeriv_eq_zero_of_le hw h i),
      fracInt_eq_convolution β (iteratedDeriv_eq_zero_of_le hw h (i + 1)), iteratedDeriv_succ]
    refine HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      (locallyIntegrable_fracKernel hβ) (hwc.iteratedDeriv i) ?_ x
    exact (contDiff_iteratedDeriv hw i).of_le (by exact_mod_cast le_top)
  simpa only [iteratedDeriv_zero] using GenericJets.contDiff_of_hasDerivAt h1

/-! ### The inverse operation -/

/-- The fractional integral of order `m` of the `m`th derivative. -/
theorem fracInt_natCast_iteratedDeriv {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (h : ∀ x ≤ 0, w x = 0)
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) : fracInt m (iteratedDeriv m w) x = w x := by
  have hc (i : ℕ) : Continuous (iteratedDeriv i w) :=
    hw.continuous_iteratedDeriv i (by exact_mod_cast (ENat.natCast_lt_top i).le)
  have h1 (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
      fracInt 1 (iteratedDeriv (i + 1) w) x = iteratedDeriv i w x := by
    rw [fracInt, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => GenericJets.hasDerivAt_iteratedDeriv hw i y) ((hc _).intervalIntegrable _ _),
      iteratedDeriv_eq_zero_of_le hw h i 0 le_rfl, sub_zero]
  induction m, hm using Nat.le_induction with
  | base => simpa using h1 0 hx
  | succ m hm ih =>
    have h2 := riemannLiouvilleIntegral_riemannLiouvilleIntegral (α := (m : ℝ)) (β := 1) (a := 0)
      (b := x) (x := x) (f := iteratedDeriv (m + 1) w) (by exact_mod_cast hm) one_pos
      (hc _).continuousOn ⟨hx, le_rfl⟩
    push_cast
    rw [fracInt, ← h2, ← ih]
    exact riemannLiouvilleIntegral_congr fun t ht => h1 m ht.1.le

/-- **Every smooth function is a fractional integral.** If `α + β = m` is a positive integer, then
the fractional integral of order `α` of the fractional integral of order `β` of the `m`th derivative
of `w` is `w`. -/
theorem fracInt_fracInt_iteratedDeriv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {m : ℕ}
    (hm : α + β = m) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (h : ∀ x ≤ 0, w x = 0) {x : ℝ}
    (hx : 0 ≤ x) : fracInt α (fracInt β (iteratedDeriv m w)) x = w x := by
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := hm ▸ add_pos hα hβ
    exact_mod_cast this
  rw [← fracInt_natCast_iteratedDeriv hw h hm1 hx, ← hm]
  exact riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ
    (hw.continuous_iteratedDeriv m (by exact_mod_cast (ENat.natCast_lt_top m).le)).continuousOn
    ⟨hx, le_rfl⟩

/-! ### Partial integration -/

/-- If a smooth function vanishes on `[a, ∞)`, then so do its derivatives. -/
theorem iteratedDeriv_eq_zero_of_ge {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {a : ℝ}
    (h : ∀ x ≥ a, w x = 0) (i : ℕ) : ∀ x ≥ a, iteratedDeriv i w x = 0 := by
  have h1 : EqOn (iteratedDeriv i w) 0 (Ioi a) := fun x hx => by
    have h2 : w =ᶠ[𝓝 x] 0 := eventually_of_mem (Ioi_mem_nhds hx) fun y hy => h y (le_of_lt hy)
    rw [h2.iteratedDeriv_eq i]
    simp
  have h3 := h1.closure (hw.continuous_iteratedDeriv i
    (by exact_mod_cast (ENat.natCast_lt_top i).le)) continuous_zero
  rw [closure_Ioi] at h3
  exact fun x hx => h3 hx

/-- Integration by parts, `n` times, for a smooth function `w` that vanishes outside of `(p, q)` and
a power of `z - t` with `z > q`. -/
theorem integral_rpow_mul_iteratedDeriv {p q z : ℝ} (hpq : p ≤ q) (hqz : q < z) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hp : ∀ x ≤ p, w x = 0) (hq : ∀ x ≥ q, w x = 0) (n : ℕ) (κ : ℝ) :
    ∫ t in p..q, (z - t) ^ κ * iteratedDeriv n w t =
      (∏ i ∈ Finset.range n, (κ - i)) * ∫ t in p..q, (z - t) ^ (κ - n) * w t := by
  induction n generalizing κ with
  | zero => simp
  | succ n ih =>
    have hz (t) (ht : t ∈ uIcc p q) : 0 < z - t := by
      rw [uIcc_of_le hpq] at ht
      linarith [ht.2]
    have hu (t) (ht : t ∈ uIcc p q) :
        HasDerivAt (fun t => (z - t) ^ κ) (-(κ * (z - t) ^ (κ - 1))) t := by
      simpa using ((hasDerivAt_id t).const_sub z).rpow_const (p := κ) (.inl (hz t ht).ne')
    have hcont (κ : ℝ) : ContinuousOn (fun t => (z - t) ^ κ) (uIcc p q) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun t ht => .inl (hz t ht).ne'
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
      (fun t _ => GenericJets.hasDerivAt_iteratedDeriv hw n t)
      (((hcont (κ - 1)).const_mul κ).neg.intervalIntegrable)
      ((hw.continuous_iteratedDeriv (n + 1)
        (by exact_mod_cast (ENat.natCast_lt_top (n + 1)).le)).intervalIntegrable _ _)
    rw [iteratedDeriv_eq_zero_of_le hw hp n p le_rfl, iteratedDeriv_eq_zero_of_ge hw hq n q le_rfl,
      mul_zero, mul_zero, sub_zero, zero_sub, ← intervalIntegral.integral_neg] at h1
    rw [h1]
    have h2 : ∫ t in p..q, -(-(κ * (z - t) ^ (κ - 1)) * iteratedDeriv n w t) =
        κ * ∫ t in p..q, (z - t) ^ (κ - 1) * iteratedDeriv n w t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [h2, ih (κ - 1), Finset.prod_range_succ', ← mul_assoc]
    congr 1
    · rw [mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by push_cast; ring
      · simp
    · refine intervalIntegral.integral_congr fun t _ => ?_
      push_cast
      ring_nf

/-- The factor in `fracInt_iteratedDeriv_of_lt`. -/
noncomputable def fracFactor (β : ℝ) (n : ℕ) : ℝ :=
  (∏ i ∈ Finset.range n, (β - 1 - i)) / Real.Gamma β

theorem fracFactor_ne_zero {β : ℝ} (hβ : 0 < β) (hβ' : ∀ k : ℤ, β ≠ k) (n : ℕ) :
    fracFactor β n ≠ 0 := by
  refine div_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ h => hβ' (i + 1) ?_)
    (Real.Gamma_pos_of_pos hβ).ne'
  push_cast
  linarith

/-- The fractional integral at `z > q` of the `n`th derivative of a smooth function `w` that
vanishes outside of `(p, q)`. -/
theorem fracInt_iteratedDeriv_of_lt (β : ℝ) {p q z : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqz : q < z)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hp : ∀ x ≤ p, w x = 0) (hq : ∀ x ≥ q, w x = 0) (n : ℕ) :
    fracInt β (iteratedDeriv n w) z =
      fracFactor β n * ∫ t in p..q, (z - t) ^ (β - 1 - n) * w t := by
  rw [fracInt, riemannLiouvilleIntegral_def]
  have h1 : ∫ t in Ioo 0 z, ((z - t) ^ (β - 1) / Real.Gamma β) • iteratedDeriv n w t =
      ∫ t in Ioc p q, ((z - t) ^ (β - 1) / Real.Gamma β) • iteratedDeriv n w t := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (fun t ht => ⟨hp0.trans_lt ht.1, ht.2.trans_lt hqz⟩) fun t ht => ?_
    have h2 : iteratedDeriv n w t = 0 := by
      by_cases h3 : t ≤ p
      · exact iteratedDeriv_eq_zero_of_le hw hp n t h3
      · refine iteratedDeriv_eq_zero_of_ge hw hq n t ?_
        by_contra h4
        exact ht.2 ⟨not_le.1 h3, (not_le.1 h4).le⟩
    rw [h2, smul_zero]
  have h3 := integral_rpow_mul_iteratedDeriv hpq hqz hw hp hq n (β - 1)
  rw [h1, ← intervalIntegral.integral_of_le hpq, fracFactor, div_mul_eq_mul_div, ← h3,
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [smul_eq_mul]
  ring

/-- The fractional integral at `z ≤ p` of a function that vanishes on `(-∞, p]`. -/
theorem fracInt_eq_zero_of_le (β : ℝ) {p z : ℝ} (hzp : z ≤ p) {w : ℝ → ℝ}
    (hp : ∀ x ≤ p, w x = 0) : fracInt β w z = 0 := by
  have h1 : EqOn w 0 (Ioo 0 z) := fun t ht => hp t (ht.2.le.trans hzp)
  rw [fracInt, riemannLiouvilleIntegral_congr h1]
  exact riemannLiouvilleIntegral_zero _ _ _

/-! ### Fractional derivatives -/

/-- The least integer that is larger than `α ≥ 0`. -/
noncomputable def fracOrder (α : ℝ) : ℕ := ⌊α⌋₊ + 1

/-- The fractional derivative of order `α`: the fractional integral of order `m - α` of the `m`th
derivative, where `m` is the least integer that is larger than `α`. -/
noncomputable def fracDeriv (α : ℝ) (w : ℝ → ℝ) : ℝ → ℝ :=
  fracInt (fracOrder α - α) (iteratedDeriv (fracOrder α) w)

theorem fracOrder_sub_pos (α : ℝ) : 0 < (fracOrder α : ℝ) - α := by
  rw [fracOrder]
  push_cast
  linarith [Nat.lt_floor_add_one α]

theorem fracOrder_sub_ne {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) (k : ℤ) : (fracOrder α : ℝ) - α ≠ k :=
  fun h => hα (fracOrder α - k) (by push_cast; linarith)

variable {α : ℝ} {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (h : ∀ x ≤ 0, w x = 0)

include hw h

theorem contDiff_fracDeriv (hwc : HasCompactSupport w) : ContDiff ℝ ∞ (fracDeriv α w) :=
  (contDiff_fracInt (fracOrder_sub_pos α) (contDiff_iteratedDeriv hw _) (hwc.iteratedDeriv _)
    (iteratedDeriv_eq_zero_of_le hw h _)).1

theorem iteratedDeriv_fracDeriv (hwc : HasCompactSupport w) (i : ℕ) :
    iteratedDeriv i (fracDeriv α w) =
      fracInt (fracOrder α - α) (iteratedDeriv (fracOrder α + i) w) := by
  rw [fracDeriv, (contDiff_fracInt (fracOrder_sub_pos α) (contDiff_iteratedDeriv hw _)
    (hwc.iteratedDeriv _) (iteratedDeriv_eq_zero_of_le hw h _)).2 i, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, add_comm, Function.iterate_add,
    Function.comp_apply]

/-- The fractional integral of the fractional derivative of `w` is `w`. -/
theorem fracInt_fracDeriv (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) : fracInt α (fracDeriv α w) x = w x :=
  fracInt_fracInt_iteratedDeriv hα (fracOrder_sub_pos α) (by ring) hw h hx

end P0069
