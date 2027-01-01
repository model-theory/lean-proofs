module

public import Formalized.P0069.Full.Conditions
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

/-!
# Two families of integrals

We apply `IntegralCondition.exists_generic_eq` to two families of integrals.

* The fractional integral of order `α` on an interval `[c, d]` with `0 < c ≤ d ≤ 1`, where `α > 0`
  is not an integer (`exists_generic_fracInt_eq`).
* The integral `∫ t in 0..1, f (y / (1 + y * t ^ 2))` for `1 / 2 < c ≤ y ≤ d ≤ 1`
  (`exists_generic_integral_eq`). If `f` vanishes on `(-∞, 1 / 2]`, then this is the product of
  `Γ(1 / 2) * √y / 2` and the fractional integral of order `1 / 2` at `y` of the function
  `u ↦ u ^ (-3 / 2) * f u` (`integral_eq_fracInt_half`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace P0069

/-! ### Fractional integrals -/

/-- Fractional integrals as an example of `IntegralCondition`. -/
noncomputable def fracCondition {α : ℝ} (hα : 0 < α) {c d : ℝ} (hd : d ≤ 1) :
    IntegralCondition c d where
  S := fun y => Ioo 0 y
  θ := fun y t => (y - t) ^ (α - 1) / Real.Gamma α
  p := fun _ t => t
  measurableSet := fun _ _ => measurableSet_Ioo
  integrableOn := fun y _ => by
    have h1 := ContinuousOn.riemannLiouvilleIntegrable (a := 0) (x := y) (f := fun _ => (1 : ℝ)) hα
      continuousOn_const
    rw [riemannLiouvilleIntegrable_iff] at h1
    simpa using h1
  continuousOn := fun _ _ => continuousOn_id
  mapsTo := fun _ hy _ ht => ⟨ht.1.le, ht.2.le.trans (hy.2.trans hd)⟩

theorem fracCondition_apply {α : ℝ} (hα : 0 < α) {c d : ℝ} (hd : d ≤ 1) (f : ℝ → ℝ) (y : ℝ) :
    (fracCondition hα hd (c := c)).apply f y = fracInt α f y := rfl

/-- The fractional integrals of polynomials are smooth on `(0, ∞)`. -/
theorem contDiffAt_fracInt_polynomial {α : ℝ} (hα : 0 < α) (w : Polynomial ℝ) :
    ∀ x > 0, ContDiffAt ℝ ∞ (fracInt α fun x => w.eval x) x := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x hx
    refine ((hp x hx).add (hq x hx)).congr_of_eventuallyEq (.of_forall fun y => ?_)
    have h1 (p : Polynomial ℝ) : RiemannLiouvilleIntegrable α 0 (fun x => p.eval x) y :=
      ContinuousOn.riemannLiouvilleIntegrable hα (Polynomial.continuous p).continuousOn
    simpa only [Polynomial.eval_add] using! riemannLiouvilleIntegral_add (h1 p) (h1 q)
  | monomial n a =>
    intro x hx
    have h1 : fracInt α (fun x => (Polynomial.monomial n a).eval x) =
        fun y => a * riemannLiouvilleIntegral α 0 (fun t : ℝ => (t - 0) ^ (n : ℝ)) y := by
      funext y
      rw [← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]
      refine riemannLiouvilleIntegral_congr fun t _ => ?_
      simp
    rw [h1]
    exact contDiffAt_const.mul (contDiffAt_riemannLiouvilleIntegral_sub_rpow hα
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) hx)

/-- **Generic functions with a given fractional integral.** -/
theorem exists_generic_fracInt_eq {α : ℝ} (hα : 0 < α) (hα' : ∀ k : ℤ, α ≠ k) {c d : ℝ} (hc : 0 < c)
    (hcd : c ≤ d) (hd : d ≤ 1) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f), (GenericJets.JetData.ofUnit f hf).IsGeneric ∧
      ∀ x ∈ Icc c d, fracInt α f x = φ x :=
  (fracCondition hα hd).exists_generic_eq hα hα' le_rfl hc hcd (μ := 1) (M := 1)
    (fun _ _ => contDiffAt_const) (fun _ _ => one_ne_zero) (fun _ _ => contDiffAt_const)
    (fun _ _ => one_ne_zero) (fun g _ _ y _ => by
      rw [mul_one, Pi.one_apply, one_mul, fracCondition_apply])
    (fun w x hx => contDiffAt_fracInt_polynomial hα w x hx) hφ

/-! ### The integral of Theorem 1.3 -/

/-- The argument of the function under the integral. -/
theorem div_mem_Icc {y t : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) : y / (1 + y * t ^ 2) ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 < 1 + y * t ^ 2 := by positivity
  exact ⟨by positivity, (div_le_one h1).2 (hy1.trans (le_add_of_nonneg_right (by positivity)))⟩

/-- The integrals `∫ t in 0..1, f (y / (1 + y * t ^ 2))` as an example of `IntegralCondition`. -/
noncomputable def halfCondition {c d : ℝ} (hc : 0 < c) (hd : d ≤ 1) : IntegralCondition c d where
  S := fun _ => Ioo 0 1
  θ := fun _ _ => 1
  p := fun y t => y / (1 + y * t ^ 2)
  measurableSet := fun _ _ => measurableSet_Ioo
  integrableOn := fun _ _ => integrableOn_const (by simp)
  continuousOn := fun y hy => by
    have hy0 : 0 < y := hc.trans_le hy.1
    exact (continuous_const.div (by fun_prop) fun t => by positivity).continuousOn
  mapsTo := fun _ hy _ _ => div_mem_Icc (hc.trans_le hy.1) (hy.2.trans hd)

theorem halfCondition_apply {c d : ℝ} (hc : 0 < c) (hd : d ≤ 1) (f : ℝ → ℝ) (y : ℝ) :
    (halfCondition hc hd).apply f y = ∫ t in (0 : ℝ)..1, f (y / (1 + y * t ^ 2)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp only [IntegralCondition.apply, halfCondition, one_mul]

/-- The change of variables `u = y / (1 + y * t ^ 2)`. -/
theorem image_Ioo_eq {y : ℝ} (hy : 0 < y) :
    (fun t : ℝ => y / (1 + y * t ^ 2)) '' Ioo 0 1 = Ioo (y / (1 + y)) y := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    have h2 : 0 < t ^ 2 := by have := ht.1; positivity
    constructor
    · exact div_lt_div_of_pos_left hy (by positivity) (by nlinarith)
    · exact div_lt_self hy (by nlinarith [mul_pos hy h2])
  · rintro ⟨h1, h2⟩
    have hu : 0 < u := lt_trans (by positivity) h1
    have h3 : 0 < 1 / u - 1 / y := sub_pos.2 (one_div_lt_one_div_of_lt hu h2)
    refine ⟨√(1 / u - 1 / y), ⟨Real.sqrt_pos.2 h3, ?_⟩, ?_⟩
    · rw [Real.sqrt_lt' one_pos]
      have h4 : 1 / u < (1 + y) / y := by
        rw [div_lt_div_iff₀ hu hy]
        rw [div_lt_iff₀ (by positivity)] at h1
        linarith
      have h5 : (1 + y) / y = 1 / y + 1 := by field_simp
      rw [one_pow]
      linarith
    · simp only
      rw [Real.sq_sqrt h3.le]
      field_simp
      ring

/-- If `g` vanishes on `(-∞, 1 / 2]`, then the integral of Theorem 1.3 is a fractional integral of
order `1 / 2`, up to factors. -/
theorem integral_eq_fracInt_half {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) {g : ℝ → ℝ}
    (hg : ∀ x ≤ 1 / 2, g x = 0) :
    ∫ t in Ioo (0 : ℝ) 1, g (y / (1 + y * t ^ 2)) * (y / (1 + y * t ^ 2)) ^ (3 / 2 : ℝ) =
      √y * Real.Gamma (1 / 2) / 2 * fracInt (1 / 2) g y := by
  have hpos (t : ℝ) : 0 < 1 + y * t ^ 2 := by positivity
  have h1 := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    (f := fun t => y / (1 + y * t ^ 2)) (f' := fun t => -(2 * y ^ 2 * t / (1 + y * t ^ 2) ^ 2))
    measurableSet_Ioo (fun t _ => ?_) (fun s hs t ht hst => ?_)
    (fun u => (y - u) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2) * g u)
  · have h2 : fracInt (1 / 2) g y =
        ∫ u in (fun t : ℝ => y / (1 + y * t ^ 2)) '' Ioo 0 1,
          (y - u) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2) * g u := by
      rw [image_Ioo_eq hy, fracInt, riemannLiouvilleIntegral_def]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (fun u hu => ⟨lt_trans (by positivity) hu.1, hu.2⟩) fun u hu => ?_
      have h3 : u ≤ y / (1 + y) := by
        by_contra h3
        exact hu.2 ⟨not_le.1 h3, hu.1.2⟩
      have h4 : y / (1 + y) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        linarith
      rw [hg u (h3.trans h4), smul_zero]
    rw [h2, h1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have hq := Real.sqrt_pos.2 (hpos t)
    have hr := Real.sqrt_pos.2 hy
    have hq2 : √(1 + y * t ^ 2) ^ 2 = 1 + y * t ^ 2 := Real.sq_sqrt (hpos t).le
    have hr2 : √y ^ 2 = y := Real.sq_sqrt hy.le
    set q := √(1 + y * t ^ 2)
    set r := √y
    have h3 : y / (1 + y * t ^ 2) = (r / q) ^ 2 := by rw [div_pow, hq2, hr2]
    have h4 : y - y / (1 + y * t ^ 2) = (y * t / q) ^ 2 := by
      rw [div_pow, hq2]
      field_simp
      ring
    have h5 {x : ℝ} (hx : 0 < x) : (x ^ 2) ^ ((1 / 2 : ℝ) - 1) = x⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_neg_one]
      norm_num
    have h6 {x : ℝ} (hx : 0 < x) : (x ^ 2) ^ (3 / 2 : ℝ) = x ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_natCast]
      norm_num
    have h7 : |-(2 * y ^ 2 * t / (1 + y * t ^ 2) ^ 2)| = 2 * y ^ 2 * t / (q ^ 2) ^ 2 := by
      rw [abs_neg, abs_of_pos (by positivity), hq2]
    have hG := (Real.Gamma_pos_of_pos (one_half_pos (α := ℝ))).ne'
    simp only [smul_eq_mul]
    rw [h7, h4, h5 (by positivity)]
    conv_lhs => rw [h3, h6 (by positivity), ← h3]
    have h8 : (r / q) ^ 3 = r * (Real.Gamma (1 / 2) / 2 * (2 * y ^ 2 * t / (q ^ 2) ^ 2 *
        ((y * t / q)⁻¹ / Real.Gamma (1 / 2)))) := by
      rw [← hr2]
      field_simp
    rw [h8]
    ring
  · have h2 := (hasDerivAt_const t y).div ((((hasDerivAt_id t).pow 2).const_mul y).const_add 1)
      (hpos t).ne'
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    simp only [id, Pi.pow_apply]
    have := (hpos t).ne'
    field_simp
    ring
  · simp only at hst
    rw [div_eq_div_iff (hpos s).ne' (hpos t).ne'] at hst
    have h2 : s ^ 2 = t ^ 2 := by
      have h3 := mul_left_cancel₀ hy.ne' hst
      exact (mul_left_cancel₀ hy.ne' (add_left_cancel h3)).symm
    exact (pow_left_inj₀ hs.1.le ht.1.le two_ne_zero).1 h2

/-- The integrals of polynomials are smooth. -/
theorem contDiffAt_integral_polynomial (w : Polynomial ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in (0 : ℝ)..1, w.eval (y / (1 + y * t ^ 2))) x := by
  refine ContDiffOn.contDiffAt (s := Ioi 0) ?_ (Ioi_mem_nhds hx)
  refine ContDiffOn.parametric_intervalIntegral (n := ⊤)
    (f := fun y t => w.eval (y / (1 + y * t ^ 2))) isOpen_Ioi fun p hp => ?_
  have hp1 : 0 < p.1 := hp.1
  have hw : ContDiff ℝ ∞ fun x => w.eval x := by simpa using w.contDiff_aeval (𝕜 := ℝ) (n := ∞)
  refine ContDiffAt.contDiffWithinAt ?_
  refine hw.contDiffAt.comp p (ContDiffAt.div (by fun_prop) (by fun_prop) ?_)
  positivity

/-- **Generic functions with a given integral of the form in Theorem 1.3.** -/
theorem exists_generic_integral_eq {c d : ℝ} (hc : 1 / 2 < c) (hcd : c ≤ d) (hd : d ≤ 1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    ∃ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f), (GenericJets.JetData.ofUnit f hf).IsGeneric ∧
      ∀ y ∈ Icc c d, ∫ t in (0 : ℝ)..1, f (y / (1 + y * t ^ 2)) = φ y := by
  have hG := Real.Gamma_pos_of_pos (one_half_pos (α := ℝ))
  have hc0 : 0 < c := by linarith
  suffices h0 : ∃ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f), (GenericJets.JetData.ofUnit f hf).IsGeneric ∧
      ∀ y ∈ Icc c d, (halfCondition hc0 hd).apply f y = φ y by
    obtain ⟨f, hf, hgen, h⟩ := h0
    exact ⟨f, hf, hgen, fun y hy => by rw [← halfCondition_apply hc0 hd, h y hy]⟩
  refine (halfCondition hc0 hd).exists_generic_eq (α := 1 / 2) (a := 1 / 2)
    (μ := fun u => u ^ (3 / 2 : ℝ)) (M := fun y => √y * Real.Gamma (1 / 2) / 2) (by norm_num)
    (fun k hk => ?_) (by norm_num) hc hcd (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) (fun g _ ⟨a', ha', hg⟩ y hy => ?_) (fun w x hx => ?_) hφ
  · have h1 : (2 * k : ℤ) = 1 := by
      have : (2 * k : ℝ) = 1 := by rw [← hk]; norm_num
      exact_mod_cast this
    omega
  · have hx0 : (x : ℝ) ≠ 0 := by
      have : (1 / 2 : ℝ) < x := hx
      linarith
    exact Real.contDiffAt_rpow_const_of_ne hx0
  · have hx0 : 0 < x := lt_trans (by norm_num) hx
    positivity
  · have hx0 : x ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx).ne'
    exact ((Real.contDiffAt_sqrt (n := ∞) hx0).mul contDiffAt_const).div_const 2
  · have hx0 : 0 < x := lt_trans (by norm_num) hx
    positivity
  · have hy0 : 0 < y := hc0.trans_le hy.1
    have h1 := integral_eq_fracInt_half hy0 (hy.2.trans hd) (g := g) fun x hx => hg x (by linarith)
    simpa only [IntegralCondition.apply, halfCondition, one_mul, Pi.mul_apply] using h1
  · refine (contDiffAt_integral_polynomial w (lt_trans (by norm_num) hx)).congr_of_eventuallyEq
      (.of_forall fun y => ?_)
    exact halfCondition_apply hc0 hd _ y

end P0069
