module

public import Formalized.P0102.PlaneLift.Embedding
public import Formalized.P0102.PlaneLift.Generators
public import Formalized.P0102.PlaneLift.Local
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Archimedean absolute values of `K(X)`

Let `v` be an Archimedean absolute value of the family, with the embedding `τ` of `K` into `ℂ`,
the centre `a` and the radius `r` of the plane spanned by `u` and `w`. For a point `ζ` of the circle
with centre `-τ a` and radius `κ r`, the function `f ↦ ‖f(ζ)‖` is an absolute value on `K(X)`,
unless `ζ` is the image of an element of `K`; this happens for countably many `ζ` only. We integrate
over the circle with the measure of total mass `1` that is invariant under rotations. Then

* the integral of `log ‖ζ - τ c‖` is `log max (v (c + a)) (κ r)` (a case of Jensen's formula);
* a constant `c` has the absolute value `v c` at every point of the circle;
* `‖τ c + ζ τ d‖ ≤ v (c - a d) + κ r v d` at every point of the circle.

The points of all these circles form the measure space `Ω × ℝ`, where the second coordinate is the
angle.
-/

@[expose] public section

universe w

open MeasureTheory Polynomial

namespace P0102.PlaneLift

/-! ### The angles -/

/-- The measure of total mass `1` on the angles in `(0, 2π]`. -/
noncomputable def angleMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

instance : IsProbabilityMeasure angleMeasure := ⟨by
  rw [angleMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]⟩

theorem integral_angleMeasure (g : ℝ → ℝ) :
    ∫ θ, g θ ∂angleMeasure = (2 * Real.pi)⁻¹ * ∫ θ in (0)..(2 * Real.pi), g θ := by
  rw [angleMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by positivity), smul_eq_mul]

theorem integrable_angleMeasure {g : ℝ → ℝ}
    (h : IntervalIntegrable g volume 0 (2 * Real.pi)) : Integrable g angleMeasure :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 h).smul_measure
    ENNReal.ofReal_ne_top

/-- `log r + log⁺ (r⁻¹ x) = log max x r`. -/
theorem log_add_posLog {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    Real.log r + Real.posLog (r⁻¹ * x) = Real.log (max x r) := by
  have h0 : 0 ≤ r⁻¹ * x := by positivity
  rcases le_total x r with h | h
  · rw [max_eq_right h, (Real.posLog_eq_zero_iff _).2, add_zero]
    rw [abs_of_nonneg h0, inv_mul_le_one₀ hr]
    exact h
  · have hx' : 0 < x := hr.trans_le h
    rw [max_eq_left h, Real.posLog_eq_log, Real.log_mul (inv_ne_zero hr.ne') hx'.ne',
      Real.log_inv]
    · ring
    · rw [abs_of_nonneg h0, le_inv_mul_iff₀ hr, mul_one]
      exact h

/-- Jensen's formula on one circle, with a bound for the integral of the absolute value. -/
theorem circle_section (z y : ℂ) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun θ => Real.log ‖circleMap z r θ - y‖) volume 0 (2 * Real.pi) ∧
      ∫ θ, Real.log ‖circleMap z r θ - y‖ ∂angleMeasure = Real.log (max ‖z - y‖ r) ∧
      ∫ θ, ‖Real.log ‖circleMap z r θ - y‖‖ ∂angleMeasure ≤
        2 * Real.log 2 + 3 * |Real.log (max ‖z - y‖ r)| := by
  have h1 : CircleIntegrable (fun x => Real.log ‖x - y‖) z r :=
    MeromorphicOn.circleIntegrable_log_norm (fun _ _ => by fun_prop)
  have h1' : IntervalIntegrable (fun θ => Real.log ‖circleMap z r θ - y‖) volume 0
      (2 * Real.pi) := h1
  have h2 : ∫ θ, Real.log ‖circleMap z r θ - y‖ ∂angleMeasure = Real.log (max ‖z - y‖ r) := by
    rw [integral_angleMeasure, ← log_add_posLog hr (norm_nonneg _),
      ← circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne']
    rfl
  refine ⟨h1', h2, ?_⟩
  have hi := integrable_angleMeasure h1'
  set B := Real.posLog (r + ‖z - y‖) with hB
  have hle : ∫ θ, ‖Real.log ‖circleMap z r θ - y‖‖ ∂angleMeasure ≤
      ∫ θ, (2 * B - Real.log ‖circleMap z r θ - y‖) ∂angleMeasure := by
    refine integral_mono hi.norm ((integrable_const _).sub hi) fun θ => ?_
    have h3 : ‖circleMap z r θ - y‖ ≤ r + ‖z - y‖ := by
      have h4 : circleMap z r θ - y = (circleMap z r θ - z) + (z - y) := by ring
      rw [h4]
      refine (norm_add_le _ _).trans ?_
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
    have h5 := Real.posLog_le_posLog (by linarith [norm_nonneg (circleMap z r θ - y)]) h3
    have h6 := Real.abs_log_eq_posLog_add_posLog_inv ‖circleMap z r θ - y‖
    have h7 := Real.posLog_sub_posLog_inv (x := ‖circleMap z r θ - y‖)
    simp only [Real.norm_eq_abs]
    linarith
  rw [integral_sub (integrable_const _) hi, integral_const, h2, probReal_univ, one_smul] at hle
  have h8 : B ≤ Real.log 2 + |Real.log (max ‖z - y‖ r)| := by
    have h9 : r + ‖z - y‖ ≤ 2 * max ‖z - y‖ r := by
      linarith [le_max_left ‖z - y‖ r, le_max_right ‖z - y‖ r]
    have h10 := Real.posLog_le_posLog (by linarith [norm_nonneg (z - y)]) h9
    have h11 := Real.posLog_mul (x := 2) (y := max ‖z - y‖ r)
    have h12 : Real.posLog 2 = Real.log 2 := Real.posLog_eq_log (by norm_num)
    have h13 := Real.abs_log_eq_posLog_add_posLog_inv (max ‖z - y‖ r)
    have h14 := Real.posLog_nonneg (x := (max ‖z - y‖ r)⁻¹)
    linarith
  linarith [neg_abs_le (Real.log (max ‖z - y‖ r))]

/-! ### Polynomials and rational functions at a complex number -/

section Eval

variable {K : Type w} [Field K]

/-- The value of a polynomial over `K` at a complex number, with respect to a map `τ : K → ℂ`. -/
noncomputable def evalFun (τ : K → ℂ) (ζ : ℂ) (p : K[X]) : ℂ := p.sum fun i c => τ c * ζ ^ i

/-- The absolute value of the value of a rational function at a complex number. -/
noncomputable def evalAbs (τ : K → ℂ) (ζ : ℂ) (f : RatFunc K) : ℝ :=
  ‖evalFun τ ζ f.num‖ / ‖evalFun τ ζ f.denom‖

variable (τ : K →+* ℂ) (ζ : ℂ)

theorem evalAbs_eq (f : RatFunc K) : evalAbs τ ζ f = ‖RatFunc.eval τ ζ f‖ := by
  simp only [RatFunc.eval, norm_div, evalAbs, evalFun, Polynomial.eval₂_eq_sum]

theorem evalAbs_algebraMap (p : K[X]) :
    evalAbs τ ζ (algebraMap K[X] (RatFunc K) p) = ‖p.eval₂ τ ζ‖ := by
  rw [evalAbs, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  simp [evalFun, ← Polynomial.eval₂_eq_sum]

theorem evalAbs_C (c : K) : evalAbs τ ζ (RatFunc.C c) = ‖τ c‖ := by
  rw [← RatFunc.algebraMap_C, evalAbs_algebraMap, Polynomial.eval₂_C]

theorem evalAbs_X_sub_C (c : K) : evalAbs τ ζ (RatFunc.X - RatFunc.C c) = ‖ζ - τ c‖ := by
  rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_sub, evalAbs_algebraMap,
    Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]

theorem evalAbs_C_add_X_mul_C (c d : K) :
    evalAbs τ ζ (RatFunc.C c + RatFunc.X * RatFunc.C d) = ‖τ c + ζ * τ d‖ := by
  rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_mul,
    ← map_add, evalAbs_algebraMap, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]

variable {τ ζ} [IsAlgClosed K]

/-- If `ζ` is not in the image of `K`, then no polynomial over `K` different from `0` vanishes at
`ζ`. -/
theorem eval₂_ne_zero (hζ : ∀ c, ζ ≠ τ c) : ∀ p : K[X], p ≠ 0 → p.eval₂ τ ζ ≠ 0 := by
  refine polynomial_induction (fun c hc => ?_) fun c q _ h => ?_
  · rw [Polynomial.eval₂_C]
    exact (map_ne_zero τ).2 hc
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact mul_ne_zero (sub_ne_zero.2 (hζ c)) h

/-- If `ζ` is not in the image of `K`, then `f ↦ ‖f(ζ)‖` is an absolute value on `K(X)`. -/
theorem isAbsLike_evalAbs (hζ : ∀ c, ζ ≠ τ c) : IsAbsLike 2 (evalAbs τ ζ) := by
  have h0 := eval₂_ne_zero hζ
  refine ⟨?_, fun a ha => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [evalAbs_eq, RatFunc.eval_zero, norm_zero]
  · rw [evalAbs_eq, RatFunc.eval, norm_div]
    exact div_pos (norm_pos_iff.2 (h0 _ (RatFunc.num_ne_zero ha)))
      (norm_pos_iff.2 (h0 _ (RatFunc.denom_ne_zero a)))
  · rw [evalAbs_eq, evalAbs_eq, evalAbs_eq, RatFunc.eval_mul (hx := h0 _ (RatFunc.denom_ne_zero a))
      (hy := h0 _ (RatFunc.denom_ne_zero b)), norm_mul]
  · rw [evalAbs_eq, evalAbs_eq, evalAbs_eq, RatFunc.eval_add (hx := h0 _ (RatFunc.denom_ne_zero a))
      (hy := h0 _ (RatFunc.denom_ne_zero b))]
    refine (norm_add_le _ _).trans ?_
    linarith [le_max_left ‖RatFunc.eval τ ζ a‖ ‖RatFunc.eval τ ζ b‖,
      le_max_right ‖RatFunc.eval τ ζ a‖ ‖RatFunc.eval τ ζ b‖]

end Eval

/-! ### The circles of the Archimedean absolute values -/

variable {e : ℝ} {K : Type w} [Field K] {H : GVFHeight e K} (R : H.Repr) {m : ℕ}
  (u w : Fin m → K) (I₀ : K) (κ : ℝ)

/-- The point with the angle `ω.2` on the circle of the absolute value `ω.1`. -/
noncomputable def archPoint (ω : R.Ω × ℝ) : ℂ :=
  circleMap (-toComplex (R.abv ω.1) I₀ (center (R.abv ω.1) u w))
    (κ * radius (R.abv ω.1) u w) ω.2

/-- The absolute value of a rational function at a point of a circle. -/
noncomputable def archAbs (ω : R.Ω × ℝ) (f : RatFunc K) : ℝ :=
  evalAbs (toComplex (R.abv ω.1) I₀) (archPoint R u w I₀ κ ω) f

/-- The measure on the set of the points of the circles: the measure of the family on the
Archimedean absolute values, times the measure of total mass `1` on the angles in `(0, 2π]`. -/
noncomputable def archMeasure : Measure (R.Ω × ℝ) :=
  (R.ν.restrict R.arch).prod angleMeasure

theorem isFiniteMeasure_restrict_arch : IsFiniteMeasure (R.ν.restrict R.arch) :=
  ⟨by simpa using R.measure_arch_lt_top⟩

instance : IsFiniteMeasure (archMeasure R) := by
  have := isFiniteMeasure_restrict_arch R
  unfold archMeasure
  infer_instance

theorem measureReal_archMeasure_univ : (archMeasure R).real Set.univ = H.rho := by
  rw [← R.measureReal_arch]
  simp [archMeasure, Measure.real, ← Set.univ_prod_univ]

/-- The integral of a function that does not depend on the angle. -/
theorem integral_archMeasure_fst {g : R.Ω → ℝ} (hg : IntegrableOn g R.arch R.ν) :
    Integrable (fun ω : R.Ω × ℝ => g ω.1) (archMeasure R) ∧
      ∫ ω, g ω.1 ∂archMeasure R = ∫ v in R.arch, g v ∂R.ν := by
  have := isFiniteMeasure_restrict_arch R
  refine ⟨Integrable.comp_fst hg angleMeasure, ?_⟩
  rw [archMeasure, integral_fun_fst, probReal_univ, one_smul]

theorem ae_fst_mem_arch : ∀ᵐ ω ∂archMeasure R, ω.1 ∈ R.arch :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem R.measurableSet_arch)

theorem measurable_toComplex (c : K) : Measurable fun v : R.Ω => toComplex (R.abv v) I₀ c := by
  have h : ∀ c : K, Measurable fun v : R.Ω => reFun (R.abv v) c := fun c =>
    ((((R.measurable_abv (c + 1)).pow_const 2).sub ((R.measurable_abv c).pow_const 2)).sub_const
      1).div_const 2
  exact Complex.measurableEquivRealProd.symm.measurable.comp ((h c).prodMk (h (I₀ * c)).neg)

theorem measurable_archPoint : Measurable (archPoint R u w I₀ κ) := by
  have h1 : Measurable fun ω : R.Ω × ℝ => -toComplex (R.abv ω.1) I₀ (center (R.abv ω.1) u w) :=
    ((R.measurable_comp_center u w (φ := fun v c => toComplex (R.abv v) I₀ c)
      (measurable_toComplex R I₀)).comp measurable_fst).neg
  have h2 : Measurable fun ω : R.Ω × ℝ => ((κ * radius (R.abv ω.1) u w : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (((R.measurable_radius u w).comp measurable_fst).const_mul κ)
  have h3 : Measurable fun ω : R.Ω × ℝ => Complex.exp (ω.2 * Complex.I) :=
    (by fun_prop : Continuous fun θ : ℝ => Complex.exp (θ * Complex.I)).measurable.comp
      measurable_snd
  exact h1.add (h2.mul h3)

variable {u w I₀ κ}

/-- Almost no point of the circles is the image of an element of `K`. -/
theorem ae_archPoint_ne [Countable K] (h : LinearIndependent K ![u, w]) (hκ : 0 < κ) :
    ∀ᵐ ω ∂archMeasure R, ∀ c : K, archPoint R u w I₀ κ ω ≠ toComplex (R.abv ω.1) I₀ c := by
  rw [ae_all_iff]
  intro c
  have hs : MeasurableSet {ω : R.Ω × ℝ | archPoint R u w I₀ κ ω = toComplex (R.abv ω.1) I₀ c} :=
    measurableSet_eq_fun (measurable_archPoint R u w I₀ κ)
      ((measurable_toComplex R I₀ c).comp measurable_fst)
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [archMeasure, Measure.measure_prod_null hs]
  refine .of_forall fun v => ?_
  have hr : κ * radius (R.abv v) u w ≠ 0 := (mul_pos hκ (radius_pos _ h)).ne'
  change angleMeasure _ = 0
  rw [angleMeasure, smul_apply, Measure.restrict_apply' measurableSet_Ioc,
    smul_eq_mul, mul_eq_zero]
  refine Or.inr (Set.Subsingleton.measure_zero ?_ _)
  intro θ₁ h₁ θ₂ h₂
  have hinj := injOn_circleMap_of_abs_sub_le
    (c := -toComplex (R.abv v) I₀ (center (R.abv v) u w)) hr
    (a := 0) (b := 2 * Real.pi) (by rw [zero_sub, abs_neg, abs_of_pos (by positivity)])
  rw [Set.uIoc_of_le (by positivity)] at hinj
  exact hinj h₁.2 h₂.2 (h₁.1.trans h₂.1.symm)

/-- At almost every point of the circles we have an absolute value on `K(X)` that extends the
absolute value of `K`, with an explicit bound for polynomials of degree at most `1`. -/
theorem ae_archAbs [Countable K] [IsAlgClosed K] (hI : I₀ * I₀ = -1)
    (h : LinearIndependent K ![u, w]) (hκ : 0 < κ) :
    ∀ᵐ ω ∂archMeasure R, IsAbsLike 2 (archAbs R u w I₀ κ ω) ∧
      (∀ c, archAbs R u w I₀ κ ω (RatFunc.C c) = R.abv ω.1 c) ∧
      ∀ c d, archAbs R u w I₀ κ ω (RatFunc.C c + RatFunc.X * RatFunc.C d) ≤
        R.abv ω.1 (c - center (R.abv ω.1) u w * d) +
          R.abv ω.1 d * (κ * radius (R.abv ω.1) u w) := by
  filter_upwards [ae_archPoint_ne R h hκ, ae_fst_mem_arch R] with ω hω hv
  obtain ⟨τ, hτ, hn⟩ := exists_ringHom_eq_toComplex hI (R.exists_ringHom_of_mem_arch hv)
  have e : toComplex (R.abv ω.1) I₀ = ⇑τ := funext fun c => (hτ c).symm
  have hζ : ∀ c, archPoint R u w I₀ κ ω ≠ τ c := fun c => by
    rw [hτ c]
    exact hω c
  have hr := mul_pos hκ (radius_pos (R.abv ω.1) h)
  unfold archAbs
  rw [e]
  refine ⟨isAbsLike_evalAbs hζ, fun c => by rw [evalAbs_C, hn], fun c d => ?_⟩
  rw [evalAbs_C_add_X_mul_C]
  have h1 : τ c + archPoint R u w I₀ κ ω * τ d = τ (c - center (R.abv ω.1) u w * d) +
      (archPoint R u w I₀ κ ω + τ (center (R.abv ω.1) u w)) * τ d := by
    rw [map_sub, map_mul]
    ring
  have h2 : ‖archPoint R u w I₀ κ ω + τ (center (R.abv ω.1) u w)‖ =
      κ * radius (R.abv ω.1) u w := by
    have h3 : archPoint R u w I₀ κ ω + τ (center (R.abv ω.1) u w) =
        circleMap 0 (κ * radius (R.abv ω.1) u w) ω.2 := by
      rw [← circleMap_sub_center, archPoint, e]
      ring
    rw [h3, norm_circleMap_zero, abs_of_pos hr]
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, h2, ← hn, ← hn]
  exact le_of_eq (by ring)

/-- Jensen's formula on the circles, integrated over the Archimedean absolute values. -/
theorem integral_log_archAbs_X_sub_C [Countable K] [IsAlgClosed K] (hI : I₀ * I₀ = -1)
    (h : LinearIndependent K ![u, w]) (hκ : 0 < κ) (c : K) :
    Integrable (fun ω => Real.log (archAbs R u w I₀ κ ω (RatFunc.X - RatFunc.C c)))
        (archMeasure R) ∧
      ∫ ω, Real.log (archAbs R u w I₀ κ ω (RatFunc.X - RatFunc.C c)) ∂archMeasure R =
        ∫ v in R.arch, Real.log (max (R.abv v (c + center (R.abv v) u w))
          (κ * radius (R.abv v) u w)) ∂R.ν := by
  have := isFiniteMeasure_restrict_arch R
  have hm := R.measurableSet_arch
  set F : R.Ω × ℝ → ℝ := fun ω =>
    Real.log ‖archPoint R u w I₀ κ ω - toComplex (R.abv ω.1) I₀ c‖ with hF
  have hFm : Measurable F := Real.measurable_log.comp
    ((measurable_archPoint R u w I₀ κ).sub ((measurable_toComplex R I₀ c).comp measurable_fst)).norm
  have heq : ∀ᵐ ω ∂archMeasure R,
      Real.log (archAbs R u w I₀ κ ω (RatFunc.X - RatFunc.C c)) = F ω := by
    filter_upwards [ae_fst_mem_arch R] with ω hv
    obtain ⟨τ, hτ, hn⟩ := exists_ringHom_eq_toComplex hI (R.exists_ringHom_of_mem_arch hv)
    have e : toComplex (R.abv ω.1) I₀ = ⇑τ := funext fun c => (hτ c).symm
    simp only [hF, archAbs]
    rw [e, evalAbs_X_sub_C]
  -- the sections
  have hsec : ∀ v ∈ R.arch,
      IntervalIntegrable (fun θ => F (v, θ)) volume 0 (2 * Real.pi) ∧
      ∫ θ, F (v, θ) ∂angleMeasure = Real.log (max (R.abv v (c + center (R.abv v) u w))
          (κ * radius (R.abv v) u w)) ∧
      ∫ θ, ‖F (v, θ)‖ ∂angleMeasure ≤ 2 * Real.log 2 +
        3 * |Real.log (max (R.abv v (c + center (R.abv v) u w))
          (κ * radius (R.abv v) u w))| := by
    intro v hv
    obtain ⟨τ, hτ, hn⟩ := exists_ringHom_eq_toComplex hI (R.exists_ringHom_of_mem_arch hv)
    have h1 : ‖-toComplex (R.abv v) I₀ (center (R.abv v) u w) - toComplex (R.abv v) I₀ c‖ =
        R.abv v (c + center (R.abv v) u w) := by
      rw [← hτ, ← hτ, hn, ← norm_neg, map_add]
      ring_nf
    have h2 := circle_section (-toComplex (R.abv v) I₀ (center (R.abv v) u w))
      (toComplex (R.abv v) I₀ c) (mul_pos hκ (radius_pos (R.abv v) h))
    rw [h1] at h2
    exact h2
  have hL := R.integrableOn_log_max h hκ c
  have hint : Integrable F (archMeasure R) := by
    rw [archMeasure, integrable_prod_iff hFm.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' hm).2 (.of_forall fun v hv =>
      integrable_angleMeasure (hsec v hv).1), ?_⟩
    refine Integrable.mono' ((integrable_const (2 * Real.log 2)).add (hL.abs.const_mul 3))
      (hFm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    refine (ae_restrict_iff' hm).2 (.of_forall fun v hv => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun θ => norm_nonneg _)]
    exact (hsec v hv).2.2
  refine ⟨hint.congr (heq.mono fun ω hω => hω.symm), ?_⟩
  rw [integral_congr_ae heq, archMeasure, integral_prod _ hint]
  exact setIntegral_congr_fun hm fun v hv => (hsec v hv).2.1

end P0102.PlaneLift
