module

public import Formalized.P0069.Full.Jets
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Generic functions with given integrals

Let `[c, d]` be an interval. We consider integrals

    T f y = ∫ t in S y, θ y t * f (p y t)   (c ≤ y ≤ d)

that depend only on the values of `f` on `[0, 1]` (`P0069.IntegralCondition`). If the space of all
smooth functions `e` with compact support and `T e = 0` contains functions with arbitrary jets at
finitely many points of `[0, 1]`, then for every smooth function `f₀` there is a generic function
`f` with `T f = T f₀` (`IntegralCondition.exists_generic`). Generic means that the restriction of
`f` to `[0, 1]` generates an o-minimal and polynomially bounded structure.

This is so if `T` is, up to factors, a fractional integral of an order `α > 0` that is not an
integer (`IntegralCondition.exists_generic_eq`). Then `T f` can be any given smooth function.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace P0069

/-- Integrals of the form `∫ t in S y, θ y t * f (p y t)` for `c ≤ y ≤ d`, where the values of `p`
are in `[0, 1]`. -/
structure IntegralCondition (c d : ℝ) where
  /-- The domain of integration. -/
  S : ℝ → Set ℝ
  /-- The weight. -/
  θ : ℝ → ℝ → ℝ
  /-- The argument of the function under the integral. -/
  p : ℝ → ℝ → ℝ
  measurableSet : ∀ y ∈ Icc c d, MeasurableSet (S y)
  integrableOn : ∀ y ∈ Icc c d, IntegrableOn (θ y) (S y)
  continuousOn : ∀ y ∈ Icc c d, ContinuousOn (p y) (S y)
  mapsTo : ∀ y ∈ Icc c d, ∀ t ∈ S y, p y t ∈ Icc (0 : ℝ) 1

namespace IntegralCondition

variable {c d : ℝ} (T : IntegralCondition c d)

/-- The value of the integral. -/
noncomputable def apply (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ t in T.S y, T.θ y t * f (T.p y t)

variable {T} {y : ℝ} (hy : y ∈ Icc c d)

include hy

theorem aestronglyMeasurable {f : ℝ → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable (fun t => f (T.p y t)) (volume.restrict (T.S y)) :=
  (hf.comp_continuousOn (T.continuousOn y hy)).aestronglyMeasurable (T.measurableSet y hy)

theorem integrable_mul {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun t => T.θ y t * f (T.p y t)) (T.S y) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn (s := Icc (0 : ℝ) 1)
  exact Integrable.mul_bdd (c := C) (T.integrableOn y hy) (T.aestronglyMeasurable hy hf)
    ((ae_restrict_iff' (T.measurableSet y hy)).2 (.of_forall fun t ht => hC _ (T.mapsTo y hy t ht)))

/-- The integral depends only on the values on `[0, 1]`. -/
theorem apply_congr {f g : ℝ → ℝ} (h : EqOn f g (Icc 0 1)) : T.apply f y = T.apply g y :=
  setIntegral_congr_fun (T.measurableSet y hy) fun t ht => by
    simp only [h (T.mapsTo y hy t ht)]

theorem apply_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    T.apply (f + g) y = T.apply f y + T.apply g y := by
  rw [apply, apply, apply, ← integral_add (T.integrable_mul hy hf) (T.integrable_mul hy hg)]
  simp only [Pi.add_apply, mul_add]

omit hy in
theorem apply_smul (r : ℝ) (f : ℝ → ℝ) : T.apply (r • f) y = r * T.apply f y := by
  rw [apply, apply, ← integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The integral of a series that converges uniformly. -/
theorem apply_tsum {g : ℕ → ℝ → ℝ} (hg : ∀ k, Continuous (g k))
    (hb : ∀ k x, |g k x| ≤ (1 / 2) ^ k) :
    T.apply (fun x => ∑' k, g k x) y = ∑' k, T.apply (g k) y := by
  have h1 (k : ℕ) := T.integrable_mul hy (hg k)
  have h2 : Summable fun k => ∫ t in T.S y, ‖T.θ y t * g k (T.p y t)‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun t => norm_nonneg _) (fun k => ?_)
      (summable_geometric_two.mul_right (∫ t in T.S y, ‖T.θ y t‖))
    rw [← integral_const_mul]
    refine integral_mono (h1 k).norm ((T.integrableOn y hy).norm.const_mul _) fun t => ?_
    simp only [norm_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hb k _) (norm_nonneg _)
  have h3 := hasSum_integral_of_summable_integral_norm h1 h2
  refine Eq.trans ?_ h3.tsum_eq.symm
  simp only [apply, tsum_mul_left]

omit hy

variable (T) in
/-- The smooth functions with compact support whose integrals are zero. -/
def ker : Submodule ℝ (ℝ → ℝ) where
  carrier := {e | ContDiff ℝ ∞ e ∧ HasCompactSupport e ∧ ∀ y ∈ Icc c d, T.apply e y = 0}
  add_mem' := fun he hg => ⟨he.1.add hg.1, he.2.1.add hg.2.1, fun y hy => by
    rw [T.apply_add hy he.1.continuous hg.1.continuous, he.2.2 y hy, hg.2.2 y hy, add_zero]⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, fun y _ => by simp [apply]⟩
  smul_mem' := fun r e he => ⟨contDiff_const.smul he.1, he.2.1.smul_left, fun y hy => by
    rw [apply_smul, he.2.2 y hy, mul_zero]⟩

/-- If the functions in `T.ker` have arbitrary jets at finitely many points of `[0, 1]`, then for
every smooth function `f₀` there is a generic function with the same integrals. -/
theorem exists_generic (hjet : ∀ (N h : ℕ) (z : Fin N → ℝ), Function.Injective z →
      (∀ t, z t ∈ Icc (0 : ℝ) 1) → ∀ y : Fin N × Fin h → ℝ,
        ∃ e ∈ T.ker, ∀ s : Fin N × Fin h, iteratedDeriv s.2 e (z s.1) = y s)
    {f₀ : ℝ → ℝ} (hf₀ : ContDiff ℝ ∞ f₀) :
    ∃ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f), (GenericJets.JetData.ofUnit f hf).IsGeneric ∧
      ∀ y ∈ Icc c d, T.apply f y = T.apply f₀ y := by
  obtain ⟨g, f, hf, hg, hgb, hfg, hgen⟩ := GenericJets.exists_isGeneric_add_tsum (E := T.ker)
    (fun e (he : e ∈ T.ker) => ⟨he.1, he.2.1⟩) hjet hf₀
  refine ⟨f, hf, hgen, fun y hy => ?_⟩
  have hgc (k : ℕ) : Continuous (g k) := (hg k).1.continuous
  have h1 : Continuous fun x => ∑' k, g k x :=
    continuous_tsum hgc summable_geometric_two fun k x => hgb k x
  rw [show f = f₀ + fun x => ∑' k, g k x from funext hfg, T.apply_add hy hf₀.continuous h1,
    T.apply_tsum hy hgc hgb]
  simp [(hg _).2.2 y hy]

end IntegralCondition

/-! ### Cutoff functions -/

/-- The product of a smooth function that vanishes on `(-∞, a']` and a function that is smooth on
`(a, ∞)`, where `a < a'`. -/
theorem contDiff_mul_of_forall_gt {ψ F : ℝ → ℝ} {a a' : ℝ} (haa' : a < a') (hψ : ContDiff ℝ ∞ ψ)
    (h0 : ∀ x ≤ a', ψ x = 0) (hF : ∀ x > a, ContDiffAt ℝ ∞ F x) : ContDiff ℝ ∞ (ψ * F) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : a < x
  · exact hψ.contDiffAt.mul (hF x hx)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ((not_lt.1 hx).trans_lt haa')] with y hy
    rw [Pi.mul_apply, h0 y (le_of_lt hy), zero_mul]

/-- A smooth function with compact support in `[a', ∞)` that is equal to a given function on
`[c, d]`. -/
theorem exists_contDiff_eqOn_Icc {F : ℝ → ℝ} {a a' c d : ℝ} (haa' : a < a') (ha'c : a' < c)
    (hcd : c ≤ d) (hF : ∀ x > a, ContDiffAt ℝ ∞ F x) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x ≤ a', v x = 0) ∧
      ∀ x ∈ Icc c d, v x = F x := by
  let b : ContDiffBump ((c + d) / 2) :=
    ⟨(d - c) / 2 + (c - a') / 2, (d - c) / 2 + (c - a'), by linarith, by linarith⟩
  have hb0 (x : ℝ) (hx : x ≤ a') : b x = 0 := b.zero_of_le_dist (by
    rw [Real.dist_eq, abs_sub_comm]
    change (d - c) / 2 + (c - a') ≤ _
    exact le_trans (by linarith) (le_abs_self _))
  refine ⟨b * F, contDiff_mul_of_forall_gt haa' b.contDiff hb0 hF, b.hasCompactSupport.mul_right,
    fun x hx => by rw [Pi.mul_apply, hb0 x hx, zero_mul], fun x hx => ?_⟩
  rw [Pi.mul_apply, b.one_of_mem_closedBall, one_mul]
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -((d - c) / 2 + (c - a') / 2) ≤ _ ∧ _ ≤ (d - c) / 2 + (c - a') / 2
  constructor <;> linarith [hx.1, hx.2]

/-- A smooth function with compact support that is `1` near all points of `[0, 1]`. -/
theorem exists_cutoff : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    ∀ x ∈ Icc (0 : ℝ) 1, χ =ᶠ[𝓝 x] 1 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x hx => b.eventuallyEq_one_of_mem_ball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  change -1 < _ ∧ _ < 1
  constructor <;> linarith [hx.1, hx.2]

/-! ### Integrals that are fractional integrals up to factors -/

/-- **Generic functions with given integrals.** Let `0 ≤ a < c ≤ d`, and let `α > 0` be a number
that is not an integer. Suppose that for all continuous functions `g` that vanish on `(-∞, a']` for
some `a' > a` the integrals `T (g * μ)` are the products of `M` and the fractional integrals of
order `α` of `g`. Here `μ` and `M` are functions that are smooth and different from zero on
`(a, ∞)`. Suppose also that the integrals of polynomials are smooth functions. Then for every
smooth function `φ` there is a generic function `f` with `T f = φ` on `[c, d]`. -/
theorem IntegralCondition.exists_generic_eq {c d : ℝ} (T : IntegralCondition c d) {α a : ℝ}
    (hα : 0 < α) (hα' : ∀ k : ℤ, α ≠ k) (ha : 0 ≤ a) (hac : a < c) (hcd : c ≤ d) {μ M : ℝ → ℝ}
    (hμ : ∀ x > a, ContDiffAt ℝ ∞ μ x) (hμ0 : ∀ x > a, μ x ≠ 0)
    (hM : ∀ x > a, ContDiffAt ℝ ∞ M x) (hM0 : ∀ x > a, M x ≠ 0)
    (hT : ∀ g : ℝ → ℝ, Continuous g → (∃ a' > a, ∀ x ≤ a', g x = 0) → ∀ y ∈ Icc c d,
      T.apply (g * μ) y = M y * fracInt α g y)
    (hpoly : ∀ w : Polynomial ℝ, ∀ x > a, ContDiffAt ℝ ∞ (T.apply fun x => w.eval x) x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f), (GenericJets.JetData.ofUnit f hf).IsGeneric ∧
      ∀ y ∈ Icc c d, T.apply f y = φ y := by
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_cutoff
  have hχ1' : ∀ x ∈ Icc (0 : ℝ) 1, χ x = 1 := fun x hx => (hχ1 x hx).self_of_nhds
  -- the product of `μ` and the fractional derivative of a function `v`
  have key {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) {a' : ℝ} (haa' : a < a')
      (hva : ∀ x ≤ a', v x = 0) : ContDiff ℝ ∞ (fracDeriv α v * μ) ∧
        (∀ x ≤ a', fracDeriv α v x = 0) ∧
        ∀ y ∈ Icc c d, T.apply (fracDeriv α v * μ) y = M y * v y := by
    have hv0 : ∀ x ≤ 0, v x = 0 := fun x hx => hva x (by linarith)
    have h1 := contDiff_fracDeriv (α := α) hv hv0 hvc
    have h2 : ∀ x ≤ a', fracDeriv α v x = 0 := fun x hx =>
      fracInt_eq_zero_of_le _ hx (iteratedDeriv_eq_zero_of_le hv hva _)
    refine ⟨contDiff_mul_of_forall_gt haa' h1 h2 hμ, h2, fun y hy => ?_⟩
    rw [hT _ h1.continuous ⟨a', haa', h2⟩ y hy,
      fracInt_fracDeriv hv hv0 hα (ha.trans (hac.le.trans hy.1))]
  have hcut {e : ℝ → ℝ} (y) (hy : y ∈ Icc c d) : T.apply (χ * e) y = T.apply e y :=
    T.apply_congr hy fun x hx => by rw [Pi.mul_apply, hχ1' x hx, one_mul]
  -- arbitrary jets
  have hjet (N h : ℕ) (z : Fin N → ℝ) (hz : Function.Injective z)
      (hzI : ∀ t, z t ∈ Icc (0 : ℝ) 1) (y : Fin N × Fin h → ℝ) :
      ∃ e ∈ T.ker, ∀ s : Fin N × Fin h, iteratedDeriv s.2 e (z s.1) = y s := by
    refine exists_jet_eq (d := d) hα hα' ha hac hμ hμ0 (fun e (he : e ∈ T.ker) => he.1)
      (fun v hv hvc ⟨a', haa', hva⟩ hvJ => ?_) (fun w a' haa' ha'c => ?_) hz hzI y
    · obtain ⟨h3, -, h4⟩ := key hv hvc haa' hva
      refine ⟨χ * (fracDeriv α v * μ), ⟨hχ.mul h3, hχc.mul_right, fun y hy => ?_⟩, fun x hx => ?_⟩
      · rw [hcut y hy, h4 y hy, hvJ y hy, mul_zero]
      · filter_upwards [hχ1 x hx] with y hy
        rw [Pi.mul_apply, hy, Pi.one_apply, one_mul]
    · obtain ⟨v, hv, hvc, hva, hvw⟩ := exists_contDiff_eqOn_Icc
        (F := fun x => T.apply (fun x => w.eval x) x / M x) haa' ha'c hcd
        fun x hx => (hpoly w x hx).div (hM x hx) (hM0 x hx)
      obtain ⟨h3, h4, h5⟩ := key hv hvc haa' hva
      have hw : ContDiff ℝ ∞ fun x => w.eval x := by
        simpa using w.contDiff_aeval (𝕜 := ℝ) (n := ∞)
      refine ⟨χ * ((fun x => w.eval x) + (-1 : ℝ) • (fracDeriv α v * μ)),
        ⟨hχ.mul (hw.add (contDiff_const.smul h3)), hχc.mul_right, fun y hy => ?_⟩,
        fun x hx hxa => ?_⟩
      · rw [hcut y hy, T.apply_add hy hw.continuous (h3.continuous.const_smul _),
          IntegralCondition.apply_smul, h5 y hy, hvw y hy,
          mul_div_cancel₀ _ (hM0 y (hac.trans_le hy.1))]
        ring
      · filter_upwards [hχ1 x hx, Iio_mem_nhds hxa] with y hy hya
        simp [hy, h4 y (le_of_lt hya)]
  -- a function with the integrals `φ`
  obtain ⟨a₁, haa₁, ha₁c⟩ := exists_between hac
  obtain ⟨v, hv, hvc, hva, hvφ⟩ := exists_contDiff_eqOn_Icc (F := fun x => φ x / M x) haa₁ ha₁c hcd
    fun x hx => hφ.contDiffAt.div (hM x hx) (hM0 x hx)
  obtain ⟨h1, -, h2⟩ := key hv hvc haa₁ hva
  obtain ⟨f, hf, hgen, hfT⟩ := T.exists_generic hjet h1
  refine ⟨f, hf, hgen, fun y hy => ?_⟩
  rw [hfT y hy, h2 y hy, hvφ y hy, mul_div_cancel₀ _ (hM0 y (hac.trans_le hy.1))]

end P0069
