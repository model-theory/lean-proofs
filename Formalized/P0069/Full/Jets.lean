module

public import Formalized.P0069.Full.Fractional
public import Formalized.P0069.Full.Singular
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.HermiteInterpolation

/-!
# Functions with a vanishing fractional integral have arbitrary jets

Let `α > 0` be a number that is not an integer, let `0 ≤ a < c ≤ d`, and let `E` be a linear space
of smooth functions. In the applications `E` consists of the functions `e` such that certain
integrals of `e`, which are similar to the fractional integral of order `α`, vanish on the interval
`[c, d]`. We show that then there is no condition on the values and derivatives of the functions in
`E` at finitely many points (`exists_jet_eq`). We need two kinds of functions in `E`.

* For every smooth function `v` with compact support in `(a, ∞)` that vanishes on `[c, d]` the
  fractional derivative of `v`, multiplied by a fixed function `μ` without zeros, is in `E`.
* For every polynomial `w` and every `a' ∈ (a, c)` there is a function in `E` that is equal to `w`
  on the left of `a'`.

For the proof let a linear combination of the derivatives of order less than `h` at the points `z l`
vanish on `E`. We apply it to fractional derivatives of functions `v` with support in a small
interval that contains none of the `z l`, and integrate by parts. So a sum of singular powers
vanishes (`Formalized.P0069.Full.Singular`), and the coefficients of all points `z l > a` are zero.
The functions of the second kind show that the other coefficients are zero, too.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace P0069

/-- A continuous function is zero at a point of `(p, q)` if its integrals with all smooth functions
with compact support in `(p, q)` are zero. -/
theorem eq_zero_of_integral_mul_eq_zero {F : ℝ → ℝ} {p q t₀ : ℝ} (hF : ContinuousOn F (Icc p q))
    (ht₀ : t₀ ∈ Ioo p q) (H : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      (∀ x ≤ p, v x = 0) → (∀ x ≥ q, v x = 0) → ∫ t in p..q, F t * v t = 0) : F t₀ = 0 := by
  by_contra hne
  have h1 : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo p q ∧ 0 < F t₀ * F t := by
    refine Filter.Eventually.and (isOpen_Ioo.mem_nhds ht₀) ?_
    have h2 : ContinuousAt (fun t => F t₀ * F t) t₀ :=
      continuousAt_const.mul (hF.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2))
    exact h2.eventually_const_lt (mul_self_pos.2 hne)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  let b : ContDiffBump t₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hb (x : ℝ) (hx : x ∉ Metric.ball t₀ ε) : b x = 0 := b.zero_of_le_dist (by
    have h2 : ε ≤ dist x t₀ := not_lt.1 hx
    change ε / 2 ≤ _
    linarith)
  have h2 := H b b.contDiff b.hasCompactSupport
    (fun x hx => hb x fun h => (hball x h).1.1.not_ge hx)
    (fun x hx => hb x fun h => (hball x h).1.2.not_ge hx)
  have h3 : 0 < ∫ t in p..q, F t₀ * (F t * b t) := by
    refine intervalIntegral.integral_pos (ht₀.1.trans ht₀.2)
      (continuousOn_const.mul (hF.mul b.continuous.continuousOn)) (fun t _ => ?_)
      ⟨t₀, Ioo_subset_Icc_self ht₀, ?_⟩
    · by_cases h : t ∈ Metric.ball t₀ ε
      · rw [← mul_assoc]
        exact mul_nonneg (hball t h).2.le b.nonneg
      · rw [hb t h, mul_zero, mul_zero]
    · rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), mul_one]
      exact mul_self_pos.2 hne
  rw [intervalIntegral.integral_const_mul, h2, mul_zero] at h3
  exact h3.false

section Jets

variable {α a c d : ℝ} {E : Submodule ℝ (ℝ → ℝ)} {μ : ℝ → ℝ} {N h : ℕ} {z : Fin N → ℝ}
  {γ : Fin N × Fin h → ℝ}

/-- The coefficients of the fractional derivatives of `v` at the points `z l`, if one applies the
linear combination with the coefficients `γ` to the product of the fractional derivative and
`μ`. -/
noncomputable def mulCoeff (μ : ℝ → ℝ) (z : Fin N → ℝ) (γ : Fin N × Fin h → ℝ)
    (s : Fin N × Fin h) : ℝ :=
  ∑ i : Fin h, if s.2 ≤ i then γ (s.1, i) * (i : ℕ).choose s.2 *
    iteratedDeriv (i - s.2 : ℕ) μ (z s.1) else 0

/-- The product rule for the linear combination with the coefficients `γ`. -/
theorem sum_iteratedDeriv_mul {g : ℝ → ℝ} (l : Fin N) (hg : ContDiffAt ℝ ∞ g (z l))
    (hμ : ContDiffAt ℝ ∞ μ (z l)) :
    ∑ i : Fin h, γ (l, i) * iteratedDeriv i (g * μ) (z l) =
      ∑ k : Fin h, mulCoeff μ z γ (l, k) * iteratedDeriv k g (z l) := by
  simp only [mulCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_mul (hg.of_le (by exact_mod_cast le_top)) (hμ.of_le (by exact_mod_cast le_top)),
    Finset.mul_sum]
  have h1 : Finset.range ((i : ℕ) + 1) = (Finset.range h).filter (· ≤ (i : ℕ)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [h1, Finset.sum_filter, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ≤ i
  · have hk' : (k : ℕ) ≤ i := hk
    simp only [hk, hk', ↓reduceIte]
    ring
  · have hk' : ¬ (k : ℕ) ≤ i := hk
    simp only [hk, hk', ↓reduceIte, zero_mul]

/-- If `μ (z l) ≠ 0` and all new coefficients of `z l` are zero, then the old ones are zero. -/
theorem eq_zero_of_mulCoeff {l : Fin N} (hμ : μ (z l) ≠ 0)
    (h0 : ∀ k, mulCoeff μ z γ (l, k) = 0) (i : Fin h) : γ (l, i) = 0 := by
  by_contra hi
  have hne : (Finset.univ.filter fun i : Fin h => γ (l, i) ≠ 0).Nonempty := ⟨i, by simpa using hi⟩
  set i₀ := (Finset.univ.filter fun i : Fin h => γ (l, i) ≠ 0).max' hne
  have hi₀ : γ (l, i₀) ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have h1 := h0 i₀
  rw [mulCoeff, Finset.sum_eq_single i₀] at h1
  · simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self,
      iteratedDeriv_zero] at h1
    exact (mul_ne_zero hi₀ hμ) h1
  · intro j _ hj
    by_cases h2 : i₀ ≤ j
    · have h3 : γ (l, j) = 0 := by
        by_contra h3
        exact hj (le_antisymm (Finset.le_max' _ j (by simpa using h3)) h2)
      simp [h3]
    · simp [h2]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The linear combination with the coefficients `γ`, applied to the product of `μ` and the
fractional derivative of a function `v` with support in an interval `(p, q)` that contains none of
the points: it is an integral of the product of `v` and a sum of singular powers. -/
theorem sum_iteratedDeriv_fracDeriv_mul {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hz : ∀ l, z l < p ∨ q < z l) (hμ : ∀ x > q, ContDiffAt ℝ ∞ μ x) {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvp : ∀ x ≤ p, v x = 0)
    (hvq : ∀ x ≥ q, v x = 0) :
    ∑ s, γ s * iteratedDeriv s.2 (fracDeriv α v * μ) (z s.1) =
      ∫ t in p..q, singSum (α + 1) z (fun s => mulCoeff μ z γ s *
        fracFactor (fracOrder α - α) (fracOrder α + s.2)) {l | q < z l} t * v t := by
  have hv0 : ∀ x ≤ 0, v x = 0 := fun x hx => hvp x (hx.trans hp)
  have hg := contDiff_fracDeriv (α := α) hv hv0 hvc
  -- the terms of one point
  have h1 (l : Fin N) : ∑ i : Fin h, γ (l, i) * iteratedDeriv i (fracDeriv α v * μ) (z l) =
      if q < z l then ∑ k : Fin h, mulCoeff μ z γ (l, k) *
        fracFactor (fracOrder α - α) (fracOrder α + k) *
          ∫ t in p..q, (z l - t) ^ (-(α + 1) - k) * v t else 0 := by
    split_ifs with hl
    · rw [sum_iteratedDeriv_mul l hg.contDiffAt (hμ _ hl)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iteratedDeriv_fracDeriv hv hv0 hvc, fracInt_iteratedDeriv_of_lt _ hp hpq hl hv hvp hvq,
        mul_assoc]
      congr 3
      funext t
      push_cast
      ring_nf
    · have h2 : fracDeriv α v * μ =ᶠ[𝓝 (z l)] 0 := by
        filter_upwards [Iio_mem_nhds ((hz l).resolve_right hl)] with x hx
        rw [Pi.mul_apply, fracDeriv, fracInt_eq_zero_of_le _ (le_of_lt hx)
          (iteratedDeriv_eq_zero_of_le hv hvp _), zero_mul, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [h2.iteratedDeriv_eq i]
      simp
  rw [Fintype.sum_prod_type]
  simp only [h1]
  rw [← Finset.sum_filter]
  have hint {l : Fin N} (hl : q < z l) (r : ℝ) (k : Fin h) : IntervalIntegrable
      (fun t => r * (z l - t) ^ (-(α + 1) - k) * v t) MeasureTheory.volume p q := by
    refine ContinuousOn.intervalIntegrable ((continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht => .inl ?_)).mul
        hv.continuous.continuousOn)
    rw [uIcc_of_le hpq] at ht
    exact (sub_pos.2 (ht.2.trans_lt hl)).ne'
  have h3 (t : ℝ) : singSum (α + 1) z (fun s => mulCoeff μ z γ s *
      fracFactor (fracOrder α - α) (fracOrder α + s.2)) {l | q < z l} t * v t =
        ∑ l with q < z l, ∑ k : Fin h, mulCoeff μ z γ (l, k) *
          fracFactor (fracOrder α - α) (fracOrder α + k) *
            (z l - t) ^ (-(α + 1) - k) * v t := by
    simp only [singSum, Finset.sum_mul]
  simp only [h3]
  rw [intervalIntegral.integral_finsetSum fun l hl => by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun k _ =>
      hint (Finset.mem_filter.1 hl).2 _ k]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [intervalIntegral.integral_finsetSum fun k _ => hint (Finset.mem_filter.1 hl).2 _ k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => (mul_assoc _ _ _).symm

/-- Suppose that the linear combination with the coefficients `γ` vanishes on the products of `μ`
and the fractional derivatives of all smooth functions `v` with compact support in `(a, ∞)` that
vanish on `[c, d]`. Then the coefficients of all points `z l > a` are zero. -/
theorem coeff_eq_zero_of_lt (hα : 0 < α) (hα' : ∀ k : ℤ, α ≠ k) (ha : 0 ≤ a) (hac : a < c)
    (hz : Function.Injective z) (hμ : ∀ x > a, ContDiffAt ℝ ∞ μ x) (hμ0 : ∀ x > a, μ x ≠ 0)
    (H : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → (∃ a' > a, ∀ x ≤ a', v x = 0) →
      (∀ x ∈ Icc c d, v x = 0) →
      ∑ s, γ s * iteratedDeriv s.2 (fracDeriv α v * μ) (z s.1) = 0)
    (l : Fin N) (hl : a < z l) (i : Fin h) : γ (l, i) = 0 := by
  refine eq_zero_of_mulCoeff (hμ0 _ hl) (fun k => ?_) i
  have hfac (n : ℕ) : fracFactor (fracOrder α - α) n ≠ 0 :=
    fracFactor_ne_zero (fracOrder_sub_pos α) (fracOrder_sub_ne hα') n
  refine (mul_eq_zero.1 (coeff_eq_zero_of_singSum (κ := α + 1) (c := c) (d := d)
    (δ := fun s => mulCoeff μ z γ s * fracFactor (fracOrder α - α) (fracOrder α + s.2))
    (by linarith) hz hac (fun t₀ hat htJ htz => ?_) l hl k)).resolve_right (hfac _)
  -- an interval `[p, q]` around `t₀` that contains none of the points and does not meet `[c, d]`
  have h1 : ∀ᶠ t in 𝓝 t₀, a < t ∧ t ∉ Icc c d ∧ ∀ l, t ≠ z l :=
    Eventually.and (Ioi_mem_nhds hat) (Eventually.and
      (isClosed_Icc.isOpen_compl.mem_nhds htJ) (eventually_all.2 fun l =>
        isOpen_ne.mem_nhds (htz l)))
  obtain ⟨p', q', ht₀, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  obtain ⟨p, hp'p, hpt⟩ := exists_between ht₀.1
  obtain ⟨q, htq, hqq'⟩ := exists_between ht₀.2
  have hpq (t) (ht : t ∈ Icc p q) : a < t ∧ t ∉ Icc c d ∧ ∀ l, t ≠ z l :=
    hsub ⟨hp'p.trans_le ht.1, ht.2.trans_lt hqq'⟩
  have hap : a < p := (hpq p ⟨le_rfl, (hpt.trans htq).le⟩).1
  have hz' (l) : z l < p ∨ q < z l := by
    by_contra! h2
    exact (hpq (z l) ⟨h2.1, h2.2⟩).2.2 l rfl
  have hset : Finset.univ.filter (fun l => t₀ < z l) = Finset.univ.filter fun l => q < z l := by
    refine Finset.filter_congr fun l _ => ⟨fun h2 => ?_, fun h2 => htq.trans h2⟩
    exact (hz' l).resolve_left fun h3 => (h3.trans hpt).not_gt h2
  rw [hset]
  refine eq_zero_of_integral_mul_eq_zero (p := p) (q := q) ?_ ⟨hpt, htq⟩ fun v hv hvc hvp hvq => ?_
  · refine continuousOn_finsetSum _ fun l hl => continuousOn_finsetSum _ fun k _ =>
      continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht =>
        .inl (sub_pos.2 (ht.2.trans_lt (Finset.mem_filter.1 hl).2)).ne')
  · rw [← sum_iteratedDeriv_fracDeriv_mul (ha.trans hap.le) (hpt.trans htq).le hz'
      (fun x hx => hμ x (hap.trans ((hpt.trans htq).trans hx))) hv hvc hvp hvq]
    refine H v hv hvc ⟨p, hap, hvp⟩ fun x hx => ?_
    by_cases h2 : x ≤ p
    · exact hvp x h2
    · refine hvq x ?_
      by_contra h3
      exact (hpq x ⟨(not_le.1 h2).le, (not_le.1 h3).le⟩).2.1 hx

/-- **Arbitrary jets.** Let `0 ≤ a < c`, and let `E` be a linear space of smooth functions with the
following properties.

* Let `v` be a smooth function with compact support in `(a, ∞)` that vanishes on `[c, d]`. Then
  there is a function in `E` that is equal to the product of `μ` and the fractional derivative of
  order `α` of `v` near all points of `[0, 1]`.
* Let `w` be a polynomial, and let `a < a' < c`. Then there is a function in `E` that is equal to
  `w` near all points of `[0, a')`.

Here `μ` is a function that is smooth and different from zero on `(a, ∞)`, and `α > 0` is not an
integer. Then for finitely many different points `z l` in `[0, 1]` the functions in `E` can have
arbitrary values and derivatives of order less than `h` at these points. -/
theorem exists_jet_eq (hα : 0 < α) (hα' : ∀ k : ℤ, α ≠ k) (ha : 0 ≤ a) (hac : a < c)
    (hμ : ∀ x > a, ContDiffAt ℝ ∞ μ x) (hμ0 : ∀ x > a, μ x ≠ 0) (hE : ∀ e ∈ E, ContDiff ℝ ∞ e)
    (h1 : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → (∃ a' > a, ∀ x ≤ a', v x = 0) →
      (∀ x ∈ Icc c d, v x = 0) → ∃ e ∈ E, ∀ x ∈ Icc (0 : ℝ) 1, e =ᶠ[𝓝 x] fracDeriv α v * μ)
    (h2 : ∀ (w : Polynomial ℝ) (a' : ℝ), a < a' → a' < c →
      ∃ e ∈ E, ∀ x ∈ Icc (0 : ℝ) 1, x < a' → e =ᶠ[𝓝 x] fun x => w.eval x)
    (hz : Function.Injective z) (hzI : ∀ l, z l ∈ Icc (0 : ℝ) 1) (y : Fin N × Fin h → ℝ) :
    ∃ e ∈ E, ∀ s : Fin N × Fin h, iteratedDeriv s.2 e (z s.1) = y s := by
  classical
  have hcd (e : E) (n : ℕ) (x : ℝ) : ContDiffAt ℝ n e.1 x :=
    (hE _ e.2).contDiffAt.of_le (by exact_mod_cast le_top)
  let j : E →ₗ[ℝ] Fin N × Fin h → ℝ :=
    { toFun := fun e s => iteratedDeriv s.2 e.1 (z s.1)
      map_add' := fun e e' => funext fun s => iteratedDeriv_add (hcd e _ _) (hcd e' _ _)
      map_smul' := fun r e => funext fun s => iteratedDeriv_const_smul_field _ _ }
  suffices hj : LinearMap.range j = ⊤ by
    obtain ⟨e, he⟩ := LinearMap.range_eq_top.1 hj y
    exact ⟨e, e.2, fun s => congrFun he s⟩
  by_contra hj
  -- a linear combination that vanishes on `E`
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hj)
  let γ : Fin N × Fin h → ℝ := fun s => f (Pi.single s 1)
  have hfγ (y : Fin N × Fin h → ℝ) : f y = ∑ s, γ s * y s := by
    conv_lhs => rw [← LinearMap.sum_single_apply (fun _ : Fin N × Fin h => ℝ) y, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h3 : Pi.single s (y s) = y s • (Pi.single s (1 : ℝ) : Fin N × Fin h → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h3, map_smul, smul_eq_mul, mul_comm]
  have hγ (e) (he : e ∈ E) : ∑ s, γ s * iteratedDeriv s.2 e (z s.1) = 0 :=
    (hfγ _).symm.trans (hf ⟨⟨e, he⟩, rfl⟩)
  -- the points on the right of `a`
  have h3 := coeff_eq_zero_of_lt (d := d) hα hα' ha hac hz hμ hμ0 fun v hv hvc hva hvJ => by
    obtain ⟨e, he, heq⟩ := h1 v hv hvc hva hvJ
    rw [← hγ e he]
    exact Finset.sum_congr rfl fun s _ => by rw [(heq _ (hzI s.1)).iteratedDeriv_eq]
  -- the other points
  obtain ⟨a', haa', ha'c, hza'⟩ : ∃ a', a < a' ∧ a' < c ∧ ∀ l, a < z l → a' < z l := by
    have h4 : ∀ᶠ a' in 𝓝[>] a, a' < c ∧ ∀ l, a < z l → a' < z l :=
      (eventually_of_mem (Ioo_mem_nhdsGT hac) fun x hx => hx.2).and (eventually_all.2 fun l => by
        by_cases h5 : a < z l
        · filter_upwards [Ioo_mem_nhdsGT h5] with x hx _ using hx.2
        · exact .of_forall fun x h6 => absurd h6 h5)
    obtain ⟨a', h5, h6⟩ := (h4.and self_mem_nhdsWithin).exists
    exact ⟨a', h6, h5.1, h5.2⟩
  -- a polynomial with the derivatives `γ s`
  obtain ⟨⟨w, hwd⟩, hw⟩ := (Polynomial.ordinaryHermiteJet_bijective_iff_of_charZero (K := ℝ)
    (a := z) (m := fun _ => h)).2 (fun s t hst _ _ he => hst (hz he)) |>.2 fun t k => γ (t, k)
  have hw' (s : Fin N × Fin h) : iteratedDeriv s.2 (fun x => w.eval x) (z s.1) = γ s := by
    have h5 := congrFun (congrFun hw s.1) s.2
    rw [Polynomial.ordinaryHermiteJet_apply] at h5
    rw [← show _ = γ s from h5]
    have h6 (n : ℕ) : iteratedDeriv n (fun x => w.eval x) =
        fun x => (Polynomial.derivative^[n] w).eval x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
        exact funext fun x => Polynomial.deriv _
    rw [h6]
  obtain ⟨e, he, heq⟩ := h2 w a' haa' ha'c
  have h5 : ∑ s, γ s * γ s = 0 := by
    rw [← hγ e he]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h6 : a < z s.1
    · rw [show γ s = 0 from h3 s.1 h6 s.2, zero_mul, zero_mul]
    · rw [(heq _ (hzI s.1) ((not_lt.1 h6).trans_lt haa')).iteratedDeriv_eq, hw']
  have h6 (s) : γ s = 0 := mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_self_nonneg (γ s)).1 h5 s (Finset.mem_univ s))
  refine hf0 (LinearMap.ext fun y => ?_)
  rw [hfγ, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun s _ => by rw [h6, zero_mul]

end Jets

end P0069
