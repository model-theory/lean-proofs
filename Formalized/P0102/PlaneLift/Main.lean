module

public import Formalized.P0102.AlgebraicClosure
public import Formalized.P0102.Extensions.Defs
public import Formalized.P0102.PlaneLift.Circle
public import Formalized.P0102.PlaneLift.Gauss
public import Formalized.P0102.PlaneLift.Points

/-!
# A generic vector of small height in a plane

Let `K` be a countable algebraically closed field with a global height that is an integral over a
family of absolute values, and let `u`, `w` be linearly independent vectors over `K` such that all
vectors different from `0` in their span have height at least `lam`. We extend the height to `K(X)`
so that the vector `w + X u` has height at most `h(u ∧ w) - lam + (1 / 2 + log 2) ρ`
(`P0102.hasPlaneLift`).

## The proof

For an absolute value `v` of the family let `a` be the centre and `r` the radius of the plane
(file `Local`). We use the following absolute values on `K(X)`.

* For a non-Archimedean `v`: the Gauss norm of the disc with centre `-a` and radius `r`.
* For an Archimedean `v`: the absolute values `f ↦ ‖f(ζ)‖` for `ζ` on the circles with centre `-a`
  and the radii `r / 3` and `3 r`, each circle with total mass `1 / 2`.
* For a point `c` of `K`: the order of vanishing at `c`, with the weight `wt (.fin c)`; for the
  point at infinity: minus the degree, with the weight `wt .inf`.

The sum of the integrals of `log max` over these families is a function `subHeight` on the finite
subsets of `K(X)`. The weights are chosen so that the product formula holds: it is enough to check
it for the polynomials `X - c`. The weights are not negative because of the hypothesis on `lam`
and because the mean of `log max (r / 3) x` and `log max (3 r) x` is at least
`log (r + x) - log (4 / 3)`.
So `subHeight` is a subadditive height that extends the height of `K`. A minimal subadditive height
below it is a global height, and its value at `w + X u` is at most the value of `subHeight`, which
is at most `h(u ∧ w) - lam + ρ (log (16 / 3) / 2 + log (4 / 3))`.
-/

@[expose] public section

universe w

open MeasureTheory
open scoped Matrix Pointwise

namespace P0102.PlaneLift

variable {e : ℝ} {K : Type w} [Field K] [DecidableEq (RatFunc K)]
  {H : GVFHeight e K} (R : H.Repr) {m : ℕ} (u w : Fin m → K) (I₀ : K) (lam : ℝ)

/-- The Gauss norm of the disc of the absolute value `v`. -/
noncomputable def gaussAbs (v : R.Ω) : RatFunc K → ℝ :=
  discNorm (R.abv v) (center (R.abv v) u w) (radius (R.abv v) u w)

/-- The integral of `log max (v (c + a)) (κ r)` over the absolute values `v` in the set `s`. -/
noncomputable def locInt (s : Set R.Ω) (κ : ℝ) (c : K) : ℝ :=
  ∫ v in s, Real.log (max (R.abv v (c + center (R.abv v) u w))
    (κ * radius (R.abv v) u w)) ∂R.ν

/-- The weight of a point of the projective line. -/
noncomputable def wt : Pt K → ℝ
  | .inf => H.height u - lam + H.rho * Real.log (4 / 3)
  | .fin c => locInt R u w R.archᶜ 1 c +
      (locInt R u w R.arch (1 / 3) c + locInt R u w R.arch 3 c) / 2 +
      (H.height u - lam + H.rho * Real.log (4 / 3))

/-- The subadditive height on `K(X)`. -/
noncomputable def subHeight (S : Finset (RatFunc K)) : ℝ :=
  famHeight (R.ν.restrict R.archᶜ) (gaussAbs R u w) S +
    (famHeight (archMeasure R) (archAbs R u w I₀ (1 / 3)) S +
      famHeight (archMeasure R) (archAbs R u w I₀ 3) S) / 2 +
    famHeight (ptMeasure (wt R u w lam)) ptAbs S

variable {u w I₀ lam}

omit [DecidableEq (RatFunc K)] in
theorem C_add_X_mul_C_ne_zero (c : K) {d : K} (hd : d ≠ 0) :
    (RatFunc.C c + RatFunc.X * RatFunc.C d : RatFunc K) ≠ 0 := by
  have h : (RatFunc.C c + RatFunc.X * RatFunc.C d : RatFunc K) =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c + Polynomial.X * Polynomial.C d) := by
    simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [h, Ne, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))]
  intro h0
  have h1 := congrArg (fun p : Polynomial K => p.coeff 1) h0
  simp at h1
  exact hd h1

omit [DecidableEq (RatFunc K)] in
/-- The weights are not negative. -/
theorem wt_nonneg (huw : LinearIndependent K ![u, w])
    (hlam : ∀ a b : K, (a, b) ≠ 0 → lam ≤ H.height (a • u + b • w)) (z : Pt K) :
    0 ≤ wt R u w lam z := by
  have hρ := mul_nonneg H.rho_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3))
  have hu : u ≠ 0 := fun h => huw.ne_zero 0 (by simpa using h)
  have h0 : lam ≤ H.height u := by simpa using hlam 1 0 (by simp)
  have hm := R.measurableSet_arch
  have : IsFiniteMeasure (R.ν.restrict R.arch) := ⟨by simpa using R.measure_arch_lt_top⟩
  match z with
  | .inf => simp only [wt]; linarith
  | .fin c =>
    have hx : c • u + w ≠ 0 := fun h =>
      one_ne_zero (LinearIndependent.pair_iff.1 huw c 1 (by simpa using h)).2
    have hl : lam ≤ H.height (c • u + w) := by simpa using hlam c 1 (by simp)
    obtain ⟨i1, e1⟩ := R.height_eq hx
    obtain ⟨i2, e2⟩ := R.height_eq hu
    have hF : Integrable (fun v => Real.log (supNorm (R.abv v) (c • u + w)) -
        Real.log (supNorm (R.abv v) u)) R.ν := i1.sub i2
    have hsplit := integral_add_compl hm hF
    rw [integral_sub i1 i2, ← e1, ← e2] at hsplit
    have key : ∀ (v : R.Ω) (t : ℝ), supNorm (R.abv v) (c • u + w) ≤ t * supNorm (R.abv v) u →
        Real.log (supNorm (R.abv v) (c • u + w)) - Real.log (supNorm (R.abv v) u) ≤
          Real.log t := by
      intro v t ht
      have pu := supNorm_pos (R.abv v) hu
      have px := supNorm_pos (R.abv v) hx
      have pt : 0 < t := by
        by_contra hneg
        nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hneg)) pu.le]
      rw [sub_le_iff_le_add, ← Real.log_mul pt.ne' pu.ne']
      exact Real.log_le_log px ht
    have hna : ∫ v in R.archᶜ, (Real.log (supNorm (R.abv v) (c • u + w)) -
        Real.log (supNorm (R.abv v) u)) ∂R.ν ≤ locInt R u w R.archᶜ 1 c := by
      refine setIntegral_mono_on hF.integrableOn
        (by simpa using (R.integrable_log_max huw c).integrableOn) hm.compl fun v hv => ?_
      rw [one_mul]
      exact key v _ (supNorm_smul_add_le_max (R.abv v)
        (R.isNonarchimedean_of_notMem_arch hv) huw c)
    have har : ∫ v in R.arch, (Real.log (supNorm (R.abv v) (c • u + w)) -
        Real.log (supNorm (R.abv v) u)) ∂R.ν ≤
        (locInt R u w R.arch (1 / 3) c + locInt R u w R.arch 3 c) / 2 +
          H.rho * Real.log (4 / 3) := by
      have h13 := R.integrableOn_log_max huw (κ := 1 / 3) (by norm_num) c
      have h3 := R.integrableOn_log_max huw (κ := 3) (by norm_num) c
      have hs : IntegrableOn (fun v => (Real.log (max (R.abv v (c + center (R.abv v) u w))
          (1 / 3 * radius (R.abv v) u w)) + Real.log (max (R.abv v (c + center (R.abv v) u w))
          (3 * radius (R.abv v) u w))) / 2) R.arch R.ν := (h13.add h3).div_const 2
      have e3 : ∫ v in R.arch, ((Real.log (max (R.abv v (c + center (R.abv v) u w))
          (1 / 3 * radius (R.abv v) u w)) + Real.log (max (R.abv v (c + center (R.abv v) u w))
          (3 * radius (R.abv v) u w))) / 2 + Real.log (4 / 3)) ∂R.ν =
          (locInt R u w R.arch (1 / 3) c + locInt R u w R.arch 3 c) / 2 +
            H.rho * Real.log (4 / 3) := by
        rw [integral_add hs (integrable_const _), integral_div, integral_add h13 h3,
          integral_const, measureReal_restrict_apply_univ, R.measureReal_arch, smul_eq_mul]
        rfl
      rw [← e3]
      refine setIntegral_mono_on hF.integrableOn (hs.add (integrable_const _)) hm
        fun v hv => ?_
      exact (key v _ (supNorm_smul_add_le (R.abv v) huw c)).trans
        (log_add_le_two_circles (radius_pos (R.abv v) huw) (apply_nonneg (R.abv v) _))
    simp only [wt]
    linarith

variable [IsAlgClosed K]

omit [DecidableEq (RatFunc K)] in
theorem isAbsFamily_gauss (huw : LinearIndependent K ![u, w]) :
    IsAbsFamily (R.ν.restrict R.archᶜ) 1 (gaussAbs R u w) := by
  have hm := R.measurableSet_arch.compl
  refine isAbsFamily_ratFunc ((ae_restrict_iff' hm).2 (.of_forall fun v hv => ?_))
    (fun c hc => ?_) fun c => ?_
  · exact isAbsLike_discNorm _ (R.isNonarchimedean_of_notMem_arch hv) (radius_pos _ huw)
  · simp only [gaussAbs, discNorm_C]
    exact (R.integrable_log c hc).restrict
  · simp only [gaussAbs, discNorm_X_sub_C _ (radius_pos _ huw)]
    exact (R.integrable_log_max huw c).restrict

omit [DecidableEq (RatFunc K)] [IsAlgClosed K] in
theorem integral_log_gaussAbs_C (c : K) :
    ∫ v in R.archᶜ, Real.log (gaussAbs R u w v (RatFunc.C c)) ∂R.ν =
      ∫ v in R.archᶜ, Real.log (R.abv v c) ∂R.ν := by
  simp only [gaussAbs, discNorm_C]

omit [DecidableEq (RatFunc K)] [IsAlgClosed K] in
theorem integral_log_gaussAbs_X_sub_C (huw : LinearIndependent K ![u, w]) (c : K) :
    ∫ v in R.archᶜ, Real.log (gaussAbs R u w v (RatFunc.X - RatFunc.C c)) ∂R.ν =
      locInt R u w R.archᶜ 1 c := by
  simp only [gaussAbs, discNorm_X_sub_C _ (radius_pos _ huw), locInt, one_mul]

variable [Countable K] {κ : ℝ}

omit [DecidableEq (RatFunc K)] in
theorem isAbsFamily_arch (hI : I₀ * I₀ = -1) (huw : LinearIndependent K ![u, w]) (hκ : 0 < κ) :
    IsAbsFamily (archMeasure R) 2 (archAbs R u w I₀ κ) := by
  have hae := ae_archAbs R hI huw hκ
  refine isAbsFamily_ratFunc (hae.mono fun ω h => h.1) (fun c hc => ?_)
    fun c => (integral_log_archAbs_X_sub_C R hI huw hκ c).1
  refine (integral_archMeasure_fst R (g := fun v => Real.log (R.abv v c))
    (R.integrable_log c hc).integrableOn).1.congr ?_
  filter_upwards [hae] with ω h
  rw [h.2.1]

omit [DecidableEq (RatFunc K)] in
theorem integral_log_archAbs_C (hI : I₀ * I₀ = -1) (huw : LinearIndependent K ![u, w])
    (hκ : 0 < κ) {c : K} (hc : c ≠ 0) :
    ∫ ω, Real.log (archAbs R u w I₀ κ ω (RatFunc.C c)) ∂archMeasure R =
      ∫ v in R.arch, Real.log (R.abv v c) ∂R.ν := by
  rw [← (integral_archMeasure_fst R (g := fun v => Real.log (R.abv v c))
    (R.integrable_log c hc).integrableOn).2]
  refine integral_congr_ae ?_
  filter_upwards [ae_archAbs R hI huw hκ] with ω h
  rw [h.2.1]

/-- The product formula. -/
theorem subHeight_singleton (hI : I₀ * I₀ = -1) (huw : LinearIndependent K ![u, w])
    (hlam : ∀ a b : K, (a, b) ≠ 0 → lam ≤ H.height (a • u + b • w)) {a : RatFunc K}
    (ha : a ≠ 0) : subHeight R u w I₀ lam {a} = 0 := by
  have hG := isAbsFamily_gauss R huw
  have hA1 := isAbsFamily_arch R hI huw (κ := 1 / 3) (by norm_num)
  have hA2 := isAbsFamily_arch R hI huw (κ := 3) (by norm_num)
  have hw := wt_nonneg R huw hlam
  have hP := isAbsFamily_pt hw
  have key : ∀ a : RatFunc K, a ≠ 0 →
      ∫ v in R.archᶜ, Real.log (gaussAbs R u w v a) ∂R.ν +
        (∫ ω, Real.log (archAbs R u w I₀ (1 / 3) ω a) ∂archMeasure R +
          ∫ ω, Real.log (archAbs R u w I₀ 3 ω a) ∂archMeasure R) / 2 +
        ∫ z, Real.log (ptAbs z a) ∂ptMeasure (wt R u w lam) = 0 := by
    refine ratFunc_induction (fun c hc => ?_) (fun c => ?_) (fun a b ha hb h1 h2 => ?_)
      fun a ha h1 => ?_
    · rw [integral_log_gaussAbs_C R c, integral_log_archAbs_C R hI huw (by norm_num) hc,
        integral_log_archAbs_C R hI huw (by norm_num) hc, integral_log_ptAbs_C hc]
      have h := integral_add_compl R.measurableSet_arch (R.integrable_log c hc)
      rw [R.integral_log_abv hc] at h
      linarith
    · rw [integral_log_gaussAbs_X_sub_C R huw, (integral_log_archAbs_X_sub_C R hI huw _ c).2,
        (integral_log_archAbs_X_sub_C R hI huw _ c).2, integral_log_ptAbs_X_sub_C hw]
      · simp only [wt, locInt]
        ring
      all_goals norm_num
    · rw [hG.integral_log_mul ha hb, hA1.integral_log_mul ha hb, hA2.integral_log_mul ha hb,
        hP.integral_log_mul ha hb]
      linarith
    · rw [hG.integral_log_inv ha, hA1.integral_log_inv ha, hA2.integral_log_inv ha,
        hP.integral_log_inv ha]
      linarith
  simpa only [subHeight, famHeight_singleton] using key a ha

/-- The subadditive height extends the height of `K`. -/
theorem subHeight_image [DecidableEq K] (hI : I₀ * I₀ = -1) (huw : LinearIndependent K ![u, w])
    (S : Finset K) :
    subHeight R u w I₀ lam (S.image (algebraMap K (RatFunc K))) = H.setHeight S := by
  have hG := isAbsFamily_gauss R huw
  have hA1 := isAbsFamily_arch R hI huw (κ := 1 / 3) (by norm_num)
  have hA2 := isAbsFamily_arch R hI huw (κ := 3) (by norm_num)
  unfold subHeight
  rw [famHeight_pt_image_C, add_zero]
  by_cases hS : ∃ a ∈ S, a ≠ 0
  · have hi := R.isAbsFamily.integrable_logSup hS
    have h1 : famHeight (R.ν.restrict R.archᶜ) (gaussAbs R u w)
        (S.image (algebraMap K (RatFunc K))) = ∫ v in R.archᶜ, logSup (R.abv v) S ∂R.ν :=
      famHeight_image _ (.of_forall fun v s _ => by
        rw [RatFunc.algebraMap_eq_C]
        exact discNorm_C _ s)
    have h2 : ∀ κ : ℝ, 0 < κ → famHeight (archMeasure R) (archAbs R u w I₀ κ)
        (S.image (algebraMap K (RatFunc K))) = ∫ v in R.arch, logSup (R.abv v) S ∂R.ν := by
      intro κ hκ
      rw [← (integral_archMeasure_fst R (g := fun v => logSup (R.abv v) S) hi.integrableOn).2]
      refine famHeight_image _ ?_
      filter_upwards [ae_archAbs R hI huw hκ] with ω h s _
      rw [RatFunc.algebraMap_eq_C, h.2.1]
    rw [h1, h2 _ (by norm_num), h2 _ (by norm_num), R.setHeight_eq hS]
    have h3 := integral_add_compl R.measurableSet_arch hi
    unfold famHeight
    linarith
  · have hS' : ∀ a ∈ S, a = 0 := by simpa using hS
    have hS'' : ∀ a ∈ S.image (algebraMap K (RatFunc K)), a = 0 := by
      intro a ha
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
      rw [hS' s hs, map_zero]
    rw [famHeight_of_forall_eq_zero hG hS'', famHeight_of_forall_eq_zero hA1 hS'',
      famHeight_of_forall_eq_zero hA2 hS'', H.isSubadditiveHeight.eq_zero hS']
    norm_num

/-- The bound for the vector `w + X u`. -/
theorem subHeight_generic_le (hI : I₀ * I₀ = -1) (huw : LinearIndependent K ![u, w])
    (hlam : ∀ a b : K, (a, b) ≠ 0 → lam ≤ H.height (a • u + b • w)) :
    subHeight R u w I₀ lam
        (Finset.univ.image fun i => RatFunc.C (w i) + RatFunc.X * RatFunc.C (u i)) ≤
      H.plucker (Matrix.of ![u, w])ᵀ - lam +
        H.rho * ((Real.log (1 + 1 / 3) + Real.log (1 + 3)) / 2 + Real.log (4 / 3)) := by
  have hG := isAbsFamily_gauss R huw
  have hw := wt_nonneg R huw hlam
  have hu : u ≠ 0 := fun h => huw.ne_zero 0 (by simpa using h)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  have hm := R.measurableSet_arch
  have : IsFiniteMeasure (R.ν.restrict R.arch) := ⟨by simpa using R.measure_arch_lt_top⟩
  have hint := R.integrable_log_supNorm_sub huw
  generalize hS' :
    (Finset.univ.image fun i => RatFunc.C (w i) + RatFunc.X * RatFunc.C (u i)) = S
  have hS : ∃ a ∈ S, a ≠ 0 := ⟨_, hS' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i),
    C_add_X_mul_C_ne_zero _ hi⟩
  have hmem : ∀ s ∈ S, ∃ i, s = RatFunc.C (w i) + RatFunc.X * RatFunc.C (u i) := by
    intro s hs
    rw [← hS'] at hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨i, rfl⟩
  have h1 : famHeight (R.ν.restrict R.archᶜ) (gaussAbs R u w) S ≤
      ∫ v in R.archᶜ, Real.log (supNorm (R.abv v) (w - center (R.abv v) u w • u)) ∂R.ν := by
    refine famHeight_le hG hS (.of_forall fun v s hs => ?_) hint.restrict
    obtain ⟨i, rfl⟩ := hmem s hs
    refine (discNorm_C_add_X_mul_C_le _ (radius_pos _ huw) _ _).trans (max_le ?_ ?_)
    · simpa using le_supNorm (R.abv v) (w - center (R.abv v) u w • u) i
    · rw [← radius_mul_supNorm _ huw, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_supNorm _ u i) (radius_pos _ huw).le
  have h2 : ∀ κ : ℝ, 0 < κ → famHeight (archMeasure R) (archAbs R u w I₀ κ) S ≤
      H.rho * Real.log (1 + κ) +
        ∫ v in R.arch, Real.log (supNorm (R.abv v) (w - center (R.abv v) u w • u)) ∂R.ν := by
    intro κ hκ
    have hlog : ∀ v : R.Ω, Real.log ((1 + κ) * supNorm (R.abv v) (w - center (R.abv v) u w • u))
        = Real.log (1 + κ) + Real.log (supNorm (R.abv v) (w - center (R.abv v) u w • u)) :=
      fun v => Real.log_mul (by positivity) (supNorm_sub_pos _ huw).ne'
    have hg : IntegrableOn (fun v => Real.log ((1 + κ) *
        supNorm (R.abv v) (w - center (R.abv v) u w • u))) R.arch R.ν := by
      simp only [hlog]
      exact (integrable_const _).add hint.integrableOn
    obtain ⟨hgi, hge⟩ := integral_archMeasure_fst R hg
    refine (famHeight_le (isAbsFamily_arch R hI huw hκ) hS ?_ hgi).trans (le_of_eq ?_)
    · filter_upwards [ae_archAbs R hI huw hκ] with ω h s hs
      obtain ⟨i, rfl⟩ := hmem s hs
      refine (h.2.2 _ _).trans ?_
      have a1 := le_supNorm (R.abv ω.1) (w - center (R.abv ω.1) u w • u) i
      have a2 := le_supNorm (R.abv ω.1) u i
      have a3 := radius_mul_supNorm (R.abv ω.1) huw
      have a4 := mul_le_mul_of_nonneg_left a2 (mul_pos hκ (radius_pos (R.abv ω.1) huw)).le
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at a1
      nlinarith
    · rw [hge]
      simp only [hlog]
      rw [integral_add (integrable_const _) hint.integrableOn, integral_const,
        measureReal_restrict_apply_univ, R.measureReal_arch, smul_eq_mul]
  have h3 : famHeight (ptMeasure (wt R u w lam)) ptAbs S ≤ wt R u w lam .inf :=
    famHeight_pt_le hw hS fun s hs => let ⟨i, h⟩ := hmem s hs; ⟨_, _, h⟩
  have h4 : ∫ v, Real.log (supNorm (R.abv v) (w - center (R.abv v) u w • u)) ∂R.ν ≤
      H.plucker (Matrix.of ![u, w])ᵀ - H.height u := by
    obtain ⟨i1, e1⟩ := R.height_eq (minors_ne_zero huw)
    obtain ⟨i2, e2⟩ := R.height_eq hu
    rw [GVFHeight.plucker, e1, e2, ← integral_sub i1 i2]
    refine integral_mono hint (i1.sub i2) fun v => ?_
    have pu := supNorm_pos (R.abv v) hu
    have pw := supNorm_sub_pos (R.abv v) huw
    simp only
    rw [le_sub_iff_add_le, ← Real.log_mul pw.ne' pu.ne']
    exact Real.log_le_log (mul_pos pw pu) (supNorm_sub_mul_supNorm_le (R.abv v) huw)
  have h5 := integral_add_compl hm hint
  have h6 := h2 (1 / 3) (by norm_num)
  have h7 := h2 3 (by norm_num)
  simp only [wt] at h3
  unfold subHeight
  generalize Real.log (1 + 1 / 3) = A at h6 ⊢
  generalize Real.log (1 + 3) = B at h7 ⊢
  generalize Real.log (4 / 3) = C at h3 ⊢
  rw [show H.rho * ((A + B) / 2 + C) = (H.rho * A + H.rho * B) / 2 + H.rho * C by ring]
  linarith

theorem isSubadditiveHeight_subHeight (hI : I₀ * I₀ = -1) (huw : LinearIndependent K ![u, w])
    (hlam : ∀ a b : K, (a, b) ≠ 0 → lam ≤ H.height (a • u + b • w)) :
    IsSubadditiveHeight e (subHeight R u w I₀ lam) := by
  have hG := isAbsFamily_gauss R huw
  have hA1 := isAbsFamily_arch R hI huw (κ := 1 / 3) (by norm_num)
  have hA2 := isAbsFamily_arch R hI huw (κ := 3) (by norm_num)
  have hP := isAbsFamily_pt (wt_nonneg R huw hlam)
  refine isSubadditiveHeight_of_parts H.error_nonneg (fun S hS => ?_) (fun S T hS hST => ?_)
    (fun S T hS hT => ?_) (fun S hS => ?_) (fun a ha => subHeight_singleton R hI huw hlam ha)
  · unfold subHeight
    rw [famHeight_of_forall_eq_zero hG hS, famHeight_of_forall_eq_zero hA1 hS,
      famHeight_of_forall_eq_zero hA2 hS, famHeight_of_forall_eq_zero hP hS]
    norm_num
  · have h1 := famHeight_mono hG hS hST
    have h2 := famHeight_mono hA1 hS hST
    have h3 := famHeight_mono hA2 hS hST
    have h4 := famHeight_mono hP hS hST
    unfold subHeight
    linarith
  · unfold subHeight
    rw [famHeight_mul hG hS hT, famHeight_mul hA1 hS hT, famHeight_mul hA2 hS hT,
      famHeight_mul hP hS hT]
    exact le_of_eq (by ring)
  · have h1 := famHeight_add_self_le_of_one hG hS
    have h2 := famHeight_add_self_le hA1 hS
    have h3 := famHeight_add_self_le hA2 hS
    have h4 := famHeight_add_self_le_of_one hP hS
    rw [measureReal_archMeasure_univ] at h2 h3
    have h5 : Real.log 2 * H.rho ≤ e := by
      have h6 : Real.log 2 * H.rho = H.ht 2 := by
        unfold GVFHeight.rho
        field_simp
      rw [h6, ← one_add_one_eq_two]
      exact H.toFun_two_one_le
    unfold subHeight
    linarith

theorem subHeight_mem_extensions [DecidableEq K] (hI : I₀ * I₀ = -1)
    (huw : LinearIndependent K ![u, w])
    (hlam : ∀ a b : K, (a, b) ≠ 0 → lam ≤ H.height (a • u + b • w)) :
    subHeight R u w I₀ lam ∈ H.extensions (algebraMap K (RatFunc K)) :=
  ⟨isSubadditiveHeight_subHeight R hI huw hlam, subHeight_image R hI huw⟩

omit [DecidableEq (RatFunc K)] [IsAlgClosed K] [Countable K] in
/-- Below every subadditive height that extends the height of `K` there is a minimal one. -/
theorem exists_minimal_le [DecidableEq K] {F : Type*} [Field F] [DecidableEq F] {f : K →+* F}
    {p : Finset F → ℝ} (hp : p ∈ H.extensions f) :
    ∃ q, q ≤ p ∧ Minimal (· ∈ H.extensions f) q := by
  refine zorn_ge_nonempty₀ (H.extensions f) (fun c hc hchain y hy => ?_) p hp
  let Q (S : Finset F) (t : ℝ) : Prop := ∃ q ∈ c, q S ≤ t
  have nonneg {S : Finset F} {t : ℝ} (h : Q S t) : 0 ≤ t :=
    let ⟨_, hq, h⟩ := h
    ((hc hq).1.nonneg S).trans h
  refine ⟨fun S => sInf {t | Q S t},
    ⟨.of_sInf (fun S => ⟨y S, y, hy, le_rfl⟩) nonneg ?_ ?_ ?_ ?_, fun S => ?_⟩,
    fun q hq S => csInf_le ⟨0, fun t ht => nonneg ht⟩ ⟨q, hq, le_rfl⟩⟩
  · rintro S T t h ⟨q, hq, ht⟩
    exact ⟨q, hq, ((hc hq).1.mono h).trans ht⟩
  · rintro S T s t ⟨q, hq, hs⟩ ⟨q', hq', ht⟩
    rcases hchain.total hq' hq with h | h
    · exact ⟨q, hq, ((hc hq).1.mul_le S T).trans (add_le_add hs ((h T).trans ht))⟩
    · exact ⟨q', hq', ((hc hq').1.mul_le S T).trans (add_le_add ((h S).trans hs) ht)⟩
  · rintro S t ⟨q, hq, ht⟩
    exact ⟨q, hq, ((hc hq).1.add_self_le S).trans (add_le_add_left ht e)⟩
  · exact fun a => ⟨y, hy, ((hc hy).1.singleton a).le⟩
  · have h : {t | Q (S.image f) t} = Set.Ici (H.setHeight S) := by
      ext t
      exact ⟨fun ⟨q, hq, h⟩ => ((hc hq).2 S).symm.le.trans h,
        fun h => ⟨y, hy, ((hc hy).2 S).le.trans h⟩⟩
    exact (congrArg sInf h).trans csInf_Ici

end P0102.PlaneLift

namespace P0102

open PlaneLift

/-- If every global height on a countable field is an integral over absolute values, then a plane
over a countable algebraically closed field contains, over the field of rational functions, the
vector `w + X u` of small height. -/
theorem hasPlaneLift (hR : HasRepr.{w}) : HasPlaneLift.{w} := by
  intro e K _ _ _ H m u w huw lam hlam
  classical
  obtain ⟨R⟩ := hR H
  obtain ⟨I₀, hI⟩ : ∃ I₀ : K, I₀ * I₀ = -1 := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by norm_num)
    exact ⟨z, by rw [← hz]; ring⟩
  obtain ⟨q, hqp, hq⟩ := exists_minimal_le (subHeight_mem_extensions R hI huw hlam)
  refine ⟨hq.prop.1.toGVFHeight (GVFHeight.mul_eq_of_minimal hq), fun {n} x => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, show algebraMap K (RatFunc K) ∘ (0 : Fin n → K) = 0 from
        funext fun _ => map_zero _, GVFHeight.toFun_zero, GVFHeight.toFun_zero]
    · have hx' : algebraMap K (RatFunc K) ∘ x ≠ 0 :=
        fun h => hx (funext fun i => by simpa using congrFun h i)
      rw [IsSubadditiveHeight.toGVFHeight_toFun _ _ hx', ← Finset.image_image, hq.prop.2,
        H.setHeight_image hx]
  · simp only [RatFunc.algebraMap_eq_C]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h
      exact huw.ne_zero 0 (funext fun i => by simpa using not_exists.1 h i)
    have hy : (fun i => RatFunc.C (w i) + RatFunc.X * RatFunc.C (u i) :
        Fin m → RatFunc K) ≠ 0 := fun h => C_add_X_mul_C_ne_zero (w i) hi (congrFun h i)
    rw [GVFHeight.height_fin, IsSubadditiveHeight.toGVFHeight_toFun _ _ hy]
    refine (hqp _).trans ((subHeight_generic_le R hI huw hlam).trans ?_)
    have := mul_le_mul_of_nonneg_left two_circles_const_le H.rho_nonneg
    linarith

end P0102
