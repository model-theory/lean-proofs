module

public import Formalized.P0102.PlaneLift.Generators
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The points of the projective line as absolute values on `K(X)`

A point of the projective line over `K`, that is an element `c` of `K` or the point at infinity,
gives the order of vanishing of a rational function at this point, and so the absolute value
`f ↦ exp (- ord f)` on `K(X)`. We give every point a weight. The weighted sum over all points is an
integral over the set of the points, and the general results on families of absolute values apply.
-/

@[expose] public section

open MeasureTheory Polynomial

namespace P0102.PlaneLift

variable {K : Type*} [Field K]

/-- The points of the projective line over `K`: the elements of `K` and the point at infinity.
All subsets are measurable. -/
inductive Pt (K : Type*) : Type _
  | fin (c : K) : Pt K
  | inf : Pt K

instance : MeasurableSpace (Pt K) := ⊤

instance : MeasurableSingletonClass (Pt K) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The order of vanishing of a polynomial at a point; at infinity it is minus the degree. -/
noncomputable def ordPoly : Pt K → K[X] → ℤ
  | .fin c, p => (p.rootMultiplicity c : ℤ)
  | .inf, p => -(p.natDegree : ℤ)

/-- The order of vanishing of a rational function at a point. -/
noncomputable def ordAt (z : Pt K) (f : RatFunc K) : ℤ := ordPoly z f.num - ordPoly z f.denom

/-- The absolute value of a point: `exp (- ord f)`. -/
noncomputable def ptAbs [DecidableEq (RatFunc K)] (z : Pt K) (f : RatFunc K) : ℝ :=
  if f = 0 then 0 else Real.exp (-(ordAt z f : ℝ))

/-- The measure on the set of points that gives the point `z` the mass `max (wt z) 0`. -/
noncomputable def ptMeasure (wt : Pt K → ℝ) : Measure (Pt K) :=
  Measure.sum fun z => ENNReal.ofReal (wt z) • Measure.dirac z

theorem ordPoly_mul (z : Pt K) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ordPoly z (p * q) = ordPoly z p + ordPoly z q := by
  match z with
  | .fin c =>
    simp only [ordPoly]
    rw [rootMultiplicity_mul (mul_ne_zero hp hq)]
    push_cast
    rfl
  | .inf =>
    simp only [ordPoly]
    rw [natDegree_mul hp hq]
    push_cast
    ring

theorem min_le_ordPoly_add (z : Pt K) {p q : K[X]} (h : p + q ≠ 0) :
    min (ordPoly z p) (ordPoly z q) ≤ ordPoly z (p + q) := by
  match z with
  | .fin c =>
    simp only [ordPoly]
    exact_mod_cast rootMultiplicity_add c h
  | .inf =>
    simp only [ordPoly]
    have := natDegree_add_le p q
    omega

theorem ordPoly_one (z : Pt K) : ordPoly z (1 : K[X]) = 0 := by
  match z with
  | .fin c => simp [ordPoly]
  | .inf => simp [ordPoly]

/-- The order of a quotient of polynomials. -/
theorem ordAt_div (z : Pt K) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ordAt z (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      ordPoly z p - ordPoly z q := by
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  set x := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q with hx
  have hx0 : x ≠ 0 := div_ne_zero ((map_ne_zero_iff _ hinj).2 hp) ((map_ne_zero_iff _ hinj).2 hq)
  have h1 := congrArg (ordPoly z) ((RatFunc.num_mul_eq_mul_denom_iff hq).2 hx)
  rw [ordPoly_mul z (RatFunc.num_ne_zero hx0) hq,
    ordPoly_mul z hp (RatFunc.denom_ne_zero x)] at h1
  unfold ordAt
  linarith

theorem ordAt_algebraMap (z : Pt K) (p : K[X]) :
    ordAt z (algebraMap K[X] (RatFunc K) p) = ordPoly z p := by
  rw [ordAt, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, ordPoly_one, sub_zero]

theorem ordAt_mul (z : Pt K) {a b : RatFunc K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ordAt z (a * b) = ordAt z a + ordAt z b := by
  have h1 : a * b = algebraMap K[X] (RatFunc K) (a.num * b.num) /
      algebraMap K[X] (RatFunc K) (a.denom * b.denom) := by
    rw [map_mul, map_mul, ← div_mul_div_comm, RatFunc.num_div_denom, RatFunc.num_div_denom]
  rw [h1, ordAt_div z (mul_ne_zero (RatFunc.num_ne_zero ha) (RatFunc.num_ne_zero hb))
    (mul_ne_zero (RatFunc.denom_ne_zero a) (RatFunc.denom_ne_zero b)),
    ordPoly_mul z (RatFunc.num_ne_zero ha) (RatFunc.num_ne_zero hb),
    ordPoly_mul z (RatFunc.denom_ne_zero a) (RatFunc.denom_ne_zero b)]
  unfold ordAt
  ring

theorem min_le_ordAt_add (z : Pt K) {a b : RatFunc K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) : min (ordAt z a) (ordAt z b) ≤ ordAt z (a + b) := by
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have hda := RatFunc.denom_ne_zero a
  have hdb := RatFunc.denom_ne_zero b
  have h1 : a + b = algebraMap K[X] (RatFunc K) (a.num * b.denom + b.num * a.denom) /
      algebraMap K[X] (RatFunc K) (a.denom * b.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom a, ← RatFunc.num_div_denom b]
    rw [div_add_div _ _ ((map_ne_zero_iff _ hinj).2 hda) ((map_ne_zero_iff _ hinj).2 hdb)]
    simp only [map_add, map_mul]
    ring
  have h2 : a.num * b.denom + b.num * a.denom ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_div] at h1
    exact hab h1
  have h3 := min_le_ordPoly_add z h2
  rw [ordPoly_mul z (RatFunc.num_ne_zero ha) hdb, ordPoly_mul z (RatFunc.num_ne_zero hb) hda]
    at h3
  rw [h1, ordAt_div z h2 (mul_ne_zero hda hdb), ordPoly_mul z hda hdb]
  unfold ordAt
  omega

variable [DecidableEq (RatFunc K)]

theorem ptAbs_of_ne_zero (z : Pt K) {f : RatFunc K} (hf : f ≠ 0) :
    ptAbs z f = Real.exp (-(ordAt z f : ℝ)) := ite_eq_right hf

theorem isAbsLike_ptAbs (z : Pt K) : IsAbsLike 1 (ptAbs z) := by
  refine ⟨ite_eq_left rfl, fun a ha => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [ptAbs_of_ne_zero z ha]
    exact Real.exp_pos _
  · rcases eq_or_ne a 0 with rfl | ha
    · simp [ptAbs]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [ptAbs]
    rw [ptAbs_of_ne_zero z ha, ptAbs_of_ne_zero z hb, ptAbs_of_ne_zero z (mul_ne_zero ha hb),
      ordAt_mul z ha hb, ← Real.exp_add]
    push_cast
    ring_nf
  · rw [one_mul]
    rcases eq_or_ne a 0 with rfl | ha
    · rw [zero_add]
      exact le_max_right _ _
    rcases eq_or_ne b 0 with rfl | hb
    · rw [add_zero]
      exact le_max_left _ _
    rcases eq_or_ne (a + b) 0 with hab | hab
    · rw [hab, ptAbs, ite_eq_left rfl, ptAbs_of_ne_zero z ha]
      exact le_max_of_le_left (Real.exp_pos _).le
    rw [ptAbs_of_ne_zero z ha, ptAbs_of_ne_zero z hb, ptAbs_of_ne_zero z hab]
    have h1 : (min (ordAt z a) (ordAt z b) : ℝ) ≤ ordAt z (a + b) := by
      exact_mod_cast min_le_ordAt_add z ha hb hab
    rcases le_total (ordAt z a : ℝ) (ordAt z b) with h2 | h2
    · rw [min_eq_left h2] at h1
      exact le_max_of_le_left (Real.exp_le_exp.2 (by linarith))
    · rw [min_eq_right h2] at h1
      exact le_max_of_le_right (Real.exp_le_exp.2 (by linarith))

omit [DecidableEq (RatFunc K)] in
theorem algebraMap_ne_zero {p : K[X]} (hp : p ≠ 0) : algebraMap K[X] (RatFunc K) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hp

theorem ptAbs_algebraMap (z : Pt K) {p : K[X]} (hp : p ≠ 0) :
    ptAbs z (algebraMap K[X] (RatFunc K) p) = Real.exp (-(ordPoly z p : ℝ)) := by
  rw [ptAbs_of_ne_zero z (algebraMap_ne_zero hp), ordAt_algebraMap]

theorem ptAbs_C (z : Pt K) {c : K} (hc : c ≠ 0) : ptAbs z (RatFunc.C c) = 1 := by
  rw [← RatFunc.algebraMap_C, ptAbs_algebraMap z (C_ne_zero.2 hc)]
  match z with
  | .fin d => simp [ordPoly]
  | .inf => simp [ordPoly]

theorem ptAbs_X_sub_C (z : Pt K) (c : K) :
    ptAbs z (RatFunc.X - RatFunc.C c) = Real.exp (-(ordPoly z (X - C c) : ℝ)) := by
  rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_sub,
    ptAbs_algebraMap z (X_sub_C_ne_zero c)]

theorem ptAbs_inf_X_sub_C (c : K) :
    ptAbs (Pt.inf : Pt K) (RatFunc.X - RatFunc.C c) = Real.exp 1 := by
  rw [ptAbs_X_sub_C]
  simp [ordPoly]

theorem ptAbs_fin_X_sub_C_self (c : K) :
    ptAbs (Pt.fin c : Pt K) (RatFunc.X - RatFunc.C c) = Real.exp (-1) := by
  rw [ptAbs_X_sub_C]
  simp [ordPoly, rootMultiplicity_X_sub_C_self]

theorem ptAbs_fin_X_sub_C {c d : K} (h : d ≠ c) :
    ptAbs (Pt.fin d : Pt K) (RatFunc.X - RatFunc.C c) = 1 := by
  classical
  rw [ptAbs_X_sub_C]
  simp [ordPoly, rootMultiplicity_X_sub_C, h]

theorem ptAbs_linear (z : Pt K) (c d : K) :
    ptAbs z (RatFunc.C c + RatFunc.X * RatFunc.C d) =
      ptAbs z (algebraMap K[X] (RatFunc K) (C c + X * C d)) := by
  rw [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

/-- A polynomial of degree at most `1` has absolute value at most `1` at the points of `K`. -/
theorem ptAbs_fin_C_add_X_mul_C_le (z c d : K) :
    ptAbs (Pt.fin z : Pt K) (RatFunc.C c + RatFunc.X * RatFunc.C d) ≤ 1 := by
  rw [ptAbs_linear]
  rcases eq_or_ne (C c + X * C d : K[X]) 0 with h | h
  · rw [h, map_zero, ptAbs, ite_eq_left rfl]
    exact zero_le_one
  · rw [ptAbs_algebraMap _ h]
    refine Real.exp_le_one_iff.2 ?_
    simp [ordPoly]

/-- A polynomial of degree at most `1` has absolute value at most `exp 1` at infinity. -/
theorem ptAbs_inf_C_add_X_mul_C_le (c d : K) :
    ptAbs (Pt.inf : Pt K) (RatFunc.C c + RatFunc.X * RatFunc.C d) ≤ Real.exp 1 := by
  rw [ptAbs_linear]
  rcases eq_or_ne (C c + X * C d : K[X]) 0 with h | h
  · rw [h, map_zero, ptAbs, ite_eq_left rfl]
    exact (Real.exp_pos 1).le
  · rw [ptAbs_algebraMap _ h]
    refine Real.exp_le_exp.2 ?_
    have h1 : (C c + X * C d : K[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by
        have := natDegree_X_le (R := K)
        simp only [natDegree_C, add_zero]
        exact this)))
    simp only [ordPoly]
    push_cast
    rw [neg_neg]
    exact_mod_cast h1

omit [Field K] [DecidableEq (RatFunc K)] in
theorem ptMeasure_singleton {wt : Pt K → ℝ} (z : Pt K) :
    ptMeasure wt {z} = ENNReal.ofReal (wt z) := by
  rw [ptMeasure, Measure.sum_apply _ (MeasurableSet.singleton z), tsum_eq_single z]
  · simp
  · intro y hy
    simp [hy]

omit [Field K] [DecidableEq (RatFunc K)] in
/-- The integral of a function that vanishes outside a finite set of points. -/
theorem integral_ptMeasure {wt : Pt K → ℝ} (hwt : ∀ z, 0 ≤ wt z) {g : Pt K → ℝ} {s : Finset (Pt K)}
    (hg : ∀ z, z ∉ s → g z = 0) :
    Integrable g (ptMeasure wt) ∧ ∫ z, g z ∂ptMeasure wt = ∑ z ∈ s, wt z * g z := by
  have h1 : IntegrableOn g (s : Set (Pt K)) (ptMeasure wt) := by
    rw [← Set.biUnion_of_singleton (s : Set (Pt K))]
    refine integrableOn_finset_iUnion.2 fun z _ => ?_
    refine (integrableOn_singleton_iff (by simp)).2 (Or.inr ?_)
    rw [ptMeasure_singleton]
    exact ENNReal.ofReal_lt_top
  have h2 : Function.support g ⊆ (s : Set (Pt K)) := fun z hz => by
    by_contra h
    exact hz (hg z h)
  refine ⟨(integrableOn_iff_integrable_of_support_subset h2).1 h1, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (s : Set (Pt K))) hg,
    setIntegral_finset s h1]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Measure.real, ptMeasure_singleton, ENNReal.toReal_ofReal (hwt z), smul_eq_mul]

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem log_ptAbs_X_sub_C_eq_zero (c : K) {z : Pt K} (h1 : z ≠ .inf) (h2 : z ≠ .fin c) :
    Real.log (ptAbs z (RatFunc.X - RatFunc.C c)) = 0 := by
  match z with
  | .inf => exact absurd rfl h1
  | .fin d =>
    rw [ptAbs_fin_X_sub_C fun h => h2 (by rw [h]), Real.log_one]

/-- The points with their weights form a family of absolute values on `K(X)`. -/
theorem isAbsFamily_pt {wt : Pt K → ℝ} (hwt : ∀ z, 0 ≤ wt z) :
    IsAbsFamily (ptMeasure wt) 1 (ptAbs (K := K)) := by
  classical
  refine isAbsFamily_ratFunc (.of_forall isAbsLike_ptAbs) (fun c hc => ?_) fun c => ?_
  · simp [ptAbs_C _ hc]
  · refine (integral_ptMeasure hwt (s := {Pt.inf, Pt.fin c}) fun z hz => ?_).1
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact log_ptAbs_X_sub_C_eq_zero c hz.1 hz.2

omit [IsAlgClosed K] in
theorem integral_log_ptAbs_C {wt : Pt K → ℝ} {c : K} (hc : c ≠ 0) :
    ∫ z, Real.log (ptAbs z (RatFunc.C c)) ∂ptMeasure wt = 0 := by
  simp [ptAbs_C _ hc]

omit [IsAlgClosed K] in
theorem integral_log_ptAbs_X_sub_C {wt : Pt K → ℝ} (hwt : ∀ z, 0 ≤ wt z) (c : K) :
    ∫ z, Real.log (ptAbs z (RatFunc.X - RatFunc.C c)) ∂ptMeasure wt =
      wt .inf - wt (.fin c) := by
  classical
  rw [(integral_ptMeasure hwt (s := {Pt.inf, Pt.fin c}) fun z hz => by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact log_ptAbs_X_sub_C_eq_zero c hz.1 hz.2).2,
    Finset.sum_pair (by simp), ptAbs_inf_X_sub_C, ptAbs_fin_X_sub_C_self, Real.log_exp,
    Real.log_exp]
  ring

/-- The height of a set of polynomials of degree at most `1` with respect to the points is at most
the weight of the point at infinity. -/
theorem famHeight_pt_le {wt : Pt K → ℝ} (hwt : ∀ z, 0 ≤ wt z) {S : Finset (RatFunc K)}
    (hS : ∃ a ∈ S, a ≠ 0)
    (hS' : ∀ s ∈ S, ∃ c d : K, s = RatFunc.C c + RatFunc.X * RatFunc.C d) :
    famHeight (ptMeasure wt) ptAbs S ≤ wt .inf := by
  classical
  have hg : ∀ z : Pt K, z ∉ ({Pt.inf} : Finset (Pt K)) →
      Real.log (if z = Pt.inf then Real.exp 1 else 1) = 0 := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    rw [ite_eq_right hz, Real.log_one]
  obtain ⟨h1, h2⟩ := integral_ptMeasure hwt hg
  refine (famHeight_le (isAbsFamily_pt hwt) hS (B := fun z => if z = Pt.inf then Real.exp 1 else 1)
    (.of_forall fun z s hs => ?_) h1).trans (le_of_eq ?_)
  · obtain ⟨c, d, rfl⟩ := hS' s hs
    match z with
    | .inf =>
      rw [ite_eq_left rfl]
      exact ptAbs_inf_C_add_X_mul_C_le c d
    | .fin z =>
      rw [ite_eq_right (by simp)]
      exact ptAbs_fin_C_add_X_mul_C_le z c d
  · rw [h2, Finset.sum_singleton, ite_eq_left rfl, Real.log_exp, mul_one]

omit [IsAlgClosed K] in
/-- The height of a set of constants with respect to the points is `0`. -/
theorem famHeight_pt_image_C {wt : Pt K → ℝ} [DecidableEq K] (S : Finset K) :
    famHeight (ptMeasure wt) ptAbs (S.image (algebraMap K (RatFunc K))) = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
  have h1 : logSup (ptAbs z) (S.image (algebraMap K (RatFunc K))) =
      logSup (fun s : K => if s = 0 then (0 : ℝ) else 1) S := by
    refine logSup_image _ fun s _ => ?_
    rw [RatFunc.algebraMap_eq_C]
    rcases eq_or_ne s 0 with rfl | hs
    · rw [ite_eq_left rfl, map_zero, ptAbs, ite_eq_left rfl]
    · rw [ite_eq_right hs, ptAbs_C z hs]
  change logSup (ptAbs z) (S.image (algebraMap K (RatFunc K))) = 0
  rw [h1]
  by_cases hS : ∃ a ∈ S, a ≠ 0
  · obtain ⟨a, ha, ha0⟩ := hS
    have h2 : ⨆ s : S, (if (s : K) = 0 then (0 : ℝ) else 1) = 1 := by
      refine le_antisymm (iSup_finset_le (fun s : K => if s = 0 then (0 : ℝ) else 1)
        (fun s _ => by split_ifs <;> norm_num) zero_le_one) ?_
      have := le_iSup_finset (fun s : K => if s = 0 then (0 : ℝ) else 1) ha
      rwa [ite_eq_right ha0] at this
    rw [logSup, h2, Real.log_one]
  · push Not at hS
    have h2 : (fun s : S => if (s : K) = 0 then (0 : ℝ) else 1) = fun _ => 0 :=
      funext fun s => ite_eq_left (hS s s.2)
    rw [logSup, h2, Real.iSup_const_zero, Real.log_zero]

end P0102.PlaneLift
