module

public import Formalized.P0102.Places.Defs
public import Formalized.P0102.V4.Basic
public import Formalized.P0102.PlaneLift.Family
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A plane at one absolute value, and heights as integrals

Let `u` and `w` be linearly independent vectors over a field `K` with an absolute value `v`, and
let `‖x‖` be the largest absolute value of an entry of `x`. Let `i` be the first index for which
`v (u i)` is largest, `a = w i / u i` (the *centre*) and `r = ‖w - a u‖ / ‖u‖` (the *radius*).
Then for all `c ∈ K`

* `‖c u + w‖ ≤ (v (c + a) + r) ‖u‖`, and `‖c u + w‖ ≤ max (v (c + a)) r ‖u‖` if `v` is
  non-Archimedean;
* `‖w - a u‖ ‖u‖ ≤ ‖u ∧ w‖`, where `u ∧ w` is the tuple of the minors of the matrix `(u, w)`.

The second part of the file is about a family of absolute values that represents a global height
(`P0102.GVFHeight.Repr`): the Archimedean absolute values form a measurable set whose measure is
`ht 2 / log 2`, the height of a tuple and of a finite set are integrals, and the centre and the
radius depend measurably on the absolute value.
-/

@[expose] public section

universe w

open MeasureTheory
open scoped Matrix

namespace P0102.PlaneLift

variable {K : Type w} [Field K] {m : ℕ}

/-- The largest absolute value of an entry of `x`. -/
noncomputable def supNorm {ι : Type*} (v : AbsoluteValue K ℝ) (x : ι → K) : ℝ := ⨆ i, v (x i)

/-- `i` is the first index for which `v (u i)` is largest. -/
def IsFirstMax (v : AbsoluteValue K ℝ) (u : Fin m → K) (i : Fin m) : Prop :=
  (∀ j, v (u j) ≤ v (u i)) ∧ ∀ j, j < i → v (u j) < v (u i)

open Classical in
/-- The centre `w i / u i`, where `i` is the first index for which `v (u i)` is largest. -/
noncomputable def center (v : AbsoluteValue K ℝ) (u w : Fin m → K) : K :=
  ∑ i, if IsFirstMax v u i then w i / u i else 0

/-- The radius `‖w - a u‖ / ‖u‖`, where `a` is the centre. -/
noncomputable def radius (v : AbsoluteValue K ℝ) (u w : Fin m → K) : ℝ :=
  supNorm v (w - center v u w • u) / supNorm v u

section OneAbsoluteValue

variable (v : AbsoluteValue K ℝ) {u w : Fin m → K}

theorem le_supNorm {ι : Type*} [Finite ι] (x : ι → K) (i : ι) : v (x i) ≤ supNorm v x :=
  le_ciSup (Set.finite_range fun i => v (x i)).bddAbove i

theorem supNorm_pos {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) : 0 < supNorm v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact (v.pos hi).trans_le (le_supNorm v x i)

theorem exists_isFirstMax (hu : u ≠ 0) :
    ∃ i, IsFirstMax v u i ∧ u i ≠ 0 ∧ v (u i) = supNorm v u := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
  have : Nonempty (Fin m) := ⟨j⟩
  obtain ⟨i0, hi0⟩ := exists_eq_ciSup_of_finite (f := fun i => v (u i))
  let T := Finset.univ.filter fun i => v (u i) = supNorm v u
  have hT : T.Nonempty := ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩⟩
  have hi : v (u (T.min' hT)) = supNorm v u := (Finset.mem_filter.1 (T.min'_mem hT)).2
  refine ⟨T.min' hT, ⟨fun j => hi ▸ le_supNorm v u j, fun j hj' => ?_⟩, fun h0 => ?_, hi⟩
  · refine lt_of_le_of_ne (hi ▸ le_supNorm v u j) fun h => ?_
    exact absurd (T.min'_le j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.trans hi⟩))
      (not_le.2 hj')
  · have h1 := supNorm_pos v hu
    rw [← hi, h0, map_zero] at h1
    exact lt_irrefl _ h1

variable {v} in
theorem IsFirstMax.unique {i j : Fin m} (hi : IsFirstMax v u i) (hj : IsFirstMax v u j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hj.2 i h) (not_lt.2 (hi.1 j))
  · exact h
  · exact absurd (hi.2 j h) (not_lt.2 (hj.1 i))

theorem center_eq {i : Fin m} (h : IsFirstMax v u i) (w : Fin m → K) :
    center v u w = w i / u i := by
  classical
  unfold center
  rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right fun hj => hji (hj.unique h))
    (fun hi => absurd (Finset.mem_univ i) hi), ite_eq_left h]

theorem sub_smul_ne_zero (h : LinearIndependent K ![u, w]) (a : K) : w - a • u ≠ 0 := fun h0 =>
  one_ne_zero (LinearIndependent.pair_iff.1 h (-a) 1 (by
    rw [one_smul, neg_smul, neg_add_eq_sub]
    exact h0)).2

theorem ne_zero_of_linearIndependent (h : LinearIndependent K ![u, w]) : u ≠ 0 :=
  fun h0 => h.ne_zero 0 (by simpa using h0)

theorem supNorm_sub_pos (h : LinearIndependent K ![u, w]) :
    0 < supNorm v (w - center v u w • u) :=
  supNorm_pos v (sub_smul_ne_zero h _)

theorem radius_pos (h : LinearIndependent K ![u, w]) : 0 < radius v u w :=
  div_pos (supNorm_sub_pos v h) (supNorm_pos v (ne_zero_of_linearIndependent h))

theorem radius_mul_supNorm (h : LinearIndependent K ![u, w]) :
    radius v u w * supNorm v u = supNorm v (w - center v u w • u) :=
  div_mul_cancel₀ _ (supNorm_pos v (ne_zero_of_linearIndependent h)).ne'

theorem smul_add_apply_eq (c : K) (j : Fin m) :
    (c • u + w) j = (c + center v u w) * u j + (w - center v u w • u) j := by
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- `‖c u + w‖ ≤ (v (c + a) + r) ‖u‖`. -/
theorem supNorm_smul_add_le (h : LinearIndependent K ![u, w]) (c : K) :
    supNorm v (c • u + w) ≤ (v (c + center v u w) + radius v u w) * supNorm v u := by
  obtain ⟨j0, _⟩ := Function.ne_iff.1 (ne_zero_of_linearIndependent h)
  have : Nonempty (Fin m) := ⟨j0⟩
  rw [add_mul, radius_mul_supNorm v h]
  refine ciSup_le fun j => ?_
  rw [smul_add_apply_eq v c j]
  refine (v.add_le _ _).trans (add_le_add ?_ (le_supNorm v _ j))
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (le_supNorm v u j) (apply_nonneg v _)

/-- `‖c u + w‖ ≤ max (v (c + a)) r ‖u‖` for a non-Archimedean absolute value. -/
theorem supNorm_smul_add_le_max (hv : IsNonarchimedean v) (h : LinearIndependent K ![u, w])
    (c : K) :
    supNorm v (c • u + w) ≤ max (v (c + center v u w)) (radius v u w) * supNorm v u := by
  obtain ⟨j0, _⟩ := Function.ne_iff.1 (ne_zero_of_linearIndependent h)
  have : Nonempty (Fin m) := ⟨j0⟩
  rw [max_mul_of_nonneg _ _ (supNorm_pos v (ne_zero_of_linearIndependent h)).le,
    radius_mul_supNorm v h]
  refine ciSup_le fun j => ?_
  rw [smul_add_apply_eq v c j]
  refine (hv _ _).trans (max_le_max ?_ (le_supNorm v _ j))
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (le_supNorm v u j) (apply_nonneg v _)

/-- `‖w - a u‖ ‖u‖ ≤ ‖u ∧ w‖`. -/
theorem supNorm_sub_mul_supNorm_le (h : LinearIndependent K ![u, w]) :
    supNorm v (w - center v u w • u) * supNorm v u ≤
      supNorm v (minors (Matrix.of ![u, w])ᵀ) := by
  obtain ⟨i, hi, hui, hmax⟩ := exists_isFirstMax v (ne_zero_of_linearIndependent h)
  have : Nonempty (Fin m) := ⟨i⟩
  have e : ∀ j, (w - center v u w • u) j * u i = minors (Matrix.of ![u, w])ᵀ ![i, j] := by
    intro j
    rw [center_eq v hi w]
    simp only [minors, Matrix.det_fin_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.of_apply, id_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  rw [← hmax, ← le_div_iff₀ (v.pos hui)]
  refine ciSup_le fun j => ?_
  rw [le_div_iff₀ (v.pos hui), ← map_mul, e]
  exact le_supNorm v _ _

/-- The minors of the matrix `(u, w)` do not all vanish. -/
theorem minors_ne_zero (h : LinearIndependent K ![u, w]) :
    minors (Matrix.of ![u, w])ᵀ ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_zero_of_linearIndependent h)
  refine sub_smul_ne_zero h (w i / u i) (funext fun j => ?_)
  have h1 := congrFun h0 ![i, j]
  simp only [minors, Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.transpose_apply,
    Matrix.of_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h1
  have hi' : u i ≠ 0 := hi
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  field_simp
  linear_combination h1

/-- An inequality between real numbers: the mean of `log max (r / 3) x` and `log max (3 r) x` is
at least `log (r + x) - log (4 / 3)`. -/
theorem log_add_le_two_circles {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    Real.log (x + r) ≤
      (Real.log (max x (1 / 3 * r)) + Real.log (max x (3 * r))) / 2 + Real.log (4 / 3) := by
  have p1 : 0 < max x (1 / 3 * r) := lt_max_of_lt_right (by positivity)
  have p2 : 0 < max x (3 * r) := lt_max_of_lt_right (by positivity)
  have key : (x + r) ^ 2 ≤ max x (1 / 3 * r) * max x (3 * r) * (4 / 3) ^ 2 := by
    rcases le_total x (1 / 3 * r) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by linarith)]
      nlinarith
    · rcases le_total x (3 * r) with h2 | h2
      · rw [max_eq_left h1, max_eq_right h2]
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
      · rw [max_eq_left h1, max_eq_left h2]
        nlinarith
  have h3 := Real.log_le_log (by positivity) key
  rw [Real.log_pow, Real.log_mul (mul_pos p1 p2).ne' (by positivity), Real.log_mul p1.ne' p2.ne',
    Real.log_pow] at h3
  push_cast at h3
  linarith

/-- The constant that the two circles give is smaller than `1 / 2 + log 2`. -/
theorem two_circles_const_le :
    (Real.log (1 + 1 / 3) + Real.log (1 + 3)) / 2 + Real.log (4 / 3) ≤ 1 / 2 + Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  have h2 : Real.log (1 + 3) = 2 * Real.log 2 := by
    rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [show (1 + 1 / 3 : ℝ) = 4 / 3 by norm_num, h2]
  linarith

end OneAbsoluteValue

end P0102.PlaneLift

namespace P0102.GVFHeight.Repr

open P0102.PlaneLift

variable {e : ℝ} {K : Type w} [Field K] {H : GVFHeight e K} (R : H.Repr) {m : ℕ}

/-- The set of the Archimedean absolute values of the family. -/
def arch : Set R.Ω := {v | 1 < R.abv v 2}

theorem measurableSet_arch : MeasurableSet R.arch :=
  measurableSet_lt measurable_const (R.measurable_abv 2)

theorem isNonarchimedean_of_notMem_arch {v : R.Ω} (hv : v ∉ R.arch) :
    IsNonarchimedean (R.abv v) := by
  by_contra hna
  obtain ⟨σ, hσ⟩ := R.exists_ringHom v hna
  refine hv ?_
  change 1 < R.abv v 2
  rw [hσ, map_ofNat]
  norm_num

theorem exists_ringHom_of_mem_arch {v : R.Ω} (hv : v ∈ R.arch) :
    ∃ σ : K →+* ℂ, ∀ c, R.abv v c = ‖σ c‖ := by
  refine R.exists_ringHom v fun hna => ?_
  have h1 := hna 1 1
  rw [one_add_one_eq_two, map_one, max_self] at h1
  exact absurd h1 (not_le.2 hv)

theorem abv_two_of_mem_arch {v : R.Ω} (hv : v ∈ R.arch) : R.abv v 2 = 2 := by
  obtain ⟨σ, hσ⟩ := R.exists_ringHom_of_mem_arch hv
  rw [hσ, map_ofNat]
  norm_num

/-- The measure of the set of the Archimedean absolute values is finite. -/
theorem measure_arch_lt_top : R.ν R.arch < ⊤ := by
  by_cases h2 : (2 : K) = 0
  · have h : R.arch = ∅ := by
      ext v
      simp [arch, h2]
    rw [h, measure_empty]
    exact ENNReal.zero_lt_top
  · refine lt_of_le_of_lt (measure_mono fun v hv => ?_)
      ((R.integrable_log 2 h2).measure_norm_ge_lt_top (Real.log_pos one_lt_two))
    change Real.log 2 ≤ ‖Real.log (R.abv v 2)‖
    rw [R.abv_two_of_mem_arch hv]
    exact le_abs_self _

/-- The measure of the set of the Archimedean absolute values is `ht 2 / log 2`. -/
theorem measureReal_arch : R.ν.real R.arch = H.rho := by
  have h1 : H.ht 2 = ∫ v, Real.log (⨆ i, R.abv v (![2, 1] i)) ∂R.ν :=
    R.toFun_eq ![2, 1] (fun h => one_ne_zero (congrFun h 1))
  have h2 : ∀ v, Real.log (⨆ i, R.abv v (![2, 1] i)) =
      R.arch.indicator (fun _ => Real.log 2) v := by
    intro v
    have hb : BddAbove (Set.range fun i => R.abv v (![(2 : K), 1] i)) :=
      (Set.finite_range _).bddAbove
    by_cases hv : v ∈ R.arch
    · rw [Set.indicator_of_mem hv]
      congr 1
      refine le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) ?_
      · simp [R.abv_two_of_mem_arch hv]
      · simp
      · have := le_ciSup hb 0
        simpa [R.abv_two_of_mem_arch hv] using this
    · rw [Set.indicator_of_notMem hv]
      have h3 : ⨆ i, R.abv v (![(2 : K), 1] i) = 1 := by
        refine le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) ?_
        · simpa using not_lt.1 hv
        · simp
        · have := le_ciSup hb 1
          simpa using this
      rw [h3, Real.log_one]
  simp only [h2] at h1
  rw [integral_indicator_const _ R.measurableSet_arch, smul_eq_mul] at h1
  rw [GVFHeight.rho, h1, mul_div_assoc, div_self (Real.log_pos one_lt_two).ne', mul_one]

/-- The absolute values of the family form a family in the sense of `IsAbsFamily`. -/
theorem isAbsFamily : IsAbsFamily R.ν 2 fun v => (R.abv v : K → ℝ) :=
  ⟨.of_forall fun v => isAbsLike_two (R.abv v), fun a ha => R.integrable_log a ha⟩

/-- The non-Archimedean absolute values of the family. -/
theorem isAbsFamily_restrict_compl :
    IsAbsFamily (R.ν.restrict R.archᶜ) 1 fun v => (R.abv v : K → ℝ) :=
  ⟨(ae_restrict_iff' R.measurableSet_arch.compl).2 (.of_forall fun _ hv =>
    isAbsLike_one (R.isNonarchimedean_of_notMem_arch hv)),
    fun a ha => (R.integrable_log a ha).restrict⟩

/-- The height of a tuple different from `0` is an integral. -/
theorem height_eq {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    Integrable (fun v => Real.log (supNorm (R.abv v) x)) R.ν ∧
      H.height x = ∫ v, Real.log (supNorm (R.abv v) x) ∂R.ν := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have : Nonempty ι := ⟨i⟩
  have : Nonempty (Finset.univ.image x) := ⟨⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩⟩
  have h1 : ∀ v : R.Ω, supNorm (R.abv v) x = ⨆ s : (Finset.univ.image x), R.abv v s := by
    intro v
    refine le_antisymm (ciSup_le fun j => ?_) (ciSup_le fun s => ?_)
    · exact le_iSup_finset (fun a => R.abv v a) (Finset.mem_image_of_mem x (Finset.mem_univ j))
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 s.2
      rw [← hj]
      exact le_supNorm (R.abv v) x j
  refine ⟨?_, ?_⟩
  · simp only [h1]
    exact R.isAbsFamily.integrable_logSup ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i), hi⟩
  · have hx' : x ∘ (Finite.equivFin ι).symm ≠ 0 := fun h => hx (funext fun j => by
      simpa using congrFun h (Finite.equivFin ι j))
    rw [GVFHeight.height, R.toFun_eq _ hx']
    refine integral_congr_ae (.of_forall fun v => ?_)
    change Real.log (⨆ j, R.abv v (x ((Finite.equivFin ι).symm j))) = _
    exact congrArg Real.log ((Finite.equivFin ι).symm.iSup_comp (g := fun j => R.abv v (x j)))

theorem integral_log_abv {c : K} (hc : c ≠ 0) : ∫ v, Real.log (R.abv v c) ∂R.ν = 0 := by
  have h1 := R.toFun_eq ![c] (fun h => hc (by simpa using congrFun h 0))
  rw [H.toFun_single c hc] at h1
  rw [h1]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp [ciSup_unique]

/-- The height of a finite set with an element different from `0` is an integral. -/
theorem setHeight_eq {S : Finset K} (hS : ∃ a ∈ S, a ≠ 0) :
    H.setHeight S = famHeight R.ν (fun v => (R.abv v : K → ℝ)) S := by
  obtain ⟨a, ha, ha0⟩ := hS
  have hx : (fun a : S => (a : K)) ≠ 0 := fun h => ha0 (congrFun h ⟨a, ha⟩)
  rw [GVFHeight.setHeight, max_eq_right (H.height_nonneg hx), (R.height_eq hx).2]
  rfl

variable (u w : Fin m → K)

theorem measurableSet_isFirstMax (i : Fin m) :
    MeasurableSet {v | IsFirstMax (R.abv v) u i} := by
  simp only [IsFirstMax, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun j => measurableSet_le (R.measurable_abv _)
    (R.measurable_abv _)).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (R.measurable_abv _) (R.measurable_abv _))

/-- A function of an absolute value and of an element of `K` that is measurable in the absolute
value stays measurable when the centre is put in for the element. -/
theorem measurable_comp_center {β : Type*} [MeasurableSpace β] {φ : R.Ω → K → β}
    (hφ : ∀ c, Measurable fun v => φ v c) :
    Measurable fun v => φ v (center (R.abv v) u w) := by
  classical
  let b : R.Ω → Fin m → Bool := fun v i => decide (IsFirstMax (R.abv v) u i)
  have hb : Measurable b := measurable_pi_iff.2 fun i => measurable_to_bool (by
    have h : (fun v => b v i) ⁻¹' {true} = {v | IsFirstMax (R.abv v) u i} := by
      ext v
      simp [b]
    rw [h]
    exact R.measurableSet_isFirstMax u i)
  let G : (Fin m → Bool) → K := fun t => ∑ i, if t i then w i / u i else 0
  have h1 : Measurable fun p : R.Ω × (Fin m → Bool) => φ p.1 (G p.2) :=
    measurable_from_prod_countable_left fun t => hφ (G t)
  have h2 : (fun v => φ v (center (R.abv v) u w)) =
      (fun p : R.Ω × (Fin m → Bool) => φ p.1 (G p.2)) ∘ fun v => (v, b v) := by
    funext v
    simp [G, b, center]
  rw [h2]
  exact h1.comp (measurable_id.prodMk hb)

theorem measurable_supNorm {ι : Type*} [Finite ι] (x : ι → K) :
    Measurable fun v => supNorm (R.abv v) x :=
  Measurable.iSup fun i => R.measurable_abv (x i)

theorem measurable_radius : Measurable fun v => radius (R.abv v) u w :=
  (R.measurable_comp_center u w (φ := fun v c => supNorm (R.abv v) (w - c • u))
    fun _ => R.measurable_supNorm _).div (R.measurable_supNorm u)

variable {u w}

/-- A function of an absolute value and of an element of `K` that is integrable in the absolute
value for the finitely many possible centres stays integrable when the centre is put in. -/
theorem integrable_comp_center (hu : u ≠ 0) {μ : Measure R.Ω} {ψ : R.Ω → K → ℝ}
    (hψ : ∀ i, Integrable (fun v => ψ v (w i / u i)) μ) :
    Integrable (fun v => ψ v (center (R.abv v) u w)) μ := by
  have hcover : ⋃ i, {v | IsFirstMax (R.abv v) u i} = Set.univ :=
    Set.eq_univ_of_forall fun v =>
      let ⟨i, hi, _⟩ := exists_isFirstMax (R.abv v) hu
      Set.mem_iUnion.2 ⟨i, hi⟩
  rw [← integrableOn_univ, ← hcover, integrableOn_finite_iUnion]
  intro i
  refine (hψ i).integrableOn.congr_fun (fun v hv => ?_) (R.measurableSet_isFirstMax u i)
  change ψ v (w i / u i) = ψ v (center (R.abv v) u w)
  rw [center_eq (R.abv v) hv w]

/-- The logarithm of `‖w - a u‖` is integrable. -/
theorem integrable_log_supNorm_sub (h : LinearIndependent K ![u, w]) :
    Integrable (fun v => Real.log (supNorm (R.abv v) (w - center (R.abv v) u w • u))) R.ν :=
  R.integrable_comp_center (ne_zero_of_linearIndependent h)
    (ψ := fun v c => Real.log (supNorm (R.abv v) (w - c • u)))
    fun _ => (R.height_eq (sub_smul_ne_zero h _)).1

/-- The logarithm of `max (v (c + a)) (κ r)` is integrable with respect to a measure below the
measure of the family, if `κ = 1` or the measure is finite. -/
theorem integrable_log_max_aux (h : LinearIndependent K ![u, w]) {μ : Measure R.Ω}
    (hμ : μ ≤ R.ν) {κ : ℝ} (hκ : 0 < κ) (hfin : κ = 1 ∨ IsFiniteMeasure μ) (c : K) :
    Integrable (fun v => Real.log (max (R.abv v (c + center (R.abv v) u w))
      (κ * radius (R.abv v) u w))) μ := by
  have hu := ne_zero_of_linearIndependent h
  refine R.integrable_comp_center hu (ψ := fun v k => Real.log (max (R.abv v (c + k))
    (κ * (supNorm (R.abv v) (w - k • u) / supNorm (R.abv v) u)))) fun i => ?_
  set k := w i / u i
  have hc : Integrable (fun _ : R.Ω => Real.log κ) μ := by
    rcases hfin with rfl | hfin
    · simp
    · exact integrable_const _
  have pos : ∀ v : R.Ω, 0 < κ * (supNorm (R.abv v) (w - k • u) / supNorm (R.abv v) u) :=
    fun v => mul_pos hκ (div_pos (supNorm_pos _ (sub_smul_ne_zero h k)) (supNorm_pos _ hu))
  have h1 : Integrable (fun v : R.Ω => Real.log (κ * (supNorm (R.abv v) (w - k • u) /
      supNorm (R.abv v) u))) μ := by
    have h2 := (hc.add ((R.height_eq (sub_smul_ne_zero h k)).1.mono_measure hμ)).sub
      ((R.height_eq hu).1.mono_measure hμ)
    refine h2.congr (.of_forall fun v => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [Real.log_mul hκ.ne' (div_pos (supNorm_pos _ (sub_smul_ne_zero h k))
      (supNorm_pos _ hu)).ne', Real.log_div (supNorm_pos _ (sub_smul_ne_zero h k)).ne'
      (supNorm_pos _ hu).ne']
    ring
  by_cases hck : c + k = 0
  · refine h1.congr (.of_forall fun v => ?_)
    simp only [hck, map_zero]
    rw [max_eq_right (pos v).le]
  · refine (((R.integrable_log _ hck).mono_measure hμ).sup h1).congr (.of_forall fun v => ?_)
    have p1 := (R.abv v).pos hck
    simp only [Pi.sup_apply]
    rcases le_total (R.abv v (c + k)) (κ * (supNorm (R.abv v) (w - k • u) /
      supNorm (R.abv v) u)) with h3 | h3
    · rw [max_eq_right h3]
      exact max_eq_right (Real.log_le_log p1 h3)
    · rw [max_eq_left h3]
      exact max_eq_left (Real.log_le_log (pos v) h3)

/-- The logarithm of `max (v (c + a)) r` is integrable. -/
theorem integrable_log_max (h : LinearIndependent K ![u, w]) (c : K) :
    Integrable (fun v => Real.log (max (R.abv v (c + center (R.abv v) u w))
      (radius (R.abv v) u w))) R.ν := by
  simpa using R.integrable_log_max_aux h le_rfl one_pos (Or.inl rfl) c

/-- The logarithm of `max (v (c + a)) (κ r)` is integrable on the set of the Archimedean absolute
values. On the whole space this holds only for `κ = 1`, because the space can have infinite
measure. -/
theorem integrableOn_log_max (h : LinearIndependent K ![u, w]) {κ : ℝ} (hκ : 0 < κ) (c : K) :
    IntegrableOn (fun v => Real.log (max (R.abv v (c + center (R.abv v) u w))
      (κ * radius (R.abv v) u w))) R.arch R.ν :=
  R.integrable_log_max_aux h Measure.restrict_le_self hκ
    (Or.inr ⟨by simpa using R.measure_arch_lt_top⟩) c

end P0102.GVFHeight.Repr
