module

public import Formalized.P0160.MainEstimate.ArchFactor
public import Formalized.P0160.PlaceIntegrals

/-!
# Homogeneous functions of absolute values

Let `H` be a global height on a countable field `L`, represented by absolute values `|·|_w`. We
consider functions `f` of the absolute value, that is, functions `f : (L → ℝ) → ℝ`, that are
measurable, homogeneous (`f (v ^ s) = s * f v`) and integrable on the absolute values `|·|_w` and on
their compositions with the embeddings of `L` that preserve the height (`P0160.IsHeightFn`). The
basic example is `v ↦ log (max i, v (x i))` for a finite tuple `x`, and the sums, multiples and
maxima of such functions are again functions of this kind.

The integral of `f` does not change if an embedding that preserves the height is applied to all
elements (`P0160.IsHeightFn.integral_comp`). In the same way a property that holds for almost all
absolute values `|·|_w` holds for almost all absolute values `|τ(·)|_w` that are not trivial
(`P0160.ae_comp`).
-/

@[expose] public section

open P0102 MeasureTheory

universe w

namespace P0160

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L}

/-- A function of absolute values that is measurable, homogeneous and integrable. -/
structure IsHeightFn (R : H.Repr) (f : (L → ℝ) → ℝ) : Prop where
  measurable : Measurable f
  homogeneous : ∀ (s : ℝ) (v : L → ℝ), 0 < s → (∀ c, 0 ≤ v c) → f (fun c => v c ^ s) = s * f v
  integrable : ∀ τ : L →+* L, Preserves H τ → Integrable (fun w => f fun c => R.abv w (τ c)) R.ν

theorem preserves_id : Preserves H (RingHom.id L) := fun _ => rfl

theorem Preserves.comp {τ σ : L →+* L} (hτ : Preserves H τ) (hσ : Preserves H σ) :
    Preserves H (τ.comp σ) := fun x => (hτ (σ ∘ x)).trans (hσ x)

namespace IsHeightFn

variable {R : H.Repr} {f g : (L → ℝ) → ℝ}

theorem integrable_abv (hf : IsHeightFn R f) : Integrable (fun w => f (R.abv w)) R.ν :=
  hf.integrable (RingHom.id L) preserves_id

/-- The logarithm of the largest absolute value of a finite tuple. -/
theorem log_iSup {ι : Type*} [Finite ι] (x : ι → L) :
    IsHeightFn R fun v => Real.log (⨆ i, v (x i)) where
  measurable := Real.measurable_log.comp (Measurable.iSup fun i => measurable_pi_apply (x i))
  homogeneous _ _ hs hv := log_iSup_rpow (fun i => hv (x i)) hs
  integrable τ _ := integrable_log_iSup R fun i => τ (x i)

/-- The logarithm of the absolute value of an element. -/
theorem log (c : L) : IsHeightFn R fun v => Real.log (v c) where
  measurable := Real.measurable_log.comp (measurable_pi_apply c)
  homogeneous _ _ hs hv := log_rpow_of_nonneg (hv c) hs
  integrable τ _ := integrable_lg R (τ c)

theorem zero : IsHeightFn R fun _ => 0 where
  measurable := measurable_const
  homogeneous _ _ _ _ := (mul_zero _).symm
  integrable _ _ := integrable_zero _ _ _

theorem add (hf : IsHeightFn R f) (hg : IsHeightFn R g) : IsHeightFn R fun v => f v + g v where
  measurable := hf.measurable.add hg.measurable
  homogeneous s v hs hv := by rw [hf.homogeneous s v hs hv, hg.homogeneous s v hs hv, mul_add]
  integrable τ hτ := (hf.integrable τ hτ).add (hg.integrable τ hτ)

theorem const_mul (hf : IsHeightFn R f) (r : ℝ) : IsHeightFn R fun v => r * f v where
  measurable := hf.measurable.const_mul r
  homogeneous s v hs hv := by rw [hf.homogeneous s v hs hv, mul_left_comm]
  integrable τ hτ := (hf.integrable τ hτ).const_mul r

theorem neg (hf : IsHeightFn R f) : IsHeightFn R fun v => -f v := by
  simpa using hf.const_mul (-1)

theorem sub (hf : IsHeightFn R f) (hg : IsHeightFn R g) : IsHeightFn R fun v => f v - g v := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem sum {α : Type*} (s : Finset α) {f : α → (L → ℝ) → ℝ} (hf : ∀ i ∈ s, IsHeightFn R (f i)) :
    IsHeightFn R fun v => ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

theorem max (hf : IsHeightFn R f) (hg : IsHeightFn R g) :
    IsHeightFn R fun v => max (f v) (g v) where
  measurable := hf.measurable.max hg.measurable
  homogeneous s v hs hv := by
    rw [hf.homogeneous s v hs hv, hg.homogeneous s v hs hv, mul_max_of_nonneg _ _ hs.le]
  integrable τ hτ := (hf.integrable τ hτ).sup (hg.integrable τ hτ)

theorem min (hf : IsHeightFn R f) (hg : IsHeightFn R g) :
    IsHeightFn R fun v => min (f v) (g v) where
  measurable := hf.measurable.min hg.measurable
  homogeneous s v hs hv := by
    rw [hf.homogeneous s v hs hv, hg.homogeneous s v hs hv, mul_min_of_nonneg _ _ hs.le]
  integrable τ hτ := (hf.integrable τ hτ).inf (hg.integrable τ hτ)

theorem abs (hf : IsHeightFn R f) : IsHeightFn R fun v => |f v| := by
  simpa only [abs_eq_max_neg] using hf.max hf.neg

/-- The logarithm of the largest absolute value of a finite tuple, where the elements have
weights. -/
theorem log_iSup_weighted {ι : Type*} [Finite ι] (x : ι → L) {ω : ι → (L → ℝ) → ℝ}
    (hω : ∀ i, IsHeightFn R (ω i)) :
    IsHeightFn R fun v => Real.log (⨆ i, v (x i) * Real.exp (ω i v)) where
  measurable := Real.measurable_log.comp (Measurable.iSup fun i =>
    (measurable_pi_apply (x i)).mul (Real.measurable_exp.comp (hω i).measurable))
  homogeneous s v hs hv := by
    rw [← log_iSup_rpow (fun i => mul_nonneg (hv (x i)) (Real.exp_pos _).le) hs]
    congr 1
    refine iSup_congr fun i => ?_
    rw [(hω i).homogeneous s v hs hv, Real.mul_rpow (hv _) (Real.exp_pos _).le, ← Real.exp_mul,
      mul_comm s]
  integrable τ hτ := by
    have := Fintype.ofFinite ι
    have h1 (i) : Integrable (fun w => |Real.log (R.abv w (τ (x i)) *
        Real.exp (ω i fun c => R.abv w (τ c)))|) R.ν := by
      by_cases hi : x i = 0
      · simp [hi]
      · refine ((integrable_lg R (τ (x i))).add ((hω i).integrable τ hτ)).abs.congr
          (.of_forall fun w => ?_)
        have h2 : R.abv w (τ (x i)) ≠ 0 := (R.abv w).ne_zero ((map_ne_zero τ).2 hi)
        simp only [Pi.add_apply]
        rw [Real.log_mul h2 (Real.exp_pos _).ne', Real.log_exp]
        rfl
    refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => h1 i) ?_
      (.of_forall fun w => ?_)
    · exact (Real.measurable_log.comp (Measurable.iSup fun i => (R.measurable_abv _).mul
        (Real.measurable_exp.comp ((hω i).measurable.comp (Measurable.of_eval fun c =>
          R.measurable_abv (τ c)))))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      rcases isEmpty_or_nonempty ι with h | h
      · simp
      · obtain ⟨i, hi⟩ := exists_iSup_eq fun i => R.abv w (τ (x i)) *
          Real.exp (ω i fun c => R.abv w (τ c))
        rw [hi]
        exact Finset.single_le_sum (f := fun i => |Real.log (R.abv w (τ (x i)) *
          Real.exp (ω i fun c => R.abv w (τ c)))|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- The composition with an embedding that preserves the height. -/
theorem comp (hf : IsHeightFn R f) {τ : L →+* L} (hτ : Preserves H τ) :
    IsHeightFn R fun v => f fun c => v (τ c) where
  measurable := hf.measurable.comp (Measurable.of_eval fun c => measurable_pi_apply (τ c))
  homogeneous s v hs hv := hf.homogeneous s (fun c => v (τ c)) hs fun _ => hv _
  integrable σ hσ := hf.integrable (σ.comp τ) (hσ.comp hτ)

/-- The restriction to a set of absolute values that is invariant under powers. -/
theorem indicator (hf : IsHeightFn R f) {A : Set (L → ℝ)} (hA : MeasurableSet A)
    (hA' : ∀ (s : ℝ) (v : L → ℝ), 0 < s → (∀ c, 0 ≤ v c) → ((fun c => v c ^ s) ∈ A ↔ v ∈ A)) :
    IsHeightFn R (A.indicator f) where
  measurable := hf.measurable.indicator hA
  homogeneous s v hs hv := by
    by_cases h : v ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hA' s v hs hv).2 h),
        hf.homogeneous s v hs hv]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((hA' s v hs hv).1 h'),
        mul_zero]
  integrable τ hτ := (hf.integrable τ hτ).indicator
    ((Measurable.of_eval fun c => R.measurable_abv (τ c)) hA)

/-- **The integral of a height function is invariant** under embeddings that preserve the
height. -/
theorem integral_comp [Countable L] (hf : IsHeightFn R f) {τ : L →+* L} (hτ : Preserves H τ) :
    ∫ w, f (fun c => R.abv w (τ c)) ∂R.ν = ∫ w, f (R.abv w) ∂R.ν :=
  integral_law_abv R hτ (z := fun c : L => c) hf.measurable hf.homogeneous (hf.integrable τ hτ)
    hf.integrable_abv

end IsHeightFn

/-! ### The contribution of the number of terms -/

/-- The number `log (max |1| |N|)`, which is `log N` if the absolute value is Archimedean and `0`
otherwise. -/
noncomputable def archLog (N : ℕ) (v : L → ℝ) : ℝ :=
  Real.log (⨆ i : Fin 2, v ((![1, (N : L)] : Fin 2 → L) i))

theorem isHeightFn_archLog {R : H.Repr} (N : ℕ) : IsHeightFn R (archLog N) :=
  IsHeightFn.log_iSup _

theorem iSup_fin_two (f : Fin 2 → ℝ) : ⨆ i, f i = max (f 0) (f 1) := by
  refine le_antisymm (ciSup_le fun i => ?_) (max_le ?_ ?_)
  · fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]
  · exact le_ciSup (Set.finite_range f).bddAbove 0
  · exact le_ciSup (Set.finite_range f).bddAbove 1

/-- The factor `P0160.archFactor` in terms of the absolute value of `N`. -/
theorem exp_archLog (R : H.Repr) (w : R.Ω) {N : ℕ} (hN : 0 < N) :
    Real.exp (archLog N (R.abv w)) = archFactor (R.abv w) N := by
  have h1 : archLog N (R.abv w) = Real.log (max 1 (R.abv w (N : L))) := by
    rw [archLog, iSup_fin_two]
    simp
  rw [h1, Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
  by_cases hw : IsNonarchimedean (R.abv w)
  · rw [archFactor_of_isNonarchimedean hw, max_eq_left]
    have h2 := sum_le_of_isNonarchimedean hw (Finset.range N) (x := fun _ => (1 : L)) zero_le_one
      fun _ _ => (map_one _).le
    simpa using h2
  · obtain ⟨σ, hσ⟩ := R.exists_ringHom w hw
    rw [archFactor_of_archimedean hw, hσ, map_natCast, Complex.norm_natCast, max_eq_right]
    exact_mod_cast hN

theorem archLog_nonneg (R : H.Repr) (w : R.Ω) (N : ℕ) : 0 ≤ archLog N (R.abv w) := by
  rw [archLog, iSup_fin_two]
  exact Real.log_nonneg ((R.abv w).map_one.symm.le.trans (le_max_left _ _))

/-- **Properties of almost all absolute values.** Let `A` be a set of absolute values that is
invariant under powers and contains almost all `|·|_w`. If the embedding `τ` preserves the height,
then `A` contains almost all absolute values `|τ(·)|_w` that are not trivial. -/
theorem ae_comp [Countable L] {R : H.Repr} {A : Set (L → ℝ)} (hA : MeasurableSet A)
    (hA' : ∀ (s : ℝ) (v : L → ℝ), 0 < s → (∀ c, 0 ≤ v c) → ((fun c => v c ^ s) ∈ A ↔ v ∈ A))
    (h : ∀ᵐ w ∂R.ν, (R.abv w : L → ℝ) ∈ A) {τ : L →+* L} (hτ : Preserves H τ) :
    ∀ᵐ w ∂R.ν, (∃ c, lg R w (τ c) ≠ 0) → (fun c => R.abv w (τ c)) ∈ A := by
  have key (c : L) : ∀ᵐ w ∂R.ν, lg R w (τ c) ≠ 0 → (fun c => R.abv w (τ c)) ∈ A := by
    have h1 : IsHeightFn R (Aᶜ.indicator fun v => |Real.log (v c)|) :=
      (IsHeightFn.log c).abs.indicator hA.compl fun s v hs hv => not_congr (hA' s v hs hv)
    have h2 := h1.integral_comp hτ
    have h3 : ∫ w, Aᶜ.indicator (fun v => |Real.log (v c)|) (R.abv w) ∂R.ν = 0 := by
      refine (integral_congr_ae (h.mono fun w hw => ?_)).trans (integral_zero _ _)
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hw) _
    rw [h3, integral_eq_zero_iff_of_nonneg (fun w => Set.indicator_nonneg (fun _ _ =>
      abs_nonneg _) _) (h1.integrable τ hτ)] at h2
    refine h2.mono fun w hw hc => ?_
    by_contra h4
    change Aᶜ.indicator (fun v => |Real.log (v c)|) (fun c => R.abv w (τ c)) = 0 at hw
    rw [Set.indicator_of_mem h4] at hw
    exact hc (abs_eq_zero.1 hw)
  filter_upwards [ae_all_iff.2 key] with w hw ⟨c, hc⟩
  exact hw c hc

end P0160
