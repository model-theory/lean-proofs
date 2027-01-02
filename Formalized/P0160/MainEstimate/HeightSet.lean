module

public import Formalized.P0160.MainEstimate.SmallVectorsEnd

/-!
# Sets of absolute values and the mean of a height function

A set of absolute values is a height set (`P0160.IsHeightSet`) if it is measurable and invariant
under powers. Height functions can be defined by cases on such a set (`P0160.IsHeightFn.ite`).

The integral of a height function `f` over all places is `P0160.mean R f`. It is linear in `f`, it
does not change if an embedding that preserves the height is applied, and it is monotone with
respect to inequalities at almost every place.
-/

@[expose] public section

open P0102 MeasureTheory Filter Topology

universe w

namespace P0160

variable {e : ℝ} {L : Type w}

/-- A set of absolute values that is measurable and invariant under powers. -/
structure IsHeightSet (A : Set (L → ℝ)) : Prop where
  measurable : MeasurableSet A
  rpow_mem_iff : ∀ (s : ℝ) (v : L → ℝ), 0 < s → (∀ c, 0 ≤ v c) → ((fun c => v c ^ s) ∈ A ↔ v ∈ A)

namespace IsHeightSet

variable {A B : Set (L → ℝ)}

theorem compl (hA : IsHeightSet A) : IsHeightSet Aᶜ :=
  ⟨hA.1.compl, fun s v hs hv => not_congr (hA.2 s v hs hv)⟩

theorem inter (hA : IsHeightSet A) (hB : IsHeightSet B) : IsHeightSet (A ∩ B) :=
  ⟨hA.1.inter hB.1, fun s v hs hv => and_congr (hA.2 s v hs hv) (hB.2 s v hs hv)⟩

theorem union (hA : IsHeightSet A) (hB : IsHeightSet B) : IsHeightSet (A ∪ B) :=
  ⟨hA.1.union hB.1, fun s v hs hv => or_congr (hA.2 s v hs hv) (hB.2 s v hs hv)⟩

theorem iInter {ι : Type*} [Countable ι] {A : ι → Set (L → ℝ)} (hA : ∀ i, IsHeightSet (A i)) :
    IsHeightSet (⋂ i, A i) :=
  ⟨MeasurableSet.iInter fun i => (hA i).1, fun s v hs hv => by
    simp only [Set.mem_iInter]
    exact forall_congr' fun i => (hA i).2 s v hs hv⟩

theorem iUnion {ι : Type*} [Countable ι] {A : ι → Set (L → ℝ)} (hA : ∀ i, IsHeightSet (A i)) :
    IsHeightSet (⋃ i, A i) :=
  ⟨MeasurableSet.iUnion fun i => (hA i).1, fun s v hs hv => by
    simp only [Set.mem_iUnion]
    exact exists_congr fun i => (hA i).2 s v hs hv⟩

variable [Field L] {H : GVFHeight e L} {R : H.Repr} {f g : (L → ℝ) → ℝ}

/-- The set where one height function is at most another one. -/
theorem le (hf : IsHeightFn R f) (hg : IsHeightFn R g) : IsHeightSet {v | f v ≤ g v} :=
  ⟨measurableSet_le hf.measurable hg.measurable, fun s v hs hv => by
    change f _ ≤ g _ ↔ f v ≤ g v
    rw [hf.homogeneous s v hs hv, hg.homogeneous s v hs hv]
    exact mul_le_mul_iff_right₀ hs⟩

/-- The set where a height function is positive. -/
theorem pos (hf : IsHeightFn R f) : IsHeightSet {v | 0 < f v} := by
  have h1 : {v | 0 < f v} = {v | f v ≤ 0}ᶜ := by
    ext v
    simp
  rw [h1]
  exact (le hf IsHeightFn.zero).compl

omit [Field L] in
/-- The set of the absolute values for which an element has the absolute value at most `1`. -/
theorem abv_le_one (c : L) : IsHeightSet {v : L → ℝ | v c ≤ 1} :=
  ⟨measurableSet_le (measurable_pi_apply c) measurable_const, fun s v hs hv => by
    change v c ^ s ≤ 1 ↔ v c ≤ 1
    have h1 := Real.rpow_le_rpow_iff (hv c) zero_le_one hs
    rwa [Real.one_rpow] at h1⟩

/-- The set of the absolute values that are trivial on a subfield. -/
theorem trivial [Countable L] (E : Subfield L) :
    IsHeightSet {v : L → ℝ | ∀ c ∈ E, Real.log (v c) = 0} := by
  have h1 : {v : L → ℝ | ∀ c ∈ E, Real.log (v c) = 0} = ⋂ c : E, {v | Real.log (v c) = 0} := by
    ext v
    simp
  rw [h1]
  refine iInter fun c => ⟨(Real.measurable_log.comp (measurable_pi_apply (c : L)))
    (measurableSet_singleton 0), fun s v hs hv => ?_⟩
  change Real.log (v c ^ s) = 0 ↔ Real.log (v c) = 0
  rw [log_rpow_of_nonneg (hv c) hs, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hs.ne', .inr⟩

end IsHeightSet

variable [Field L] {H : GVFHeight e L}

namespace IsHeightFn

variable {R : H.Repr} {f g : (L → ℝ) → ℝ} {A : Set (L → ℝ)}

/-- Height functions that are defined by cases. -/
theorem ite [DecidablePred (· ∈ A)] (hA : IsHeightSet A) (hf : IsHeightFn R f)
    (hg : IsHeightFn R g) : IsHeightFn R fun v => if v ∈ A then f v else g v := by
  have h1 := (hf.indicator hA.1 hA.2).add (hg.indicator hA.compl.1 hA.compl.2)
  have h2 : (fun v => if v ∈ A then f v else g v) =
      fun v => A.indicator f v + Aᶜ.indicator g v := by
    funext v
    by_cases hv : v ∈ A
    · simp [hv]
    · simp [hv]
  rw [h2]
  exact h1

theorem indicator' (hA : IsHeightSet A) (hf : IsHeightFn R f) : IsHeightFn R (A.indicator f) :=
  hf.indicator hA.1 hA.2

end IsHeightFn

/-- The integral of a function of absolute values over all places. -/
noncomputable def mean (R : H.Repr) (f : (L → ℝ) → ℝ) : ℝ := ∫ w, f (R.abv w) ∂R.ν

section Mean

variable {R : H.Repr} {f g : (L → ℝ) → ℝ}

theorem mean_add (hf : IsHeightFn R f) (hg : IsHeightFn R g) :
    mean R (fun v => f v + g v) = mean R f + mean R g :=
  integral_add hf.integrable_abv hg.integrable_abv

theorem mean_sub (hf : IsHeightFn R f) (hg : IsHeightFn R g) :
    mean R (fun v => f v - g v) = mean R f - mean R g :=
  integral_sub hf.integrable_abv hg.integrable_abv

theorem mean_const_mul (r : ℝ) (f : (L → ℝ) → ℝ) : mean R (fun v => r * f v) = r * mean R f :=
  integral_const_mul _ _

theorem mean_sum {α : Type*} (s : Finset α) {f : α → (L → ℝ) → ℝ}
    (hf : ∀ i ∈ s, IsHeightFn R (f i)) :
    mean R (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, mean R (f i) :=
  integral_finsetSum _ fun i hi => (hf i hi).integrable_abv

theorem mean_mono (hf : IsHeightFn R f) (hg : IsHeightFn R g)
    (h : ∀ᵐ w ∂R.ν, f (R.abv w) ≤ g (R.abv w)) : mean R f ≤ mean R g :=
  integral_mono_ae hf.integrable_abv hg.integrable_abv h

theorem mean_nonneg (h : ∀ᵐ w ∂R.ν, 0 ≤ f (R.abv w)) : 0 ≤ mean R f :=
  integral_nonneg_of_ae h

theorem mean_congr (h : ∀ᵐ w ∂R.ν, f (R.abv w) = g (R.abv w)) : mean R f = mean R g :=
  integral_congr_ae h

theorem mean_comp [Countable L] (hf : IsHeightFn R f) {τ : L →+* L} (hτ : Preserves H τ) :
    mean R (fun v => f fun c => v (τ c)) = mean R f :=
  hf.integral_comp hτ

/-- **Dominated convergence** for a sequence of height functions whose values are at last `0`, or
tend to `0`, at almost every place. -/
theorem tendsto_mean_zero {F : ℕ → (L → ℝ) → ℝ} (hF : ∀ N, IsHeightFn R (F N))
    (hg : IsHeightFn R g) (h : ∀ N, ∀ᵐ w ∂R.ν, |F N (R.abv w)| ≤ g (R.abv w))
    (hlim : ∀ᵐ w ∂R.ν, Tendsto (fun N => F N (R.abv w)) atTop (𝓝 0)) :
    Tendsto (fun N => mean R (F N)) atTop (𝓝 0) := by
  have h1 := tendsto_integral_of_dominated_convergence (μ := R.ν)
    (F := fun N w => F N (R.abv w)) (f := fun _ => 0) (fun w => g (R.abv w))
    (fun N => (hF N).integrable_abv.aestronglyMeasurable) hg.integrable_abv h hlim
  rwa [integral_zero] at h1

end Mean

end P0160
