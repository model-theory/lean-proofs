module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Sums of singular powers

Let `κ > 0`, and let `z l` be finitely many different real numbers. We consider the sums

    ∑ l, ∑ i < h, δ (l, i) * (z l - t) ^ (-κ - i),

where `l` runs over the numbers with `z l > t`. Let `a < c ≤ d`, and suppose that the sum is zero
for all `t > a` outside of `[c, d]` and different from the `z l`. Then `δ (l, i) = 0` for all `l`
with `z l > a` (`coeff_eq_zero_of_singSum`).

If `z l` is not in `(c, d]`, then one lets `t` tend to `z l` from the left: the terms with the
number `l` are unbounded, and the others are bounded. If `z l` is in `(c, d]`, then the sum is not
known to be zero for `t` near `z l`. But it is an analytic function of `t`, and it is zero for
`t < c`.
-/

@[expose] public section

open Filter Set Topology

namespace P0069

/-- The sum of the terms with the numbers in `L`. -/
noncomputable def singSum {N h : ℕ} (κ : ℝ) (z : Fin N → ℝ) (δ : Fin N × Fin h → ℝ)
    (L : Finset (Fin N)) (t : ℝ) : ℝ :=
  ∑ l ∈ L, ∑ i : Fin h, δ (l, i) * (z l - t) ^ (-κ - i)

variable {N h : ℕ} {κ : ℝ} {z : Fin N → ℝ} {δ : Fin N × Fin h → ℝ} {L : Finset (Fin N)}

/-- If the sum is zero on an interval whose right end point is the least of the numbers `z l`, then
the coefficients of this number are zero. -/
theorem coeff_eq_zero_of_Ioo (hκ : 0 < κ) {l₀ : Fin N} (hl₀ : l₀ ∈ L)
    (hz : ∀ l ∈ L, l ≠ l₀ → z l₀ < z l) {r : ℝ} (hr : r < z l₀)
    (h0 : ∀ t ∈ Ioo r (z l₀), singSum κ z δ L t = 0) (i : Fin h) : δ (l₀, i) = 0 := by
  classical
  by_contra hi
  -- the largest `i₀` with a nonzero coefficient
  have hne : (Finset.univ.filter fun i : Fin h => δ (l₀, i) ≠ 0).Nonempty := ⟨i, by simpa using hi⟩
  set i₀ := (Finset.univ.filter fun i : Fin h => δ (l₀, i) ≠ 0).max' hne
  have hi₀ : δ (l₀, i₀) ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have hlast (i : Fin h) (hi : i₀ < i) : δ (l₀, i) = 0 := by
    by_contra h
    exact (Finset.le_max' _ i (by simpa using h)).not_gt hi
  have ht0 : Tendsto (fun t => z l₀ - t) (𝓝[<] z l₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun t => z l₀ - t) (𝓝 (z l₀)) (𝓝 (z l₀ - z l₀)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 ht
  have hpow {p : ℝ} (hp : 0 < p) :
      Tendsto (fun t => (z l₀ - t) ^ p) (𝓝[<] z l₀) (𝓝 0) := by
    have h1 := ((Real.continuousAt_rpow_const 0 p (.inr hp.le)).tendsto.mono_left
      nhdsWithin_le_nhds).comp ht0
    rwa [Real.zero_rpow hp.ne'] at h1
  -- the limit of the sum, multiplied by a suitable power
  have hlim : Tendsto (fun t => (z l₀ - t) ^ (κ + i₀) * singSum κ z δ L t) (𝓝[<] z l₀)
      (𝓝 (δ (l₀, i₀))) := by
    have h1 : δ (l₀, i₀) = ∑ l ∈ L, ∑ i : Fin h, if l = l₀ ∧ i = i₀ then δ (l₀, i₀) else 0 := by
      rw [Finset.sum_eq_single_of_mem l₀ hl₀ fun l _ hl => by simp [hl],
        Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _) fun i _ hi => by simp [hi]]
      simp
    rw [h1]
    simp only [singSum, Finset.mul_sum]
    refine tendsto_finsetSum _ fun l hl => tendsto_finsetSum _ fun i _ => ?_
    by_cases hll : l = l₀
    · subst hll
      have h2 : (fun t => δ (l, i) * (z l - t) ^ ((i₀ : ℝ) - i)) =ᶠ[𝓝[<] z l]
          fun t => (z l - t) ^ (κ + i₀) * (δ (l, i) * (z l - t) ^ (-κ - i)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [mul_left_comm, ← Real.rpow_add (sub_pos.2 ht)]
        ring_nf
      refine Tendsto.congr' h2 ?_
      rcases lt_trichotomy i i₀ with h3 | h3 | h3
      · have h4 : (0 : ℝ) < (i₀ : ℝ) - i := sub_pos.2 (by exact_mod_cast h3)
        simpa [h3.ne] using (hpow h4).const_mul (δ (l, i))
      · subst h3
        simp
      · simp [hlast i h3, h3.ne']
    · have h3 := hz l hl hll
      have h4 : Tendsto (fun t => δ (l, i) * (z l - t) ^ (-κ - i)) (𝓝[<] z l₀)
          (𝓝 (δ (l, i) * (z l - z l₀) ^ (-κ - i))) :=
        ((((continuousAt_const.sub continuousAt_id).rpow_const
          (.inl (sub_pos.2 h3).ne')).tendsto).mono_left nhdsWithin_le_nhds).const_mul _
      simpa [hll] using (hpow (by positivity : 0 < κ + i₀)).mul h4
  have hzero : (fun t => (z l₀ - t) ^ (κ + i₀) * singSum κ z δ L t) =ᶠ[𝓝[<] z l₀] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsLT hr] with t ht
    rw [h0 t ht, mul_zero]
  exact hi₀ (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm))

/-- If all numbers `z l` in the sum are at least `m`, then the sum is an analytic function of
`t < m`. So it is zero if it is zero on an interval. -/
theorem singSum_eq_zero_of_Ioo {m : ℝ} (hz : ∀ l ∈ L, m ≤ z l) {r s : ℝ} (hrs : r < s) (hsm : s ≤ m)
    (h0 : ∀ t ∈ Ioo r s, singSum κ z δ L t = 0) : ∀ t < m, singSum κ z δ L t = 0 := by
  have h1 : AnalyticOnNhd ℝ (singSum κ z δ L) (Iio m) := fun t ht => by
    have h2 : singSum κ z δ L =ᶠ[𝓝 t]
        fun t => ∑ l ∈ L, ∑ i : Fin h, δ (l, i) * Real.exp (Real.log (z l - t) * (-κ - i)) := by
      filter_upwards [Iio_mem_nhds ht] with t ht
      refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun i _ => ?_
      rw [Real.rpow_def_of_pos (sub_pos.2 (lt_of_lt_of_le ht (hz l hl)))]
    refine AnalyticAt.congr ?_ h2.symm
    have h3 : ∀ l ∈ L, 0 < z l - t := fun l hl => sub_pos.2 (lt_of_lt_of_le ht (hz l hl))
    refine Finset.analyticAt_fun_sum _ fun l hl => Finset.analyticAt_fun_sum _ fun i _ => ?_
    have h4 := h3 l hl
    fun_prop (disch := assumption)
  have h2 : (r + s) / 2 ∈ Ioo r s := ⟨by linarith, by linarith⟩
  have h3 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Iio
    (h2.2.trans_le hsm) (eventually_of_mem (isOpen_Ioo.mem_nhds h2) h0)
  exact fun t ht => h3 ht

/-- **The coefficients of a sum of singular powers.** Let `a < c ≤ d`, and suppose that for all
`t > a` outside of `[c, d]` and different from the numbers `z l` the sum of the terms with `z l > t`
is zero. Then the coefficients of all numbers `z l > a` are zero. -/
theorem coeff_eq_zero_of_singSum (hκ : 0 < κ) (hz : Function.Injective z) {a c d : ℝ} (hac : a < c)
    (H : ∀ t > a, t ∉ Icc c d → (∀ l, t ≠ z l) → singSum κ z δ {l | t < z l} t = 0) (l : Fin N)
    (hl : a < z l) (i : Fin h) : δ (l, i) = 0 := by
  classical
  -- near `x`, on the left side, the numbers `z l > t` are the numbers `z l ≥ x`
  have hnear (x : ℝ) : ∀ᶠ t in 𝓝[<] x, (∀ l, t ≠ z l) ∧ ∀ l, t < z l ↔ x ≤ z l := by
    have h1 : ∀ᶠ t in 𝓝[<] x, ∀ l, z l < x → z l < t := eventually_all.2 fun l => by
      by_cases h : z l < x
      · filter_upwards [Ioo_mem_nhdsLT h] with t ht _ using ht.1
      · exact .of_forall fun t h' => absurd h' h
    filter_upwards [h1, self_mem_nhdsWithin] with t ht htx
    refine ⟨fun l htl => ?_, fun l => ⟨fun h => ?_, fun h => lt_of_lt_of_le htx h⟩⟩
    · exact (ht l (htl ▸ htx)).ne' htl
    · by_contra h2
      exact (ht l (not_le.1 h2)).not_gt h
  have hinterval {x : ℝ} {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[<] x, P t) : ∃ r < x, ∀ t ∈ Ioo r x, P t :=
    mem_nhdsLT_iff_exists_Ioo_subset.1 h
  -- numbers outside of `(c, d]`
  have h1 (l : Fin N) (hl : a < z l) (hlJ : z l ∉ Ioc c d) (i : Fin h) : δ (l, i) = 0 := by
    have h2 : ∀ᶠ t in 𝓝[<] z l, t ∉ Icc c d := by
      by_cases h3 : z l ≤ c
      · filter_upwards [self_mem_nhdsWithin] with t ht h4
        exact (lt_of_lt_of_le ht h3).not_ge h4.1
      · have h4 : d < z l := by
          by_contra h4
          exact hlJ ⟨not_le.1 h3, not_lt.1 h4⟩
        filter_upwards [Ioo_mem_nhdsLT h4] with t ht h5
        exact ht.1.not_ge h5.2
    obtain ⟨r, hr, h3⟩ := hinterval (((hnear (z l)).and h2).and (Ioo_mem_nhdsLT hl))
    refine coeff_eq_zero_of_Ioo (L := {m | z l ≤ z m}) hκ (by simp) (fun m hm hml => ?_) hr
      (fun t ht => ?_) i
    · exact lt_of_le_of_ne (Finset.mem_filter.1 hm).2 fun h4 => hml (hz h4.symm)
    · obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h3 t ht
      simpa only [h5] using H t h7.1 h6 h4
  by_contra hi
  have hlJ : z l ∈ Ioc c d := by
    by_contra h2
    exact hi (h1 l hl h2 i)
  -- the least number in `(c, d]` with a nonzero coefficient
  let S : Finset (Fin N) := {l | z l ∈ Ioc c d ∧ ∃ i, δ (l, i) ≠ 0}
  obtain ⟨l₀, hl₀, hmin⟩ := S.exists_min_image z ⟨l, by simpa [S] using ⟨hlJ, i, hi⟩⟩
  obtain ⟨hl₀J, i₀, hi₀⟩ : z l₀ ∈ Ioc c d ∧ ∃ i, δ (l₀, i) ≠ 0 := by simpa [S] using hl₀
  refine hi₀ ?_
  obtain ⟨r, hr, h3⟩ := hinterval ((hnear c).and (Ioo_mem_nhdsLT hac))
  have h4 : ∀ t ∈ Ioo r c, singSum κ z δ {m | z l₀ ≤ z m} t = 0 := fun t ht => by
    obtain ⟨⟨h4, h5⟩, h6⟩ := h3 t ht
    have h7 := H t h6.1 (fun h7 => h7.1.not_gt h6.2) h4
    rw [← h7]
    simp only [h5]
    refine Finset.sum_subset (fun m hm => ?_) fun m hm hm' => Finset.sum_eq_zero fun j _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact hl₀J.1.le.trans hm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm hm'
      have h8 : δ (m, j) = 0 := by
        by_cases h9 : z m ∈ Ioc c d
        · by_contra h10
          exact (hmin m (by simpa [S] using ⟨h9, j, h10⟩)).not_gt hm'
        · exact h1 m (hac.trans_le hm) h9 j
      rw [h8, zero_mul]
  have h5 := singSum_eq_zero_of_Ioo (L := {m | z l₀ ≤ z m}) (m := z l₀)
    (fun m hm => (Finset.mem_filter.1 hm).2) hr hl₀J.1.le h4
  refine coeff_eq_zero_of_Ioo (L := {m | z l₀ ≤ z m}) hκ (by simp) (fun m hm hml => ?_)
    (sub_one_lt (z l₀)) (fun t ht => h5 t ht.2) i₀
  exact lt_of_le_of_ne (Finset.mem_filter.1 hm).2 fun h4 => hml (hz h4.symm)

end P0069
