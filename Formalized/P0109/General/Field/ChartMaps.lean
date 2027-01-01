module

public import Formalized.P0109.General.Field.SlopeGroup
import Formalized.P0109.General.Field.ChartInterval
import Formalized.P0109.General.Field.IntervalLemmas
import Formalized.P0109.General.Field.Transport
import Mathlib.Topology.Algebra.Group.Order

/-!
# Functions in the coordinate of a chart

Let `V` be an ordered abelian group with a chart `κ` from an interval of the o-minimal structure
`M`. A function `f : M → M` on this interval becomes a function on `V`, namely `κ ∘ f ∘ κ⁻¹`
(`IntervalChart.chartMap`). Let `f` be definable, continuous and strictly increasing on an interval
`J`. The slopes of the corresponding function on `V` are the germs `y ↦ f (a + y) - f a`, and the
slopes at two points can be compared. On a smaller interval there are three cases.

* All slopes are equal. Then `f` is additive near some points
  (`IntervalChart.exists_isAddNearZero_slope`).
* The slopes are strictly increasing. Then there is a definable field
  (`IntervalChart.IsConvexFun.exists_defField` in the file `SlopeGroup`).
* The slopes are strictly decreasing. Then the slopes of the inverse function are strictly
  increasing (`IntervalChart.eventually_slope_lt_of_inverse`).

So a function that is nowhere additive gives a definable field
(`IntervalChart.exists_defField_of_forall_not_isAddNearZero`). In the file `OfNiceFamily` this is
applied to a line of a nice family.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

/-- Functions that agree on some interval `[0, δ)` are additive near `0` at the same time. -/
theorem IsAddNearZero.congr {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
    [TopologicalSpace V] [OrderTopology V] {l l' : V → V} (h : IsAddNearZero l) (h₀ : l 0 = l' 0)
    (heq : ∀ᶠ y in 𝓝[>] (0 : V), l y = l' y) : IsAddNearZero l' := by
  obtain ⟨δ, hδ, hadd⟩ := h
  obtain ⟨ε, hε, hεl⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hδ).1 heq
  have h₁ : ∀ y, 0 ≤ y → y < ε → l y = l' y := fun y hy hyε =>
    hy.eq_or_lt.elim (fun h => h ▸ h₀) fun h => hεl ⟨h, hyε⟩
  refine ⟨min δ ε, lt_min hδ hε, fun x y hx hy hxy => ?_⟩
  have h₂ : x + y < ε := hxy.trans_le (min_le_right _ _)
  rw [← h₁ _ (add_nonneg hx hy) h₂, ← h₁ x hx ((le_add_of_nonneg_right hy).trans_lt h₂),
    ← h₁ y hy ((le_add_of_nonneg_left hx).trans_lt h₂)]
  exact hadd x y hx hy (hxy.trans_le (min_le_left _ _))

namespace IntervalChart

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [L.Structure M]
  {V : Type w} [AddCommGroup V] [LinearOrder V] (κ : IntervalChart L M V)

theorem strictMonoOn_symm : StrictMonoOn κ.symm κ.target := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
  rw [κ.symm_apply ha, κ.symm_apply hb]
  exact (κ.strictMonoOn.lt_iff_lt ha hb).1 h

theorem isOpen_source [TopologicalSpace M] [OrderTopology M] : IsOpen κ.source := isOpen_Ioo

/-- The function `f` on the domain of the chart as a function on `V`. -/
noncomputable def chartMap (f : M → M) (v : V) : V := κ.toFun (f (κ.symm v))

theorem chartMap_apply (f : M → M) {m : M} (hm : m ∈ κ.source) :
    κ.chartMap f (κ.toFun m) = κ.toFun (f m) :=
  congrArg (fun a => κ.toFun (f a)) (κ.symm_apply hm)

theorem strictMonoOn_chartMap {κ : IntervalChart L M V} {f : M → M} {J : Set M}
    (hJ : J ⊆ κ.source) (hmaps : MapsTo f J κ.source) (hmono : StrictMonoOn f J) :
    StrictMonoOn (κ.chartMap f) (κ.toFun '' J) := by
  rintro - ⟨a, ha, rfl⟩ - ⟨b, hb, rfl⟩ h
  rw [κ.chartMap_apply f (hJ ha), κ.chartMap_apply f (hJ hb)]
  exact κ.strictMonoOn (hmaps ha) (hmaps hb)
    (hmono ha hb ((κ.strictMonoOn.lt_iff_lt (hJ ha) (hJ hb)).1 h))

variable [DenselyOrdered M]

section Topology

variable [TopologicalSpace V] [OrderTopology V]

theorem isOpen_target : IsOpen κ.target := κ.isOpen_image le_rfl le_rfl

variable [TopologicalSpace M] [OrderTopology M]

theorem continuousAt_symm {v : V} (hv : v ∈ κ.target) : ContinuousAt κ.symm v := by
  refine κ.strictMonoOn_symm.continuousAt_of_image_mem_nhds (κ.isOpen_target.mem_nhds hv)
    (mem_of_superset (κ.isOpen_source.mem_nhds (κ.symm_mem v)) fun m hm => ?_)
  exact ⟨κ.toFun m, ⟨m, hm, rfl⟩, κ.symm_apply hm⟩

variable [IsOrderedAddMonoid V]

theorem continuousAt_toFun {m : M} (hm : m ∈ κ.source) : ContinuousAt κ.toFun m :=
  have := κ.densely
  κ.strictMonoOn.continuousAt_of_image_mem_nhds (κ.isOpen_source.mem_nhds hm)
    (κ.isOpen_target.mem_nhds ⟨m, hm, rfl⟩)

/-- For small `y > 0` the element `κ i + y` belongs to a point of a given neighbourhood of `i`, and
this point is larger than `i`. -/
theorem eventually_symm_add {i : M} (hi : i ∈ κ.source) {J : Set M} (hJ : J ∈ 𝓝 i) :
    ∀ᶠ y in 𝓝[>] (0 : V), i < κ.symm (κ.toFun i + y) ∧ κ.symm (κ.toFun i + y) ∈ J ∧
      κ.toFun (κ.symm (κ.toFun i + y)) = κ.toFun i + y := by
  have hit : κ.toFun i ∈ κ.target := ⟨i, hi, rfl⟩
  have h₁ := tendsto_add_nhdsGT (κ.toFun i)
  have h₂ := (κ.continuousAt_symm hit).tendsto.comp h₁
  rw [κ.symm_apply hi] at h₂
  filter_upwards [h₁.eventually (κ.isOpen_target.mem_nhds hit), h₂.eventually hJ,
    self_mem_nhdsWithin] with y h₃ h₄ hy₀
  have h₅ := κ.strictMonoOn_symm hit h₃ (lt_add_of_pos_right _ hy₀)
  rw [κ.symm_apply hi] at h₅
  exact ⟨h₅, h₄, κ.apply_symm h₃⟩

theorem tendsto_symm_add {i : M} (hi : i ∈ κ.source) :
    Tendsto (fun y => κ.symm (κ.toFun i + y)) (𝓝[>] (0 : V)) (𝓝[>] i) :=
  tendsto_nhdsWithin_iff.2 ⟨fun _ hJ => (κ.eventually_symm_add hi hJ).mono fun _ h => h.2.1,
    (κ.eventually_symm_add hi univ_mem).mono fun _ h => h.1⟩

end Topology

variable [IsOrderedAddMonoid V]

section Definable

variable [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]

theorem definableOver_chartMap {f : M → M} (hf : L.DefinableOver (univ : Set M) f) :
    letI := κ.plotSpace; L.DefinableOver (univ : Set M) (κ.chartMap f) := by
  let := κ.plotSpace
  exact κ.definableOver_toFun.comp (hf.comp κ.definableOver_symm)

end Definable

variable [TopologicalSpace M] [OrderTopology M] [TopologicalSpace V] [OrderTopology V]

section Map

variable {κ} {f : M → M} {J : Set M}

theorem continuousOn_chartMap (hJ : J ⊆ κ.source) (hmaps : MapsTo f J κ.source)
    (hcont : ContinuousOn f J) : ContinuousOn (κ.chartMap f) (κ.toFun '' J) := by
  rintro - ⟨m, hm, rfl⟩
  have h₁ : ContinuousWithinAt κ.symm (κ.toFun '' J) (κ.toFun m) :=
    (κ.continuousAt_symm ⟨m, hJ hm, rfl⟩).continuousWithinAt
  have h₂ : MapsTo κ.symm (κ.toFun '' J) J := by
    rintro - ⟨a, ha, rfl⟩
    rwa [κ.symm_apply (hJ ha)]
  have h₃ : ContinuousWithinAt f J (κ.symm (κ.toFun m)) := by
    rw [κ.symm_apply (hJ hm)]
    exact hcont m hm
  have h₄ : ContinuousAt κ.toFun (f (κ.symm (κ.toFun m))) := by
    rw [κ.symm_apply (hJ hm)]
    exact κ.continuousAt_toFun (hmaps hm)
  exact ContinuousAt.comp_continuousWithinAt (f := f ∘ κ.symm) h₄ (h₃.comp h₁ h₂)

/-- The slope of an increasing function tends to `0` from the right. -/
theorem tendsto_slope_chartMap (hJo : IsOpen J) (hJ : J ⊆ κ.source) (hmaps : MapsTo f J κ.source)
    (hcont : ContinuousOn f J) (hmono : StrictMonoOn f J) {m : M} (hm : m ∈ J) :
    Tendsto (slope (κ.chartMap f) (κ.toFun m)) (𝓝[>] (0 : V)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h₁ : Tendsto (fun y => κ.toFun (f (κ.symm (κ.toFun m + y)))) (𝓝[>] (0 : V))
        (𝓝 (κ.toFun (f m))) :=
      (κ.continuousAt_toFun (hmaps hm)).tendsto.comp
        ((hcont.continuousAt (hJo.mem_nhds hm)).tendsto.comp
          ((κ.tendsto_symm_add (hJ hm)).mono_right nhdsWithin_le_nhds))
    have h₂ := h₁.sub_const (κ.toFun (f m))
    rw [sub_self] at h₂
    refine h₂.congr fun y => ?_
    rw [slope, κ.chartMap_apply f (hJ hm)]
    rfl
  · filter_upwards [κ.eventually_symm_add (hJ hm) (hJo.mem_nhds hm)] with y hy
    rw [slope, κ.chartMap_apply f (hJ hm)]
    exact sub_pos.2 (κ.strictMonoOn (hmaps hm) (hmaps hy.2.1) (hmono hm hy.2.1 hy.1))

/-- **The slopes of the inverse function.** Let `g` be the inverse function of `f`. If the slope of
`f` at `g w'` is smaller than the slope at `g w`, then the slope of `g` at `w'` is larger than the
slope at `w`. -/
theorem eventually_slope_lt_of_inverse {g : M → M} {K : Set M} (hJo : IsOpen J) (hKo : IsOpen K)
    (hJ : J ⊆ κ.source) (hK : K ⊆ κ.source) (hf : MapsTo f J K) (hg : MapsTo g K J)
    (hgf : ∀ x ∈ J, g (f x) = x) (hfg : ∀ w ∈ K, f (g w) = w) (hcont : ContinuousOn g K)
    (hmono : StrictMonoOn g K) {w w' : M} (hw : w ∈ K) (hw' : w' ∈ K)
    (h : ∀ᶠ z in 𝓝[>] (0 : V), slope (κ.chartMap f) (κ.toFun (g w')) z <
      slope (κ.chartMap f) (κ.toFun (g w)) z) :
    ∀ᶠ y in 𝓝[>] (0 : V), slope (κ.chartMap g) (κ.toFun w) y <
      slope (κ.chartMap g) (κ.toFun w') y := by
  have hgs : MapsTo g K κ.source := fun x hx => hJ (hg hx)
  have h₁ := tendsto_slope_chartMap hKo hK hgs hcont hmono hw'
  filter_upwards [h₁.eventually h, κ.eventually_symm_add (hK hw) (hKo.mem_nhds hw),
    κ.eventually_symm_add (hK hw') (hKo.mem_nhds hw'),
    h₁.eventually (κ.eventually_symm_add (hgs hw) (hJo.mem_nhds (hg hw)))] with y h₂ h₃ h₄ h₅
  -- the points that belong to `κ w + y` and `κ w' + y`
  generalize hm : κ.symm (κ.toFun w + y) = m at h₃
  generalize hm' : κ.symm (κ.toFun w' + y) = m' at h₄
  have hz' : slope (κ.chartMap g) (κ.toFun w') y = κ.toFun (g m') - κ.toFun (g w') := by
    rw [slope, κ.chartMap_apply g (hK hw'), ← h₄.2.2, κ.chartMap_apply g (hK h₄.2.1)]
  have hz : slope (κ.chartMap g) (κ.toFun w) y = κ.toFun (g m) - κ.toFun (g w) := by
    rw [slope, κ.chartMap_apply g (hK hw), ← h₃.2.2, κ.chartMap_apply g (hK h₃.2.1)]
  generalize slope (κ.chartMap g) (κ.toFun w') y = z' at h₂ h₅ hz' ⊢
  generalize hu : κ.symm (κ.toFun (g w) + z') = u at h₅
  -- the slope of `f` at `g w'` has the value `y` at `z'`
  have h₆ : slope (κ.chartMap f) (κ.toFun (g w')) z' = y := by
    rw [slope, κ.chartMap_apply f (hgs hw'), hz', add_sub_cancel,
      κ.chartMap_apply f (hgs h₄.2.1), hfg _ h₄.2.1, hfg _ hw', h₄.2.2, add_sub_cancel_left]
  have h₇ : slope (κ.chartMap f) (κ.toFun (g w)) z' = κ.toFun (f u) - κ.toFun w := by
    rw [slope, κ.chartMap_apply f (hgs hw), ← h₅.2.2, κ.chartMap_apply f (hJ h₅.2.1), hfg _ hw]
  rw [h₆, h₇, lt_sub_iff_add_lt', ← h₃.2.2,
    κ.strictMonoOn.lt_iff_lt (hK h₃.2.1) (hK (hf h₅.2.1))] at h₂
  have h₈ := hmono h₃.2.1 (hf h₅.2.1) h₂
  rw [hgf _ h₅.2.1, ← κ.strictMonoOn.lt_iff_lt (hgs h₃.2.1) (hJ h₅.2.1), h₅.2.2] at h₈
  rw [hz]
  exact sub_lt_iff_lt_add'.2 h₈

variable [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]

/-- A function with strictly increasing slopes. -/
theorem isConvexFun_chartMap (hf : L.DefinableOver (univ : Set M) f) {lo hi : M} (hlt : lo < hi)
    (hJ : Ioo lo hi ⊆ κ.source) (hmaps : MapsTo f (Ioo lo hi) κ.source)
    (hcont : ContinuousOn f (Ioo lo hi)) (hmono : StrictMonoOn f (Ioo lo hi))
    (hslope : ∀ a ∈ Ioo lo hi, ∀ b ∈ Ioo lo hi, a < b → ∀ᶠ y in 𝓝[>] (0 : V),
      slope (κ.chartMap f) (κ.toFun a) y < slope (κ.chartMap f) (κ.toFun b) y) :
    κ.IsConvexFun lo hi (κ.chartMap f) where
  lo_le := ((Ioo_subset_Ioo_iff hlt).1 hJ).1
  lt := hlt
  le_hi := ((Ioo_subset_Ioo_iff hlt).1 hJ).2
  definable := κ.definableOver_chartMap hf
  continuousOn := continuousOn_chartMap hJ hmaps hcont
  strictMonoOn := strictMonoOn_chartMap hJ hmaps hmono
  slope_lt := by
    rintro - ⟨a, ha, rfl⟩ - ⟨b, hb, rfl⟩ hab
    exact hslope a ha b hb ((κ.strictMonoOn.lt_iff_lt (hJ ha) (hJ hb)).1 hab)

end Map

variable [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]

/-- **A function with equal slopes is additive.** If the slopes of `h` at all points of an interval
are equal, then `h` is additive near some points of the interval. -/
theorem exists_isAddNearZero_slope {h : V → V}
    (hh : letI := κ.plotSpace; L.DefinableOver (univ : Set M) h) {lo hi : M} (hlt : lo < hi)
    (hsub : Ioo lo hi ⊆ κ.source) (heq : ∀ s ∈ Ioo lo hi, ∀ t ∈ Ioo lo hi,
      ∀ᶠ y in 𝓝[>] (0 : V), slope h (κ.toFun s) y = slope h (κ.toFun t) y) :
    ∃ s ∈ Ioo lo hi, IsAddNearZero (slope h (κ.toFun s)) := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hκ := κ.definableOver_toFun
  have hslope := κ.definableOver_slope hh κ.definableOver_toFun
  obtain ⟨s₀, hs₀⟩ := exists_between hlt
  -- the slopes agree on a common interval
  let P : (Fin 1 → M) → M → Prop := fun x t => (κ.lo < t ∧ t < κ.hi) ∧ ∀ u, κ.zero ≤ u → u < t →
    slope h (κ.toFun (x 0)) (κ.toFun u) = slope h (κ.toFun s₀) (κ.toFun u)
  have hP : L.DefinableOver (univ : Set M) fun p : (Fin 1 → M) × M => P p.1 p.2 := by
    have h₁ : L.DefinableOver (univ : Set M) fun z : ((Fin 1 → M) × M) × M =>
        slope h (κ.toFun (z.1.1 0)) (κ.toFun z.2) :=
      hslope.comp (((DefinableOver.apply 0).comp (.comp .fst .fst)).prodMk (hκ.comp .snd))
    have h₂ : L.DefinableOver (univ : Set M) fun z : ((Fin 1 → M) × M) × M =>
        slope h (κ.toFun s₀) (κ.toFun z.2) :=
      hslope.comp ((DefinableOver.const_sort s₀).prodMk (hκ.comp .snd))
    exact .and (.and (.lt (.const_sort _) .snd) (.lt .snd (.const_sort _))) (.forall_elem
      (P := fun (p : (Fin 1 → M) × M) u => κ.zero ≤ u → u < p.2 →
        slope h (κ.toFun (p.1 0)) (κ.toFun u) = slope h (κ.toFun s₀) (κ.toFun u))
      (.imp (.le (.const_sort _) .snd) (.imp (.lt .snd (.comp .snd .fst)) (h₁.eq_ordered h₂))))
  have hslope₀ : ∀ a, slope h a 0 = 0 := fun a => by rw [slope, add_zero, sub_self]
  obtain ⟨a', b', d, hbox, hd, hPd⟩ := exists_box_forall_right_const hP κ.zero
    (a := fun _ => lo) (b := fun _ => hi) (fun _ => hlt) fun x hx => by
      obtain ⟨a, ha, ha₀, h⟩ := κ.eventually_nhdsGT_iff.1 (heq (x 0) (hx 0) s₀ hs₀)
      filter_upwards [Ioo_mem_nhdsGT ha₀] with t ht
      refine ⟨⟨κ.lo_lt_zero.trans ht.1, ht.2.trans ha.2⟩, fun u hu₀ hut => ?_⟩
      rcases hu₀.eq_or_lt with rfl | hu₀
      · rw [κ.map_zero, hslope₀, hslope₀]
      · exact h u hu₀ (hut.trans ht.2)
  obtain ⟨t₀, ht₀, ht₀d⟩ := exists_between hd
  obtain ⟨s, hs₁, hs₂⟩ := exists_between (hbox.lt 0)
  obtain ⟨s', hs'₁, hs'₂⟩ := exists_between hs₂
  have hmem : ∀ r ∈ Ioo (a' 0) (b' 0), (fun _ => r) ∈ box a' b' := fun r hr i =>
    Subsingleton.elim 0 i ▸ hr
  have hJ : Ioo (a' 0) (b' 0) ⊆ Ioo lo hi := Ioo_subset_Ioo (hbox.left 0) (hbox.right 0)
  have ht : t₀ ∈ κ.source := (hPd _ (hmem s ⟨hs₁, hs₂⟩) t₀ ⟨ht₀, ht₀d⟩).1
  have key : ∀ r ∈ Ioo (a' 0) (b' 0), ∀ y, 0 ≤ y → y < κ.toFun t₀ →
      slope h (κ.toFun r) y = slope h (κ.toFun s₀) y := fun r hr y hy hyt => by
    obtain ⟨u, hu, rfl⟩ := κ.ordConnected.out κ.zero_mem_target ⟨t₀, ht, rfl⟩ ⟨hy, hyt.le⟩
    refine (hPd _ (hmem r hr) t₀ ⟨ht₀, ht₀d⟩).2 u ?_ ((κ.strictMonoOn.lt_iff_lt hu ht).1 hyt)
    rwa [← κ.strictMonoOn.le_iff_le κ.zero_mem_source hu, κ.map_zero]
  have hsJ : s ∈ κ.source := hsub (hJ ⟨hs₁, hs₂⟩)
  have hsJ' : s' ∈ κ.source := hsub (hJ ⟨hs₁.trans hs'₁, hs'₂⟩)
  have ht₀' := κ.strictMonoOn κ.zero_mem_source ht ht₀
  rw [κ.map_zero] at ht₀'
  refine ⟨s, hJ ⟨hs₁, hs₂⟩, min (κ.toFun t₀) (κ.toFun s' - κ.toFun s),
    lt_min ht₀' (sub_pos.2 (κ.strictMonoOn hsJ hsJ' hs'₁)), fun x y hx hy hxy => ?_⟩
  have h₁ : y < κ.toFun t₀ :=
    ((le_add_of_nonneg_left hx).trans_lt hxy).trans_le (min_le_left _ _)
  have h₂ : κ.toFun s + x < κ.toFun s' := lt_sub_iff_add_lt'.1
    (((le_add_of_nonneg_right hy).trans_lt hxy).trans_le (min_le_right _ _))
  obtain ⟨r, hr, hrx⟩ := κ.ordConnected.out ⟨s, hsJ, rfl⟩ ⟨s', hsJ', rfl⟩
    ⟨le_add_of_nonneg_right hx, h₂.le⟩
  have hsr : s ≤ r := by
    rw [← κ.strictMonoOn.le_iff_le hsJ hr, hrx]
    exact le_add_of_nonneg_right hx
  have hrs : r < s' := by rwa [← κ.strictMonoOn.lt_iff_lt hr hsJ', hrx]
  have h₃ := (key r ⟨hs₁.trans_le hsr, hrs.trans hs'₂⟩ y hy h₁).trans
    (key s ⟨hs₁, hs₂⟩ y hy h₁).symm
  rw [hrx] at h₃
  rw [← h₃]
  simp only [slope, ← add_assoc]
  abel

/-- **A field from a function that is nowhere additive.** Let `f` be a definable, continuous and
strictly increasing function on an interval `(lo, hi)`, regarded as a function on `V`. If `f` is not
additive near any point of the interval, then there is a definable field. Its universe is contained
in the interval or in its image. -/
theorem exists_defField_of_forall_not_isAddNearZero {f : M → M}
    (hf : L.DefinableOver (univ : Set M) f) {lo hi : M} (hlt : lo < hi)
    (hsub : Ioo lo hi ⊆ κ.source) (hmaps : MapsTo f (Ioo lo hi) κ.source)
    (hcont : ContinuousOn f (Ioo lo hi)) (hmono : StrictMonoOn f (Ioo lo hi))
    (hadd : ∀ m ∈ Ioo lo hi, ¬ IsAddNearZero (slope (κ.chartMap f) (κ.toFun m))) :
    ∃ (E : Type w) (_ : Field E) (_ : LinearOrder E) (C : DefField L M E),
      IsStrictOrderedRing E ∧ range C.code ⊆ Ioo lo hi ∪ f '' Ioo lo hi := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hh := κ.definableOver_chartMap hf
  have hslope := κ.definableOver_slope hh κ.definableOver_toFun
  -- the preorder that is given by the slopes
  let R : M → M → Prop := fun s t => ∀ᶠ y in 𝓝[>] (0 : V),
    slope (κ.chartMap f) (κ.toFun s) y ≤ slope (κ.chartMap f) (κ.toFun t) y
  have hR : L.DefinableOver (univ : Set M) fun p : M × M => R p.1 p.2 :=
    κ.definableOver_eventually_nhdsGT (P := fun (p : M × M) y =>
      slope (κ.chartMap f) (κ.toFun p.1) y ≤ slope (κ.chartMap f) (κ.toFun p.2) y)
      ((hslope.comp ((DefinableOver.fst.comp .fst).prodMk .snd)).le_ordered
        (hslope.comp ((DefinableOver.snd.comp .fst).prodMk .snd)))
  have hor : ∀ s t, (∀ᶠ y in 𝓝[>] (0 : V),
      slope (κ.chartMap f) (κ.toFun s) y ≤ slope (κ.chartMap f) (κ.toFun t) y) ∨
        ∀ᶠ y in 𝓝[>] (0 : V),
          slope (κ.chartMap f) (κ.toFun t) y < slope (κ.chartMap f) (κ.toFun s) y := fun s t => by
    have h₁ : ∀ a : M, L.DefinableOver (univ : Set M) (slope (κ.chartMap f) (κ.toFun a)) :=
      fun a => hslope.comp (g := fun y : V => (a, y)) ((DefinableOver.const_sort a).prodMk .id)
    exact (κ.eventually_nhdsGT_or ((h₁ s).le_ordered (h₁ t))).imp_right
      fun h => h.mono fun y hy => not_le.1 hy
  obtain ⟨lo', hi', hlo, hlt', hhi, hcases⟩ := exists_interval_of_total hR hlt
    fun s _ t _ => (hor s t).imp_right fun h => h.mono fun _ h => h.le
  have hJ : Ioo lo' hi' ⊆ Ioo lo hi := Ioo_subset_Ioo hlo hhi
  rcases hcases with h | h | h
  · -- all slopes are equal
    obtain ⟨s, hs, hs'⟩ := κ.exists_isAddNearZero_slope hh hlt' (hJ.trans hsub)
      fun s hs t ht => ((h s hs t ht).and (h t ht s hs)).mono
        fun y hy => le_antisymm hy.1 hy.2
    exact absurd hs' (hadd s (hJ hs))
  · -- the slopes are strictly increasing
    obtain ⟨E, _, _, C, hE, hC⟩ := (isConvexFun_chartMap hf hlt' (hJ.trans hsub)
      (hmaps.mono_left hJ) (hcont.mono hJ) (hmono.mono hJ)
        fun a ha b hb hab => (hor b a).resolve_left (h a ha b hb hab)).exists_defField
    exact ⟨E, _, _, C, hE, (hC.trans hJ).trans subset_union_left⟩
  · -- the slopes are strictly decreasing: consider the inverse function
    obtain ⟨p, hp₁, hp₂⟩ := exists_between hlt'
    obtain ⟨q, hpq, hq₂⟩ := exists_between hp₂
    have hpqJ : Icc p q ⊆ Ioo lo' hi' := fun x hx =>
      ⟨hp₁.trans_le hx.1, hx.2.trans_lt hq₂⟩
    obtain ⟨g, hg, hgc, hgm, hgr, hgl⟩ := exists_inverse_of_strictMonoOn hf hpq
      (hcont.mono (hpqJ.trans hJ)) (hmono.mono (hpqJ.trans hJ))
    have hpqJ' : Ioo p q ⊆ Ioo lo hi := Ioo_subset_Icc_self.trans (hpqJ.trans hJ)
    have hfpq : f p < f q := hmono (hJ (hpqJ (left_mem_Icc.2 hpq.le)))
      (hJ (hpqJ (right_mem_Icc.2 hpq.le))) hpq
    have hK : Ioo (f p) (f q) ⊆ f '' Ioo lo hi := fun w hw =>
      ⟨g w, hpqJ' (hgr w hw).1, (hgr w hw).2⟩
    have hKs : Ioo (f p) (f q) ⊆ κ.source := hK.trans hmaps.image_subset
    have hfm : MapsTo f (Ioo p q) (Ioo (f p) (f q)) := fun x hx =>
      ⟨hmono (hJ (hpqJ (left_mem_Icc.2 hpq.le))) (hpqJ' hx) hx.1,
        hmono (hpqJ' hx) (hJ (hpqJ (right_mem_Icc.2 hpq.le))) hx.2⟩
    have hgJ : ∀ {w}, w ∈ Ioo (f p) (f q) → g w ∈ Ioo lo' hi' := fun hw =>
      hpqJ (Ioo_subset_Icc_self (hgr _ hw).1)
    obtain ⟨E, _, _, C, hE, hC⟩ := (isConvexFun_chartMap (κ := κ) hg hfpq hKs
      (fun w hw => hsub (hpqJ' (hgr w hw).1)) hgc hgm fun w hw w' hw' hww' =>
        eventually_slope_lt_of_inverse isOpen_Ioo isOpen_Ioo (hpqJ'.trans hsub) hKs hfm
          (fun w hw => (hgr w hw).1) hgl (fun w hw => (hgr w hw).2) hgc hgm hw hw'
          ((hor _ _).resolve_left (h _ (hgJ hw) _ (hgJ hw') (hgm hw hw' hww')))).exists_defField
    exact ⟨E, _, _, C, hE, (hC.trans hK).trans subset_union_right⟩

end IntervalChart

end P0109.General
