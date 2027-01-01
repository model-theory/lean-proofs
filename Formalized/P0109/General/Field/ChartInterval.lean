module

public import Formalized.P0109.General.Field.ChartedGroup
import Mathlib.Topology.Algebra.Group.Order

/-!
# Intervals of a chart

Let `V` be an ordered abelian group with a chart from an interval of the o-minimal structure `M`.

* `IntervalChart.isOpen_image`, `IntervalChart.ordConnected_image`: an interval of `M` that is
  contained in the domain of the chart is mapped onto an open convex subset of `V`.
* `IntervalChart.exists_apply_eq_zero`: the intermediate value theorem for definable continuous
  functions on a closed interval that is contained in the image of the chart. The group `V` need not
  be complete, so the theorem does not hold for all continuous functions.
* `IntervalChart.le_of_eventually_lt`: a definable continuous function `g` on `[a, b]` that is
  increasing to the right of every point of `(a, b)` satisfies `g a ≤ g b`.

These facts are used for additive functions (file `AdditiveGerms`) and for functions with increasing
slopes (file `ConvexFun`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [L.Structure M] {V : Type w}
  [AddCommGroup V] [LinearOrder V]

namespace IntervalChart

variable (κ : IntervalChart L M V) {lo hi : M}

/-- The chart maps intervals to convex sets. -/
theorem ordConnected_image (hlo : κ.lo ≤ lo) (hhi : hi ≤ κ.hi) :
    (κ.toFun '' Ioo lo hi).OrdConnected := by
  have hsub : Ioo lo hi ⊆ κ.source := Ioo_subset_Ioo hlo hhi
  refine ⟨?_⟩
  rintro - ⟨a, ha, rfl⟩ - ⟨b, hb, rfl⟩ v ⟨hv₁, hv₂⟩
  obtain ⟨c, hc, rfl⟩ := κ.ordConnected.out ⟨a, hsub ha, rfl⟩ ⟨b, hsub hb, rfl⟩ ⟨hv₁, hv₂⟩
  exact ⟨c, ⟨ha.1.trans_le ((κ.strictMonoOn.le_iff_le (hsub ha) hc).1 hv₁),
    ((κ.strictMonoOn.le_iff_le hc (hsub hb)).1 hv₂).trans_lt hb.2⟩, rfl⟩

/-- The points of the image of the chart are definable constants. -/
theorem definableOver_const [L.IsOrdered] [L.OrderedStructure M] {X : Type*} [PlotSpace L M X]
    {v : V} (hv : v ∈ κ.target) :
    letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun _ : X => v := by
  let := κ.plotSpace
  obtain ⟨m, -, rfl⟩ := hv
  exact κ.definableOver_toFun.comp (g := fun _ : X => m)
    (.const_sort m)

variable [DenselyOrdered M]

include κ in
theorem nontrivial : Nontrivial V := by
  obtain ⟨m, hm₁, hm₂⟩ := exists_between κ.zero_lt_hi
  have h₁ := κ.strictMonoOn κ.zero_mem_source ⟨κ.lo_lt_zero.trans hm₁, hm₂⟩ hm₁
  exact ⟨_, _, h₁.ne⟩

variable [TopologicalSpace V] [OrderTopology V]

/-- The chart maps intervals to open sets. -/
theorem isOpen_image (hlo : κ.lo ≤ lo) (hhi : hi ≤ κ.hi) : IsOpen (κ.toFun '' Ioo lo hi) := by
  have hsub : Ioo lo hi ⊆ κ.source := Ioo_subset_Ioo hlo hhi
  rw [isOpen_iff_mem_nhds]
  rintro - ⟨m, hm, rfl⟩
  obtain ⟨a, ha₁, ha₂⟩ := exists_between hm.1
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hm.2
  have ha : a ∈ Ioo lo hi := ⟨ha₁, ha₂.trans hm.2⟩
  have hb : b ∈ Ioo lo hi := ⟨hm.1.trans hb₁, hb₂⟩
  filter_upwards [Ioo_mem_nhds (κ.strictMonoOn (hsub ha) (hsub hm) ha₂)
    (κ.strictMonoOn (hsub hm) (hsub hb) hb₁)] with v hv
  exact (κ.ordConnected_image hlo hhi).out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨hv.1.le, hv.2.le⟩

variable [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] [IsOrderedAddMonoid V]

/-- **Intermediate value theorem** for definable continuous functions on a closed interval that is
contained in the image of the chart. -/
theorem exists_apply_eq_zero {g : V → V}
    (hg : letI := κ.plotSpace; L.DefinableOver (univ : Set M) g) {a b : V} (ha : a ∈ κ.target)
    (hb : b ∈ κ.target) (hab : a ≤ b) (hcont : ContinuousOn g (Icc a b)) (h₁ : g a ≤ 0)
    (h₂ : 0 ≤ g b) : ∃ c ∈ Icc a b, g c = 0 := by
  classical
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  by_contra! hne
  have ha' : g a < 0 := h₁.lt_of_ne (hne a ⟨le_rfl, hab⟩)
  have hb' : 0 < g b := h₂.lt_of_ne' (hne b ⟨hab, le_rfl⟩)
  have hlt : a < b := hab.lt_of_ne fun h => (h ▸ ha').not_gt hb'
  have hzero : L.DefinableOver (univ : Set M) fun _ : V => (0 : V) :=
    κ.definableOver_const κ.zero_mem_target
  -- the function `v ↦ v` with a jump at the places where `g` changes its sign
  let G : V → V := fun v => v + if g v < 0 then b - a else 0
  have hG : L.DefinableOver (univ : Set M) G :=
    DefinableOver.id.add_ordered (κ.definableOver_ite (hg.lt_ordered hzero)
      ((κ.definableOver_const hb).sub_ordered (κ.definableOver_const ha)) hzero)
  -- near every point the jump is constant
  have key : ∀ v ∈ Icc a b, ∀ᶠ u in 𝓝[Icc a b] v, G u = u + if g v < 0 then b - a else 0 := by
    intro v hv
    rcases (hne v hv).lt_or_gt with h₃ | h₃
    · filter_upwards [(hcont v hv).eventually (gt_mem_nhds h₃)] with u hu
      simp only [G, ite_eq_left h₃, ite_eq_left hu]
    · filter_upwards [(hcont v hv).eventually (lt_mem_nhds h₃)] with u hu
      simp only [G, ite_eq_right h₃.not_gt, ite_eq_right hu.not_gt]
  -- so `G` is strictly increasing, but `G a = G b`
  have hmono := κ.strictMonoOn_of_eventually_lt hG ha hb (fun v hv => ?_) fun v hv => ?_
  · have h₃ := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hlt
    simp only [G, ite_eq_left ha', ite_eq_right hb'.not_gt, add_sub_cancel, add_zero] at h₃
    exact lt_irrefl _ h₃
  · refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (key v hv)
      ((key v hv).self_of_nhdsWithin hv)
    exact (continuous_id.add continuous_const).continuousWithinAt
  · have h₃ : Tendsto (fun y : V => v + y) (𝓝[>] 0) (𝓝[Icc a b] v) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h₄ : Tendsto (fun y : V => v + y) (𝓝 0) (𝓝 (v + 0)) :=
          (continuous_const.add continuous_id).tendsto 0
        rw [add_zero] at h₄
        exact h₄.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hv.2)] with y hy
        exact ⟨hv.1.trans (le_add_of_nonneg_right hy.1.le), (lt_sub_iff_add_lt'.1 hy.2).le⟩
    filter_upwards [h₃.eventually (key v ⟨hv.1, hv.2.le⟩), self_mem_nhdsWithin] with y hy hy₀
    rw [hy, (key v ⟨hv.1, hv.2.le⟩).self_of_nhdsWithin ⟨hv.1, hv.2.le⟩]
    exact add_lt_add_left (lt_add_of_pos_right v hy₀) _

/-- A definable continuous function on `[a, b]` that is increasing to the right of every point of
`(a, b)` satisfies `g a ≤ g b`. -/
theorem le_of_eventually_lt {g : V → V}
    (hg : letI := κ.plotSpace; L.DefinableOver (univ : Set M) g) {a b : V} (ha : a ∈ κ.target)
    (hb : b ∈ κ.target) (hab : a < b) (hcont : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∀ᶠ y in 𝓝[>] (0 : V), g x < g (x + y)) : g a ≤ g b := by
  have := κ.densely
  have := κ.nontrivial
  have h₁ : Tendsto g (𝓝[>] a) (𝓝 (g a)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
    exact (hcont a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self
  refine le_of_tendsto h₁ ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx
  refine (κ.strictMonoOn_of_eventually_lt hg (κ.mem_target_of_mem_Icc ha hb ⟨hx.1.le, hx.2.le⟩) hb
    (hcont.mono (Icc_subset_Icc_left hx.1.le)) (fun v hv => h v ⟨hx.1.trans_le hv.1, hv.2⟩)
      ⟨le_rfl, hx.2.le⟩ ⟨hx.2.le, le_rfl⟩ hx.2).le

end IntervalChart

end P0109.General
