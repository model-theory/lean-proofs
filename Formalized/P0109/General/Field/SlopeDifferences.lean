module

public import Formalized.P0109.General.Field.ConvexFun
import Formalized.Common.FieldSort
import Formalized.P0109.General.Field.ChartInterval
import Formalized.P0109.General.Field.IntervalLemmas
import Mathlib.Topology.Algebra.Group.Order

/-!
# Differences of slopes

Let `V` be an ordered abelian group with a chart, and let `h` be a function on an interval of `V`
whose slopes are strictly increasing (`IntervalChart.IsConvexFun`). We compare the differences of
the slopes of `h` at different places.

* `IsConvexFun.exists_not_slopeSub_lt`: the differences of the slopes at two points of an interval
  `A` are not all greater than the differences of the slopes at the points of two other intervals.
  The idea is that the function `x ↦ h (b + x) - h (a + x)` tends to `0` for `b → a`, while
  `x ↦ h (d + x) - h (c + x)` is a fixed function.
* `IsSmall.add_of_isConvexFun`: the sum of two small functions is small.
* `IsConvexFun.exists_interval_slopeSub`: for some `e > 0` and all `v` in some interval, the
  difference of the slopes at `v + e` and `v` is constant, or strictly increasing, or strictly
  decreasing in `v`, up to small functions.

The file `Slopes` contains the consequences for the group of slopes.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [L.Structure M]
  {V : Type w} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [TopologicalSpace V]

namespace IntervalChart

variable {κ : IntervalChart L M V} {lo hi : M} {h : V → V}

/-- The sum of two small functions is small. -/
theorem IsSmall.add_of_isConvexFun (hh : κ.IsConvexFun lo hi h) {φ ψ : V → V}
    (hφ : IsSmall h (κ.toFun '' Ioo lo hi) φ) (hψ : IsSmall h (κ.toFun '' Ioo lo hi) ψ) :
    IsSmall h (κ.toFun '' Ioo lo hi) fun y => φ y + ψ y := by
  have := κ.densely
  intro c hc d hd hcd
  obtain ⟨m, hm₁, hm₂⟩ := exists_between hcd
  have hm : m ∈ κ.toFun '' Ioo lo hi := hh.ordConnected.out hc hd ⟨hm₁.le, hm₂.le⟩
  filter_upwards [hφ c hc m hm hm₁, hψ m hm d hd hm₂] with y h₁ h₂
  refine (abs_add_le _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq ?_)
  rw [slopeSub, slopeSub, slopeSub]
  abel

variable [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] [OrderTopology V]

/-- Let `A`, `C` and `D` be intervals. The difference of the slopes at two points `b > a` of `A` is
not always greater than the difference of the slopes at a point of `D` and a point of `C`: otherwise
the function `x ↦ h (b + x) - h (a + x)` would grow faster than `x ↦ h (d + x) - h (c + x)`, for all
`b > a` close to `a`. -/
theorem IsConvexFun.exists_not_slopeSub_lt (hh : κ.IsConvexFun lo hi h) {A C D : Set M}
    (hA : IsInterval A) (hC : IsInterval C) (hD : IsInterval D) (hAJ : A ⊆ Ioo lo hi)
    (hCJ : C ⊆ Ioo lo hi) (hDJ : D ⊆ Ioo lo hi) (hCD : ∀ c ∈ C, ∀ d ∈ D, c < d) :
    ∃ a ∈ A, ∃ b ∈ A, a < b ∧ ∃ c ∈ C, ∃ d ∈ D, ¬ ∀ᶠ y in 𝓝[>] (0 : V),
      slopeSub h (κ.toFun c) (κ.toFun d) y < slopeSub h (κ.toFun a) (κ.toFun b) y := by
  by_contra! hcon
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have := κ.densely
  have := κ.nontrivial
  have := κ.neBot_nhdsGT_zero
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨c, hc⟩ := hC.nonempty
  obtain ⟨d, hd⟩ := hD.nonempty
  have hcd : κ.toFun c < κ.toFun d :=
    κ.strictMonoOn (hh.subset_source (hCJ hc)) (hh.subset_source (hDJ hd)) (hCD c hc d hd)
  obtain ⟨a₁, a₂, rfl, hA'⟩ := hh.exists_restrict hA hAJ
  obtain ⟨c₁, c₂, rfl, hC'⟩ := hh.exists_restrict hC hCJ
  obtain ⟨d₁, d₂, rfl, hD'⟩ := hh.exists_restrict hD hDJ
  obtain ⟨x₀, ⟨h₁, h₂, h₃⟩, hx₀⟩ := (((hA'.eventually_add_mem ⟨a, ha, rfl⟩).and
    ((hC'.eventually_add_mem ⟨c, hc, rfl⟩).and (hD'.eventually_add_mem ⟨d, hd, rfl⟩))).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : V))
  have hsubC := image_mono (f := κ.toFun) hCJ
  have hsubD := image_mono (f := κ.toFun) hDJ
  have hmem : ∀ {p q : M} {v : V}, κ.IsConvexFun p q h → v ∈ κ.toFun '' Ioo p q →
      v + x₀ ∈ κ.toFun '' Ioo p q → ∀ x ∈ Icc 0 x₀, v + x ∈ κ.toFun '' Ioo p q :=
    fun {_ _ v} h' hv hv' x hx => h'.ordConnected.out hv hv'
      ⟨le_add_of_nonneg_right hx.1, add_le_add_right hx.2 v⟩
  have hdef : ∀ m : M, L.DefinableOver (univ : Set M) fun x : V => h (κ.toFun m + x) := fun m =>
    hh.definable.comp (DefinableOver.add_ordered (κ.definableOver_toFun.comp (g := fun _ => m)
      (.const_sort m)) .id)
  have h₄ := hh.le_of_increments_lt (k := fun x => h (κ.toFun d + x) - h (κ.toFun c + x))
    ((hdef d).sub_ordered (hdef c)) hx₀ (image_mono hAJ ⟨a, ha, rfl⟩) (image_mono hAJ h₁)
    ((hh.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun x hx =>
      hsubD (hmem hD' ⟨d, hd, rfl⟩ h₃ x hx)).sub (hh.continuousOn.comp (continuous_const.add
        continuous_id).continuousOn fun x hx => hsubC (hmem hC' ⟨c, hc, rfl⟩ h₂ x hx))) ?_
  · simp only [add_zero] at h₄
    exact h₄.not_gt (hh.sub_lt_sub (hsubC ⟨c, hc, rfl⟩) (hsubD h₃) hcd hx₀)
  · filter_upwards [hA'.eventually_nhdsGT_mem ⟨a, ha, rfl⟩ h₁] with b hb x hx
    have hx' : x ∈ Icc 0 x₀ := ⟨hx.1, hx.2.le⟩
    obtain ⟨a', ha', h₅⟩ := hmem hA' ⟨a, ha, rfl⟩ h₁ x hx'
    obtain ⟨b', hb', h₆⟩ := hmem hA' hb.2.1 hb.2.2 x hx'
    obtain ⟨c', hc', h₇⟩ := hmem hC' ⟨c, hc, rfl⟩ h₂ x hx'
    obtain ⟨d', hd', h₈⟩ := hmem hD' ⟨d, hd, rfl⟩ h₃ x hx'
    have hab : a' < b' := by
      rw [← κ.strictMonoOn.lt_iff_lt (hh.subset_source (hAJ ha')) (hh.subset_source (hAJ hb')),
        h₅, h₆]
      exact add_lt_add_left hb.1 x
    refine (hcon a' ha' b' hb' hab c' hc' d' hd').mono fun y hy => ?_
    rw [h₅, h₆, h₇, h₈] at hy
    refine lt_of_eq_of_lt ?_ hy
    rw [slopeSub, slope, slope, add_assoc, add_assoc]
    abel

/-- We compare the differences of slopes at the points `v` and `v + e`. On some interval these
differences do not depend on `v`, up to small functions, or they increase with `v`, or they
decrease. -/
theorem IsConvexFun.exists_interval_slopeSub [NoMinOrder M] [NoMaxOrder M]
    (hh : κ.IsConvexFun lo hi h) {C : Set M} (hC : IsInterval C) (hCJ : C ⊆ Ioo lo hi) :
    ∃ e > 0, ∃ lo' hi', lo' < hi' ∧ Ioo lo' hi' ⊆ C ∧
      (∀ v ∈ κ.toFun '' Ioo lo' hi', v + e ∈ κ.toFun '' C) ∧
      ((∀ v ∈ κ.toFun '' Ioo lo' hi', ∀ w ∈ κ.toFun '' Ioo lo' hi',
          IsSmall h (κ.toFun '' Ioo lo hi) fun y =>
            slopeSub h w (w + e) y - slopeSub h v (v + e) y) ∨
        (∀ v ∈ κ.toFun '' Ioo lo' hi', ∀ w ∈ κ.toFun '' Ioo lo' hi', v < w →
          ∃ c ∈ κ.toFun '' Ioo lo hi, ∃ d ∈ κ.toFun '' Ioo lo hi, c < d ∧
            ∀ᶠ y in 𝓝[>] (0 : V),
              slopeSub h c d y ≤ slopeSub h w (w + e) y - slopeSub h v (v + e) y) ∨
        ∀ v ∈ κ.toFun '' Ioo lo' hi', ∀ w ∈ κ.toFun '' Ioo lo' hi', w < v →
          ∃ c ∈ κ.toFun '' Ioo lo hi, ∃ d ∈ κ.toFun '' Ioo lo hi, c < d ∧
            ∀ᶠ y in 𝓝[>] (0 : V),
              slopeSub h c d y ≤ slopeSub h w (w + e) y - slopeSub h v (v + e) y) := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have := κ.densely
  have := κ.nontrivial
  obtain ⟨c₁, c₂, rfl, hC'⟩ := hh.exists_restrict hC hCJ
  obtain ⟨c₀, hc₀⟩ := exists_between hC'.lt
  obtain ⟨d₀, hd₀, hd₀'⟩ := exists_between hc₀.2
  have hd₀C : d₀ ∈ Ioo c₁ c₂ := ⟨hc₀.1.trans hd₀, hd₀'⟩
  have hlt : ∀ {s t}, s ∈ Ioo lo hi → t ∈ Ioo lo hi → (κ.toFun s < κ.toFun t ↔ s < t) :=
    fun hs ht => κ.strictMonoOn.lt_iff_lt (hh.subset_source hs) (hh.subset_source ht)
  obtain ⟨e, he⟩ : ∃ e, κ.toFun c₀ + e = κ.toFun d₀ := ⟨_, add_sub_cancel _ _⟩
  have he₀ : 0 < e := by
    have h₁ := (hlt (hCJ hc₀) (hCJ hd₀C)).2 hd₀
    rw [← he] at h₁
    exact pos_of_lt_add_right h₁
  have hedef : ∀ {X : Type w} [PlotSpace L M X], L.DefinableOver (univ : Set M) fun _ : X => e :=
    fun {X} _ => ((κ.definableOver_const (X := X) (hC'.subset_target ⟨d₀, hd₀C, rfl⟩)).sub_ordered
      (κ.definableOver_const (hC'.subset_target ⟨c₀, hc₀, rfl⟩))).congr' fun _ => by
        rw [← he, add_sub_cancel_left]
  -- an interval of points `s` such that `s` and `s + e` belong to the given interval
  have hnear : ∀ᶠ v in 𝓝 (κ.toFun c₀), v ∈ κ.toFun '' Ioo c₁ c₂ ∧ v + e ∈ κ.toFun '' Ioo c₁ c₂ := by
    refine .and (hC'.isOpen.mem_nhds ⟨c₀, hc₀, rfl⟩) ?_
    refine ((continuous_id.add continuous_const).continuousAt (x := κ.toFun c₀)).eventually
      (hC'.isOpen.mem_nhds ?_)
    exact ⟨d₀, hd₀C, he.symm⟩
  obtain ⟨u₁, u₂, -, hu₁₂, husub⟩ := exists_Icc_mem_subset_of_mem_nhds hnear
  obtain ⟨hu₁, hu₂⟩ := Icc_mem_nhds_iff.1 hu₁₂
  obtain ⟨⟨a, ha, rfl⟩, -⟩ := husub (left_mem_Icc.2 (hu₁.trans hu₂).le)
  obtain ⟨⟨b, hb, rfl⟩, -⟩ := husub (right_mem_Icc.2 (hu₁.trans hu₂).le)
  have hab : a < b := (hlt (hCJ ha) (hCJ hb)).1 (hu₁.trans hu₂)
  have habC : Ioo a b ⊆ Ioo c₁ c₂ := Ioo_subset_Ioo ha.1.le hb.2.le
  have hadd : ∀ s ∈ Ioo a b, κ.toFun s + e ∈ κ.toFun '' Ioo c₁ c₂ := fun s hs =>
    (husub ⟨((hlt (hCJ ha) (hCJ (habC hs))).2 hs.1).le,
      ((hlt (hCJ (habC hs)) (hCJ hb)).2 hs.2).le⟩).2
  -- the comparison is a definable total relation
  let σ : M → V → V := fun s y => slopeSub h (κ.toFun s) (κ.toFun s + e) y
  have hσ : L.DefinableOver (univ : Set M) fun p : M × V => σ p.1 p.2 :=
    hh.definableOver_slopeSub κ.definableOver_toFun (κ.definableOver_toFun.add_ordered hedef)
  let R : M → M → Prop := fun s t => ∀ c ∈ κ.toFun '' Ioo lo hi, ∀ d ∈ κ.toFun '' Ioo lo hi,
    c < d → ∀ᶠ y in 𝓝[>] (0 : V), σ s y - σ t y < slopeSub h c d y
  have hR : L.DefinableOver (univ : Set M) fun p : M × M => R p.1 p.2 :=
    hh.definableOver_forall_lt_slopeSub (φ := fun (p : M × M) y => σ p.1 y - σ p.2 y)
      ((hσ.comp (g := fun z : (M × M) × V => (z.1.1, z.2)) (by fun_prop)).sub_ordered
        (hσ.comp (g := fun z : (M × M) × V => (z.1.2, z.2)) (by fun_prop)))
  have hσ₁ : ∀ s, L.DefinableOver (univ : Set M) (σ s) := fun s =>
    hσ.comp (g := fun y : V => (s, y)) (.prodMk (.const_sort s) .id)
  have htotal : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, R s t ∨ R t s := by
    intro s _ t _
    refine (κ.eventually_nhdsGT_or ((hσ₁ s).le_ordered (hσ₁ t))).imp
      (fun h₁ c hc d hd hcd => ?_) fun h₁ c hc d hd hcd => ?_
    · filter_upwards [h₁, hh.slope_lt c hc d hd hcd] with y h₂ h₃
      exact (sub_nonpos.2 h₂).trans_lt (sub_pos.2 h₃)
    · filter_upwards [h₁, hh.slope_lt c hc d hd hcd] with y h₂ h₃
      exact (sub_nonpos.2 (not_le.1 h₂).le).trans_lt (sub_pos.2 h₃)
  -- if the relation does not hold, then one of the differences is much larger
  have hnot : ∀ s t, ¬ R s t → ∃ c ∈ κ.toFun '' Ioo lo hi, ∃ d ∈ κ.toFun '' Ioo lo hi, c < d ∧
      ∀ᶠ y in 𝓝[>] (0 : V), slopeSub h c d y ≤ σ s y - σ t y := by
    intro s t h₁
    simp only [R, not_forall] at h₁
    obtain ⟨-, ⟨c, hc, rfl⟩, -, ⟨d, hd, rfl⟩, hcd, h₂⟩ := h₁
    exact ⟨_, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, hcd, ((κ.eventually_nhdsGT_or (((hσ₁ s).sub_ordered
      (hσ₁ t)).lt_ordered (hh.definableOver_slopeSub' c d))).resolve_left h₂).mono
        fun y hy => not_lt.1 hy⟩
  obtain ⟨lo', hi', hlo', hlt', hhi', h₁⟩ := exists_interval_of_total hR hab htotal
  have hsub : Ioo lo' hi' ⊆ Ioo a b := Ioo_subset_Ioo hlo' hhi'
  have hsubJ : ∀ {s}, s ∈ Ioo lo' hi' → s ∈ Ioo lo hi := fun hs => hCJ (habC (hsub hs))
  refine ⟨e, he₀, lo', hi', hlt', hsub.trans habC, ?_, ?_⟩
  · rintro - ⟨s, hs, rfl⟩
    exact hadd s (hsub hs)
  · refine h₁.imp (fun h₂ => ?_) (Or.imp (fun h₂ => ?_) fun h₂ => ?_)
    · rintro - ⟨s, hs, rfl⟩ - ⟨t, ht, rfl⟩ c hc d hd hcd
      filter_upwards [h₂ s hs t ht c hc d hd hcd, h₂ t ht s hs c hc d hd hcd] with y h₃ h₄
      refine abs_lt.2 ⟨?_, h₄⟩
      rw [neg_lt, neg_sub]
      exact h₃
    · rintro - ⟨s, hs, rfl⟩ - ⟨t, ht, rfl⟩ hst
      exact hnot t s (h₂ s hs t ht ((hlt (hsubJ hs) (hsubJ ht)).1 hst))
    · rintro - ⟨s, hs, rfl⟩ - ⟨t, ht, rfl⟩ hst
      exact hnot t s (h₂ t ht s hs ((hlt (hsubJ ht) (hsubJ hs)).1 hst))

end IntervalChart

end P0109.General
