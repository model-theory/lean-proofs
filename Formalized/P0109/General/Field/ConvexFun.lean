module

public import Formalized.P0109.General.Field.ChartedGroup
import Formalized.Common.FieldSort
import Formalized.P0109.General.Field.ChartInterval
import Formalized.P0109.General.Field.ImplicitFunction
import Mathlib.Topology.Algebra.Group.Order

/-!
# Convex functions on an interval of a chart

Let `V` be an ordered abelian group with a chart, and let `h` be a definable, continuous and
strictly increasing function on an interval `J` of `V`. The germ at the right of `0` of the function
`slope h a y = h (a + y) - h a` replaces the derivative of `h` at `a`. Suppose that
`slope h a < slope h b` for `a < b` (`IntervalChart.IsConvexFun`).

* `IsConvexFun.sub_lt_sub`: the increments of `h` on intervals of equal length increase.
* `IsConvexFun.le_of_increments_lt`: the mean value inequality. If the increments of a function `k`
  are smaller than those of `x ↦ h (b + x) - h (a + x)` for all `b > a` close to `a`, then `k` does
  not increase, because for `b → a` the function `x ↦ h (b + x) - h (a + x)` tends to `0`.
* `IsConvexFun.definableOver_invOn`, `IsConvexFun.eventually_invOn`: the inverse function of `h`.
* `IsConvexFun.exists_translate`: for `p` and `q` in `J` there is a function `T` near `p` with
  `T p = q` such that `h (T v) - h v` is constant. Its increments are the substitutions
  `shift h p q` with `slope h q ∘ shift h p q = slope h p`.

A line of a nice family that is not additive is such a function, or its inverse function is (file
`ChartMaps`). The files `SlopeDifferences`, `Slopes` and `SlopeGroup` construct a definable field
from `h`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

section Slope

variable {V : Type w} [AddCommGroup V]

/-- The increment of `h` at the point `a`. The germ of this function at the right of `0` replaces
the derivative of `h` at `a`. -/
def slope (h : V → V) (a y : V) : V := h (a + y) - h a

/-- The difference of the slopes at `d` and `c`. -/
def slopeSub (h : V → V) (c d y : V) : V := slope h d y - slope h c y

open scoped Classical in
/-- The inverse function of the restriction of `h` to `J`. Its value is `0` outside of `h '' J`. -/
noncomputable def invOn (h : V → V) (J : Set V) (w : V) : V :=
  if hw : ∃ u ∈ J, h u = w then hw.choose else 0

/-- The function `θ` with `h (p' + θ y) - h p' = h (p + y) - h p`, for a function `h` that is
injective on `J`. -/
noncomputable def shift (h : V → V) (J : Set V) (p p' y : V) : V :=
  invOn h J (h p' + slope h p y) - p'

end Slope

namespace IntervalChart

section InvOn

variable {V : Type w} [AddCommGroup V] {h : V → V} {J : Set V}

theorem invOn_apply (hinj : InjOn h J) {u : V} (hu : u ∈ J) :
    invOn h J (h u) = u := by
  classical
  have hw : ∃ u' ∈ J, h u' = h u := ⟨u, hu, rfl⟩
  rw [invOn, dite_eq_left hw]
  exact hinj hw.choose_spec.1 hu hw.choose_spec.2

theorem shift_eq (h : V → V) (J : Set V) (p p' y : V) :
    shift h J p p' y = invOn h J (h (p + y) + (h p' - h p)) - p' := by
  rw [shift, slope, show h p' + (h (p + y) - h p) = h (p + y) + (h p' - h p) by abel]

/-- The increments of the function `v ↦ invOn h J (h v + e)` are substitutions. -/
theorem shift_invOn {e v : V} (hv : h (invOn h J (h v + e)) = h v + e)
    (y : V) : shift h J v (invOn h J (h v + e)) y =
      invOn h J (h (v + y) + e) - invOn h J (h v + e) := by
  rw [shift_eq, hv, add_sub_cancel_left]

theorem tendsto_add_nhdsGT [LinearOrder V] [TopologicalSpace V] [IsTopologicalAddGroup V] (p : V) :
    Tendsto (fun y : V => p + y) (𝓝[>] 0) (𝓝 p) := by
  have h₁ : Tendsto (fun y : V => p + y) (𝓝 0) (𝓝 (p + 0)) :=
    (continuous_const.add continuous_id).tendsto 0
  rw [add_zero] at h₁
  exact h₁.mono_left nhdsWithin_le_nhds

end InvOn

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [L.Structure M] {V : Type w}
  [AddCommGroup V] [LinearOrder V] [TopologicalSpace V] (κ : IntervalChart L M V)

/-- The function `h` is definable, continuous and strictly increasing on the interval `J` of `V`
that belongs to the interval `(lo, hi)` of `M`, and its slopes are strictly increasing. -/
structure IsConvexFun (lo hi : M) (h : V → V) : Prop where
  lo_le : κ.lo ≤ lo
  lt : lo < hi
  le_hi : hi ≤ κ.hi
  definable : letI := κ.plotSpace; L.DefinableOver (univ : Set M) h
  continuousOn : ContinuousOn h (κ.toFun '' Ioo lo hi)
  strictMonoOn : StrictMonoOn h (κ.toFun '' Ioo lo hi)
  slope_lt : ∀ a ∈ κ.toFun '' Ioo lo hi, ∀ b ∈ κ.toFun '' Ioo lo hi, a < b →
    ∀ᶠ y in 𝓝[>] (0 : V), slope h a y < slope h b y

/-- A function whose germ is smaller than all differences of slopes of `h`. -/
def IsSmall (h : V → V) (J : Set V) (φ : V → V) : Prop :=
  ∀ c ∈ J, ∀ d ∈ J, c < d → ∀ᶠ y in 𝓝[>] (0 : V), |φ y| < slopeSub h c d y

variable {κ} {lo hi : M} {h : V → V}

theorem IsConvexFun.mono (hh : κ.IsConvexFun lo hi h) {lo' hi' : M} (hlo : lo ≤ lo')
    (hlt : lo' < hi') (hhi : hi' ≤ hi) : κ.IsConvexFun lo' hi' h :=
  have hsub : κ.toFun '' Ioo lo' hi' ⊆ κ.toFun '' Ioo lo hi := image_mono (Ioo_subset_Ioo hlo hhi)
  { lo_le := hh.lo_le.trans hlo
    lt := hlt
    le_hi := hhi.trans hh.le_hi
    definable := hh.definable
    continuousOn := hh.continuousOn.mono hsub
    strictMonoOn := hh.strictMonoOn.mono hsub
    slope_lt := fun a ha b hb => hh.slope_lt a (hsub ha) b (hsub hb) }

theorem IsConvexFun.subset_source (hh : κ.IsConvexFun lo hi h) : Ioo lo hi ⊆ κ.source :=
  Ioo_subset_Ioo hh.lo_le hh.le_hi

theorem IsConvexFun.subset_target (hh : κ.IsConvexFun lo hi h) :
    κ.toFun '' Ioo lo hi ⊆ κ.target := image_mono hh.subset_source

theorem IsConvexFun.ordConnected (hh : κ.IsConvexFun lo hi h) :
    (κ.toFun '' Ioo lo hi).OrdConnected := κ.ordConnected_image hh.lo_le hh.le_hi

theorem IsConvexFun.eventually_slope_le (hh : κ.IsConvexFun lo hi h) {a b : V}
    (ha : a ∈ κ.toFun '' Ioo lo hi) (hb : b ∈ κ.toFun '' Ioo lo hi) (hab : a ≤ b) :
    ∀ᶠ y in 𝓝[>] (0 : V), slope h a y ≤ slope h b y := by
  obtain rfl | hab := hab.eq_or_lt
  · exact .of_forall fun y => le_rfl
  · exact (hh.slope_lt a ha b hb hab).mono fun y hy => hy.le

/-! ### Definability -/

section Definability

variable [DenselyOrdered M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]
  [IsOrderedAddMonoid V]

variable (κ) in
omit [TopologicalSpace V] in
/-- The slopes of a definable function form a definable family. -/
theorem definableOver_slope (hh : letI := κ.plotSpace; L.DefinableOver (univ : Set M) h) {X : Type*}
    [PlotSpace L M X] {f : X → V} (hf : letI := κ.plotSpace; L.DefinableOver (univ : Set M) f) :
    letI := κ.plotSpace
    L.DefinableOver (univ : Set M) fun p : X × V => slope h (f p.1) p.2 := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  exact (hh.comp ((hf.comp .fst).add_ordered .snd)).sub_ordered (hh.comp (hf.comp .fst))

/-- The differences of slopes form a definable family. -/
theorem IsConvexFun.definableOver_slopeSub (hh : κ.IsConvexFun lo hi h) {X : Type*}
    [PlotSpace L M X] {f g : X → V}
    (hf : letI := κ.plotSpace; L.DefinableOver (univ : Set M) f)
    (hg : letI := κ.plotSpace; L.DefinableOver (univ : Set M) g) :
    letI := κ.plotSpace
    L.DefinableOver (univ : Set M) fun p : X × V => slopeSub h (f p.1) (g p.1) p.2 := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  exact (κ.definableOver_slope hh.definable hg).sub_ordered (κ.definableOver_slope hh.definable hf)

/-- The difference of the slopes at two fixed points is definable. -/
theorem IsConvexFun.definableOver_slopeSub' (hh : κ.IsConvexFun lo hi h) (c d : M) :
    letI := κ.plotSpace
    L.DefinableOver (univ : Set M) (slopeSub h (κ.toFun c) (κ.toFun d)) := by
  let := κ.plotSpace
  exact (hh.definableOver_slopeSub (X := M × M) (κ.definableOver_toFun.comp .fst)
    (κ.definableOver_toFun.comp .snd)).comp (g := fun y : V => ((c, d), y))
      (((DefinableOver.const_sort c).prodMk (.const_sort d)).prodMk .id)

/-- It is a definable condition that a function in a definable family is smaller near `0` than all
differences of slopes of `h`. -/
theorem IsConvexFun.definableOver_forall_lt_slopeSub [OrderTopology V] (hh : κ.IsConvexFun lo hi h)
    {X : Type*} [PlotSpace L M X] {φ : X → V → V}
    (hφ : letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun p : X × V => φ p.1 p.2) :
    L.DefinableOver (univ : Set M) fun x => ∀ c ∈ κ.toFun '' Ioo lo hi, ∀ d ∈ κ.toFun '' Ioo lo hi,
      c < d → ∀ᶠ y in 𝓝[>] (0 : V), φ x y < slopeSub h c d y := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hκ := κ.definableOver_toFun
  have hIoo : L.DefinableOver (univ : Set M) fun m : M => m ∈ Ioo lo hi :=
    isDefinableSetOver_Ioo lo hi
  simp only [forall_mem_image]
  exact .forall_elem (P := fun x c => c ∈ Ioo lo hi → ∀ d, d ∈ Ioo lo hi → κ.toFun c < κ.toFun d →
      ∀ᶠ y in 𝓝[>] (0 : V), φ x y < slopeSub h (κ.toFun c) (κ.toFun d) y) (.imp (hIoo.comp .snd)
    (.forall_elem (P := fun (z : X × M) d => d ∈ Ioo lo hi → κ.toFun z.2 < κ.toFun d →
      ∀ᶠ y in 𝓝[>] (0 : V), φ z.1 y < slopeSub h (κ.toFun z.2) (κ.toFun d) y)
      (.imp (hIoo.comp .snd) (.imp ((hκ.comp (.comp .snd .fst)).lt_ordered (hκ.comp .snd))
        (κ.definableOver_eventually_nhdsGT ((hφ.comp ((DefinableOver.fst.comp
          (.comp .fst .fst)).prodMk .snd)).lt_ordered (hh.definableOver_slopeSub
            (hκ.comp (.comp .snd .fst)) (hκ.comp .snd))))))))

/-- It is a definable condition that a function in a definable family is small. -/
theorem IsConvexFun.definableOver_isSmall [OrderTopology V] (hh : κ.IsConvexFun lo hi h)
    {X : Type*} [PlotSpace L M X] {φ : X → V → V}
    (hφ : letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun p : X × V => φ p.1 p.2) :
    L.DefinableOver (univ : Set M) fun x => IsSmall h (κ.toFun '' Ioo lo hi) (φ x) := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  refine ((hh.definableOver_forall_lt_slopeSub hφ).and (hh.definableOver_forall_lt_slopeSub
    (φ := fun x y => -φ x y) hφ.neg_ordered)).congr' fun x => propext ?_
  simp only [IsSmall, abs_eq_max_neg, max_lt_iff, eventually_and, forall_and]

/-- The inverse function of `h` is definable. -/
theorem IsConvexFun.definableOver_invOn (hh : κ.IsConvexFun lo hi h) :
    letI := κ.plotSpace
    L.DefinableOver (univ : Set M) (invOn h (κ.toFun '' Ioo lo hi)) := by
  classical
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have : Nonempty M := ⟨lo⟩
  have hP : L.DefinableOver (univ : Set M) fun x : V × M =>
      x.2 ∈ Ioo lo hi ∧ h (κ.toFun x.2) = x.1 :=
    .and (definableOver_mem_Ioo .snd lo hi)
      ((hh.definable.comp (κ.definableOver_toFun.comp .snd)).eq_ordered .fst)
  obtain ⟨g, hg, hgu⟩ := exists_definableOver_of_unique
    (P := fun w m => m ∈ Ioo lo hi ∧ h (κ.toFun m) = w) hP
  refine (κ.definableOver_ite (.exists_elem (P := fun w m => m ∈ Ioo lo hi ∧ h (κ.toFun m) = w) hP)
    (κ.definableOver_toFun.comp hg) (κ.definableOver_const κ.zero_mem_target)).congr' fun w => ?_
  split_ifs with hw
  · obtain ⟨m, hm, rfl⟩ := hw
    rw [hgu _ m ⟨hm, rfl⟩ fun m' hm' => κ.strictMonoOn.injOn (hh.subset_source hm'.1)
      (hh.subset_source hm) (hh.strictMonoOn.injOn ⟨m', hm'.1, rfl⟩ ⟨m, hm, rfl⟩ hm'.2)]
    exact (invOn_apply hh.strictMonoOn.injOn ⟨m, hm, rfl⟩).symm
  · rw [invOn, dite_eq_right]
    rintro ⟨-, ⟨m, hm, rfl⟩, hm'⟩
    exact hw ⟨m, hm, hm'⟩

end Definability

/-! ### Convexity -/

variable [DenselyOrdered M]

/-- The restriction to an interval that is contained in the interval of `h`. -/
theorem IsConvexFun.exists_restrict (hh : κ.IsConvexFun lo hi h) {P : Set M} (hP : IsInterval P)
    (hPJ : P ⊆ Ioo lo hi) : ∃ p q, P = Ioo p q ∧ κ.IsConvexFun p q h := by
  obtain ⟨p, q, hpq, rfl⟩ := hP
  obtain ⟨h₁, h₂⟩ := (Ioo_subset_Ioo_iff hpq).1 hPJ
  exact ⟨p, q, rfl, hh.mono h₁ hpq h₂⟩

variable [OrderTopology V]

theorem IsConvexFun.isOpen (hh : κ.IsConvexFun lo hi h) : IsOpen (κ.toFun '' Ioo lo hi) :=
  κ.isOpen_image hh.lo_le hh.le_hi

variable [IsOrderedAddMonoid V]

/-- The points of the interval stay in it if they are moved a little. -/
theorem IsConvexFun.eventually_add_mem (hh : κ.IsConvexFun lo hi h) {p : V}
    (hp : p ∈ κ.toFun '' Ioo lo hi) : ∀ᶠ y in 𝓝 (0 : V), p + y ∈ κ.toFun '' Ioo lo hi := by
  have h₁ : Tendsto (fun y : V => p + y) (𝓝 0) (𝓝 (p + 0)) :=
    (continuous_const.add continuous_id).tendsto 0
  rw [add_zero] at h₁
  exact h₁.eventually (hh.isOpen.mem_nhds hp)

/-- The condition on the points `b > a` that are close to `a`. -/
theorem IsConvexFun.eventually_nhdsGT_mem (hh : κ.IsConvexFun lo hi h) {a x₀ : V}
    (ha : a ∈ κ.toFun '' Ioo lo hi) (hax : a + x₀ ∈ κ.toFun '' Ioo lo hi) :
    ∀ᶠ b in 𝓝[>] a, a < b ∧ b ∈ κ.toFun '' Ioo lo hi ∧ b + x₀ ∈ κ.toFun '' Ioo lo hi := by
  have h₁ : ContinuousAt (fun b => b + x₀) a := (continuous_id.add continuous_const).continuousAt
  exact (eventually_mem_nhdsWithin.mono fun b hb => hb).and
    (((hh.isOpen.eventually_mem ha).and (h₁.eventually (hh.isOpen.mem_nhds hax))).filter_mono
      nhdsWithin_le_nhds)

variable [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]

/-- The function `h` is strictly convex: its increments on intervals of equal length increase. -/
theorem IsConvexFun.sub_lt_sub (hh : κ.IsConvexFun lo hi h) {c d s : V}
    (hc : c ∈ κ.toFun '' Ioo lo hi) (hds : d + s ∈ κ.toFun '' Ioo lo hi) (hcd : c < d)
    (hs : 0 < s) : h d - h c < h (d + s) - h (c + s) := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hd : d ∈ κ.toFun '' Ioo lo hi :=
    hh.ordConnected.out hc hds ⟨hcd.le, le_add_of_nonneg_right hs.le⟩
  have hcs : c + s ∈ κ.toFun '' Ioo lo hi :=
    hh.ordConnected.out hc hds ⟨le_add_of_nonneg_right hs.le, add_le_add_left hcd.le s⟩
  have hmem : ∀ v ∈ Icc c (c + s), v ∈ κ.toFun '' Ioo lo hi := fun v hv =>
    hh.ordConnected.out hc hcs hv
  have hmem' : ∀ v ∈ Icc c (c + s), v + (d - c) ∈ κ.toFun '' Ioo lo hi := fun v hv =>
    hh.ordConnected.out hd hds ⟨by simpa using add_le_add_left hv.1 (d - c), by
      have h₁ := add_le_add_left hv.2 (d - c)
      rwa [show c + s + (d - c) = d + s by abel] at h₁⟩
  have hdc : L.DefinableOver (univ : Set M) fun _ : V => d - c :=
    (κ.definableOver_const (hh.subset_target hd)).sub_ordered
      (κ.definableOver_const (hh.subset_target hc))
  have hmono := κ.strictMonoOn_of_eventually_lt (g := fun v => h (v + (d - c)) - h v)
    ((hh.definable.comp (DefinableOver.id.add_ordered hdc)).sub_ordered hh.definable)
    (hh.subset_target hc) (hh.subset_target hcs)
    ((hh.continuousOn.comp (continuous_id.add continuous_const).continuousOn hmem').sub
      (hh.continuousOn.mono hmem)) fun v hv => ?_
  · have h₁ := hmono ⟨le_rfl, le_add_of_nonneg_right hs.le⟩ ⟨le_add_of_nonneg_right hs.le, le_rfl⟩
      (lt_add_of_pos_right c hs)
    simp only [add_sub_cancel] at h₁
    rwa [show c + s + (d - c) = d + s by abel] at h₁
  · have hv' : v ∈ Icc c (c + s) := ⟨hv.1, hv.2.le⟩
    filter_upwards [hh.slope_lt v (hmem v hv') _ (hmem' v hv')
      (lt_add_of_pos_right v (sub_pos.2 hcd))] with y hy
    rw [slope, slope] at hy
    rw [show v + y + (d - c) = v + (d - c) + y by abel, sub_lt_sub_iff]
    rw [sub_lt_sub_iff] at hy
    rw [add_comm (h (v + (d - c)))]
    exact hy

/-- The difference `h (d + s) - h (c + s)` is a strictly increasing function of `s`. -/
theorem IsConvexFun.sub_lt_sub_of_lt (hh : κ.IsConvexFun lo hi h) {c d s s' : V}
    (hc : c + s ∈ κ.toFun '' Ioo lo hi) (hd : d + s' ∈ κ.toFun '' Ioo lo hi) (hcd : c < d)
    (hs : s < s') : h (d + s) - h (c + s) < h (d + s') - h (c + s') := by
  have h₁ := hh.sub_lt_sub (c := c + s) (d := d + s) (s := s' - s) hc
    (by rwa [add_assoc, add_sub_cancel]) (add_lt_add_left hcd s) (sub_pos.2 hs)
  rwa [add_assoc, add_sub_cancel, add_assoc, add_sub_cancel] at h₁

/-- Let the increments of `h` on the intervals `[v, u]` and `[v', u']` be equal, and `v < v'`. Then
`u < u'`, and the second interval is shorter. -/
theorem IsConvexFun.lt_and_sub_lt_sub (hh : κ.IsConvexFun lo hi h) {u v u' v' : V}
    (hv : v ∈ κ.toFun '' Ioo lo hi) (hv' : v' ∈ κ.toFun '' Ioo lo hi)
    (hu : u ∈ κ.toFun '' Ioo lo hi) (hu' : u' ∈ κ.toFun '' Ioo lo hi) (hvu : v < u) (hlt : v < v')
    (heq : h u' - h v' = h u - h v) : u < u' ∧ u' - v' < u - v := by
  have h₁ : u < u' := by
    rw [← hh.strictMonoOn.lt_iff_lt hu hu', ← sub_pos, sub_eq_sub_iff_sub_eq_sub.2 heq]
    exact sub_pos.2 (hh.strictMonoOn hv hv' hlt)
  refine ⟨h₁, not_le.1 fun h₂ => ?_⟩
  have h₃ : u + (v' - v) ≤ u' := by
    rw [sub_le_sub_iff] at h₂
    rw [← add_sub_assoc, sub_le_iff_le_add]
    exact h₂
  have hmem : u + (v' - v) ∈ κ.toFun '' Ioo lo hi :=
    hh.ordConnected.out hu hu' ⟨le_add_of_nonneg_right (sub_pos.2 hlt).le, h₃⟩
  have h₄ := hh.sub_lt_sub hv hmem hvu (sub_pos.2 hlt)
  rw [add_sub_cancel] at h₄
  exact (h₄.trans_le (sub_le_sub_right ((hh.strictMonoOn.le_iff_le hmem hu').2 h₃) _)).ne heq.symm

/-- **Mean value inequality.** Let `k` be a definable continuous function on `[0, x₀]`. If its
increments to the right of every point are smaller than those of the function
`x ↦ h (b + x) - h (a + x)`, for all `b > a` that are close to `a`, then `k x₀ ≤ k 0`. -/
theorem IsConvexFun.le_of_increments_lt (hh : κ.IsConvexFun lo hi h) {k : V → V}
    (hk : letI := κ.plotSpace; L.DefinableOver (univ : Set M) k) {x₀ a : V} (hx₀ : 0 < x₀)
    (ha : a ∈ κ.toFun '' Ioo lo hi) (hax : a + x₀ ∈ κ.toFun '' Ioo lo hi)
    (hcont : ContinuousOn k (Icc 0 x₀))
    (hinc : ∀ᶠ b in 𝓝[>] a, ∀ x ∈ Ico 0 x₀, ∀ᶠ y in 𝓝[>] (0 : V),
      k (x + y) - k x < slopeSub h (a + x) (b + x) y) : k x₀ ≤ k 0 := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have := κ.densely
  have := κ.nontrivial
  have key : ∀ᶠ b in 𝓝[>] a, k x₀ - k 0 ≤ h (b + x₀) - h (a + x₀) - (h b - h a) := by
    filter_upwards [hinc, hh.eventually_nhdsGT_mem ha hax] with b h₁ h₂
    obtain ⟨hab, hb, hbx⟩ := h₂
    have hconst : ∀ {v}, v ∈ κ.toFun '' Ioo lo hi → L.DefinableOver (univ : Set M) fun _ : V => v :=
      fun hv => κ.definableOver_const (hh.subset_target hv)
    have hmem : ∀ v ∈ Icc a (a + x₀), v ∈ κ.toFun '' Ioo lo hi := fun v hv =>
      hh.ordConnected.out ha hax hv
    have hmem' : ∀ v ∈ Icc a (a + x₀), v + (b - a) ∈ κ.toFun '' Ioo lo hi := fun v hv =>
      hh.ordConnected.out hb hbx ⟨by simpa using add_le_add_left hv.1 (b - a), by
        have h₁ := add_le_add_left hv.2 (b - a)
        rwa [show a + x₀ + (b - a) = b + x₀ by abel] at h₁⟩
    have hmono := κ.strictMonoOn_of_eventually_lt (g := fun v => h (v + (b - a)) - h v - k (v - a))
      (((hh.definable.comp (DefinableOver.id.add_ordered ((hconst hb).sub_ordered
        (hconst ha)))).sub_ordered hh.definable).sub_ordered (hk.comp
          (DefinableOver.id.sub_ordered (hconst ha))))
      (hh.subset_target ha) (hh.subset_target hax)
      (((hh.continuousOn.comp (continuous_id.add continuous_const).continuousOn hmem').sub
        (hh.continuousOn.mono hmem)).sub (hcont.comp (continuous_id.sub
          continuous_const).continuousOn fun v hv =>
            ⟨sub_nonneg.2 hv.1, sub_le_iff_le_add'.2 hv.2⟩)) fun v hv => ?_
    · have h₃ := hmono ⟨le_rfl, le_add_of_nonneg_right hx₀.le⟩
        ⟨le_add_of_nonneg_right hx₀.le, le_rfl⟩ (lt_add_of_pos_right a hx₀)
      simp only [add_sub_cancel, sub_self, add_sub_cancel_left] at h₃
      rw [show a + x₀ + (b - a) = b + x₀ by abel] at h₃
      rw [← sub_nonneg]
      refine (sub_pos.2 h₃).le.trans_eq ?_
      abel
    · filter_upwards [h₁ (v - a) ⟨sub_nonneg.2 hv.1, sub_lt_iff_lt_add'.2 hv.2⟩] with y hy
      rw [slopeSub, slope, slope, add_sub_cancel, show b + (v - a) = v + (b - a) by abel] at hy
      rw [← sub_pos] at hy ⊢
      refine hy.trans_eq ?_
      rw [show v + y + (b - a) = v + (b - a) + y by abel, show v + y - a = v - a + y by abel]
      abel
  have hlim : Tendsto (fun b => h (b + x₀) - h (a + x₀) - (h b - h a)) (𝓝[>] a) (𝓝 0) := by
    have h₁ : ContinuousAt (fun b => h (b + x₀) - h (a + x₀) - (h b - h a)) a :=
      ((ContinuousAt.comp (f := fun b => b + x₀) (hh.continuousOn.continuousAt
        (hh.isOpen.mem_nhds hax)) (continuous_id.add continuous_const).continuousAt).sub
          continuousAt_const).sub ((hh.continuousOn.continuousAt (hh.isOpen.mem_nhds ha)).sub
            continuousAt_const)
    have h₂ := h₁.tendsto
    simp only [sub_self] at h₂
    exact h₂.mono_left nhdsWithin_le_nhds
  exact sub_nonpos.1 (ge_of_tendsto hlim key)

/-! ### The inverse function -/

/-- The function `v ↦ invOn h J (h v + (h q - h p))` maps `p` to `q`. It is continuous at `p`, and
the difference of the values of `h` at the image of `v` and at `v` is constant. -/
theorem IsConvexFun.eventually_invOn (hh : κ.IsConvexFun lo hi h) {p q : V}
    (hp : p ∈ κ.toFun '' Ioo lo hi) (hq : q ∈ κ.toFun '' Ioo lo hi) {U : Set V} (hU : U ∈ 𝓝 q) :
    ∀ᶠ v in 𝓝 p, invOn h (κ.toFun '' Ioo lo hi) (h v + (h q - h p)) ∈ U ∩ κ.toFun '' Ioo lo hi ∧
      h (invOn h (κ.toFun '' Ioo lo hi) (h v + (h q - h p))) = h v + (h q - h p) := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have := κ.densely
  have := κ.nontrivial
  obtain ⟨a, b, -, hab, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (inter_mem hU (hh.isOpen.mem_nhds hq))
  obtain ⟨haq, hqb⟩ := Icc_mem_nhds_iff.1 hab
  have ha := (hsub ⟨le_rfl, (haq.trans hqb).le⟩).2
  have hb := (hsub ⟨(haq.trans hqb).le, le_rfl⟩).2
  have hcont : ContinuousAt (fun v => h v + (h q - h p)) p :=
    (hh.continuousOn.continuousAt (hh.isOpen.mem_nhds hp)).add continuousAt_const
  have h₁ : h a < h p + (h q - h p) := by
    rw [add_sub_cancel]
    exact hh.strictMonoOn ha hq haq
  have h₂ : h p + (h q - h p) < h b := by
    rw [add_sub_cancel]
    exact hh.strictMonoOn hq hb hqb
  have hdef : ∀ {u}, u ∈ κ.toFun '' Ioo lo hi → L.DefinableOver (univ : Set M) fun _ : V => h u :=
    fun hu => hh.definable.comp (κ.definableOver_const (hh.subset_target hu))
  filter_upwards [hh.isOpen.mem_nhds hp, hcont.eventually (lt_mem_nhds h₁),
    hcont.eventually (gt_mem_nhds h₂)] with v hv hv₁ hv₂
  obtain ⟨u, hu, hu'⟩ := κ.exists_apply_eq_zero (g := fun u => h u - (h v + (h q - h p)))
    (hh.definable.sub_ordered ((hdef hv).add_ordered ((hdef hq).sub_ordered (hdef hp))))
    (hh.subset_target ha) (hh.subset_target hb) (haq.trans hqb).le
    ((hh.continuousOn.mono fun u hu => (hsub hu).2).sub continuousOn_const)
    (sub_nonpos.2 hv₁.le) (sub_nonneg.2 hv₂.le)
  rw [← sub_eq_zero.1 hu', invOn_apply hh.strictMonoOn.injOn (hsub hu).2]
  exact ⟨hsub hu, rfl⟩

/-- For `p` and `q` in the interval there is a definable function `T` with `T p = q` near `p` such
that `h (T v) - h v` is constant. It is continuous, and its increments are the substitutions. -/
theorem IsConvexFun.exists_translate (hh : κ.IsConvexFun lo hi h) {p q : V}
    (hp : p ∈ κ.toFun '' Ioo lo hi) (hq : q ∈ κ.toFun '' Ioo lo hi) {U W : Set V} (hU : U ∈ 𝓝 p)
    (hW : W ∈ 𝓝 q) :
    letI := κ.plotSpace
    ∃ (T : V → V) (ε : V), 0 < ε ∧ L.DefinableOver (univ : Set M) T ∧ T p = q ∧
      ∀ v ∈ Icc (p - ε) (p + ε), (v ∈ U ∧ v ∈ κ.toFun '' Ioo lo hi) ∧
        (T v ∈ W ∧ T v ∈ κ.toFun '' Ioo lo hi) ∧ h (T v) - h v = h q - h p ∧ ContinuousAt T v ∧
          ∀ y, shift h (κ.toFun '' Ioo lo hi) v (T v) y = T (v + y) - T v := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have := κ.densely
  have := κ.nontrivial
  have hdef : ∀ {u}, u ∈ κ.toFun '' Ioo lo hi → L.DefinableOver (univ : Set M) fun _ : V => h u :=
    fun hu => hh.definable.comp (κ.definableOver_const (hh.subset_target hu))
  obtain ⟨a, b, -, hab, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem (inter_mem hU (hh.isOpen.mem_nhds hp)) (hh.eventually_invOn hp hq hW))
  obtain ⟨hap, hpb⟩ := Icc_mem_nhds_iff.1 hab
  refine ⟨fun v => invOn h (κ.toFun '' Ioo lo hi) (h v + (h q - h p)), min (p - a) (b - p),
    lt_min (sub_pos.2 hap) (sub_pos.2 hpb), hh.definableOver_invOn.comp
      (hh.definable.add_ordered ((hdef hq).sub_ordered (hdef hp))), ?_, fun v hv => ?_⟩
  · beta_reduce
    rw [add_sub_cancel, invOn_apply hh.strictMonoOn.injOn hq]
  have hv' : v ∈ Icc a b := ⟨(le_sub_comm.1 (min_le_left (p - a) (b - p))).trans hv.1,
    hv.2.trans (le_sub_iff_add_le'.1 (min_le_right (p - a) (b - p)))⟩
  obtain ⟨⟨hvU, hvJ⟩, ⟨hW', hJ'⟩, heq⟩ := hsub hv'
  have heq' : h (invOn h (κ.toFun '' Ioo lo hi) (h v + (h q - h p))) - h v = h q - h p := by
    rw [heq, add_sub_cancel_left]
  refine ⟨⟨hvU, hvJ⟩, ⟨hW', hJ'⟩, heq', fun S hS => ?_, shift_invOn heq⟩
  have h₁ := hh.eventually_invOn hvJ hJ' hS
  rw [heq'] at h₁
  exact h₁.mono fun u hu => hu.1.1

end IntervalChart

end P0109.General
