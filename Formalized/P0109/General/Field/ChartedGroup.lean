module

public import Formalized.P0109.General.Field.IntervalChart
import Mathlib.Order.Filter.Germ.OrderedMonoid

/-!
# Ordered groups with a chart

Let `M` be an o-minimal structure and `V` an ordered abelian group with a chart from an interval of
`M` (`IntervalChart`, see the file `IntervalChart`). The group `V` is in general neither complete
nor archimedean, and it is not definable. This file shows that definable functions of one variable
in `V` behave nevertheless as in an o-minimal structure.

* `IntervalChart.eventually_nhdsGT_or`: close to `0` on the right, a definable property is always
  true or always false.
* `IntervalChart.exists_isLUB`: a nonempty definable set between two elements of the image of the
  chart has a supremum.
* `IntervalChart.forall_Ioo_of_eventually`: a definable property that holds for all small positive
  elements, and for `y + y` if it holds for `y`, holds for all positive elements of the image of the
  chart. This replaces the axiom of Archimedes.
* `IntervalChart.strictMonoOn_of_eventually_lt`: a definable continuous function that is increasing
  to the right of every point is strictly increasing.
* `IntervalChart.exists_germs`: the ordered group of the germs of definable functions.
* `IntervalChart.eq_zero_or_strictMonoOn`, `IntervalChart.tendsto_zero_of_add`: a definable additive
  function on `[0, δ)` vanishes, or it is strictly monotone; and it has the limit `0` at `0`.
* `IntervalChart.apply_eq_zero_of_apply_eq_zero`: a definable endomorphism of `V` that vanishes at a
  positive point of the chart vanishes on the whole chart.

There are two groups of this kind in the proof: the slopes of the lines of a nice family (file
`OfNiceFamily`), and the slopes of a function that is not additive (file `SlopeGroup`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

/-- The function `l` is additive on the interval `[0, δ)`. -/
def IsAddUpTo {V : Type*} [AddCommGroup V] [LinearOrder V] (δ : V) (l : V → V) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → x + y < δ → l (x + y) = l x + l y

/-- The function `l` is additive on some interval `[0, δ)`. -/
def IsAddNearZero {V : Type*} [AddCommGroup V] [LinearOrder V] (l : V → V) : Prop :=
  ∃ δ > 0, IsAddUpTo δ l

namespace IsAddUpTo

variable {V : Type*} [AddCommGroup V] [LinearOrder V] {δ δ' : V} {l l' : V → V}

theorem apply_zero (h : IsAddUpTo δ l) (hδ : 0 < δ) : l 0 = 0 := by
  simpa using h 0 0 le_rfl le_rfl (by simpa using hδ)

theorem mono (h : IsAddUpTo δ l) (hδ : δ' ≤ δ) : IsAddUpTo δ' l :=
  fun x y hx hy hxy => h x y hx hy (hxy.trans_le hδ)

theorem add (h : IsAddUpTo δ l) (h' : IsAddUpTo δ l') : IsAddUpTo δ fun x => l x + l' x :=
  fun x y hx hy hxy => by
    simp only [h x y hx hy hxy, h' x y hx hy hxy]
    abel

theorem neg (h : IsAddUpTo δ l) : IsAddUpTo δ fun x => -l x := fun x y hx hy hxy => by
  simp only [h x y hx hy hxy, neg_add]

theorem sub (h : IsAddUpTo δ l) (h' : IsAddUpTo δ l') : IsAddUpTo δ fun x => l x - l' x := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- A function that is additive on `(-δ, δ)` is additive on `[0, δ)`. -/
theorem of_abs [IsOrderedAddMonoid V] (h : ∀ x y, |x| < δ → |y| < δ → l (x + y) = l x + l y) :
    IsAddUpTo δ l := fun x y hx hy hxy => h x y
  (by rw [abs_of_nonneg hx]; exact (le_add_of_nonneg_right hy).trans_lt hxy)
  (by rw [abs_of_nonneg hy]; exact (le_add_of_nonneg_left hx).trans_lt hxy)

end IsAddUpTo

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [L.Structure M] {V : Type w}
  [AddCommGroup V] [LinearOrder V]

namespace IntervalChart

variable (κ : IntervalChart L M V) [DenselyOrdered M]

section Topology

variable [TopologicalSpace V] [OrderTopology V]

include κ in
/-- There are arbitrarily small positive elements in `V`. -/
theorem neBot_nhdsGT_zero [IsOrderedAddMonoid V] : (𝓝[>] (0 : V)).NeBot := by
  have := κ.densely
  obtain ⟨m, hm₁, hm₂⟩ := exists_between κ.zero_lt_hi
  exact nhdsGT_neBot_of_exists_gt
    ⟨_, (κ.apply_pos_iff ⟨κ.lo_lt_zero.trans hm₁, hm₂⟩).2 hm₁⟩

/-- A property holds for all small positive elements of `V` if and only if it holds for the images
of the points to the right of `κ.zero`. -/
theorem eventually_nhdsGT_iff {P : V → Prop} : (∀ᶠ y in 𝓝[>] (0 : V), P y) ↔
    ∃ a ∈ κ.source, κ.zero < a ∧ ∀ b, κ.zero < b → b < a → P (κ.toFun b) := by
  constructor
  · intro h
    obtain ⟨m, hm₁, hm₂⟩ := exists_between κ.zero_lt_hi
    have hm : m ∈ κ.source := ⟨κ.lo_lt_zero.trans hm₁, hm₂⟩
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ((κ.apply_pos_iff hm).2 hm₁)).1 h
    obtain ⟨a, ha, ha₀, -, hau⟩ := κ.exists_apply_lt hu
    refine ⟨a, ha, ha₀, fun b hb₀ hb => hsub ?_⟩
    have hb' : b ∈ κ.source := ⟨κ.lo_lt_zero.trans hb₀, hb.trans ha.2⟩
    exact ⟨(κ.apply_pos_iff hb').2 hb₀, (κ.strictMonoOn hb' ha hb).trans hau⟩
  · rintro ⟨a, ha, ha₀, h⟩
    filter_upwards [Ioo_mem_nhdsGT ((κ.apply_pos_iff ha).2 ha₀)] with y hy
    obtain ⟨m, -, hm₀, hma, rfl⟩ := κ.exists_apply_eq ha hy.1 hy.2
    exact h m hm₀ hma

end Topology

variable [L.IsOrdered] [L.OrderedStructure M]

/-- It is a definable condition that a property holds for all small positive elements of `V`. -/
theorem definableOver_eventually_nhdsGT [TopologicalSpace V] [OrderTopology V] {X : Type*}
    [PlotSpace L M X] {P : X → V → Prop}
    (hP : letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun p : X × V => P p.1 p.2) :
    L.DefinableOver (univ : Set M) fun x => ∀ᶠ y in 𝓝[>] (0 : V), P x y := by
  let := κ.plotSpace
  simp only [κ.eventually_nhdsGT_iff]
  exact .exists_elem (P := fun x a => a ∈ κ.source ∧ κ.zero < a ∧ ∀ b, κ.zero < b → b < a →
      P x (κ.toFun b))
    (.and (κ.definableOver_mem_source.comp .snd) (.and (.lt (.const_sort _) .snd)
      (.forall_elem (P := fun (z : X × M) b => κ.zero < b → b < z.2 → P z.1 (κ.toFun b))
        (.imp (.lt (.const_sort _) .snd) (.imp (.lt .snd (.comp .snd .fst))
          (hP.comp ((DefinableOver.fst.comp .fst).prodMk (κ.definableOver_toFun.comp .snd))))))))

variable [L.IsOMinimal M]

/-- On the right of `0`, a definable property is eventually true or eventually false. -/
theorem eventually_nhdsGT_or [TopologicalSpace V] [OrderTopology V] {P : V → Prop}
    (hP : letI := κ.plotSpace; L.DefinableOver (univ : Set M) P) :
    (∀ᶠ y in 𝓝[>] (0 : V), P y) ∨ ∀ᶠ y in 𝓝[>] (0 : V), ¬ P y := by
  let := κ.plotSpace
  let : TopologicalSpace M := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  have key : ∀ {Q : V → Prop}, (∀ᶠ t in 𝓝[>] κ.zero, Q (κ.toFun t)) →
      ∀ᶠ y in 𝓝[>] (0 : V), Q y := by
    intro Q hQ
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' κ.zero_lt_hi).1 hQ
    obtain ⟨a, ha₀, ha⟩ := exists_between (lt_min κ.zero_lt_hi hu)
    exact κ.eventually_nhdsGT_iff.2 ⟨a,
      ⟨κ.lo_lt_zero.trans ha₀, ha.trans_le (min_le_left _ _)⟩, ha₀,
      fun b hb₀ hb => hsub ⟨hb₀, hb.trans (ha.trans_le (min_le_right _ _))⟩⟩
  exact (P0109.General.eventually_nhdsGT_or
    (DefinableOver.comp (f := P) hP κ.definableOver_toFun) κ.zero).imp key key

/-- **Suprema.** A nonempty definable set of elements of `V` between two elements `a` and `b` of the
image of the chart has a least upper bound, although `V` need not be complete. -/
theorem exists_isLUB {S : Set V}
    (hS : letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun v : V => v ∈ S)
    (hne : S.Nonempty) {a b : V} (ha : a ∈ κ.target) (hb : b ∈ κ.target) (hsub : S ⊆ Icc a b) :
    ∃ c ∈ Icc a b, IsLUB S c := by
  let := κ.plotSpace
  obtain ⟨m₁, hm₁, rfl⟩ := ha
  obtain ⟨m₂, hm₂, rfl⟩ := hb
  have hdef : L.IsDefinableSetOver (univ : Set M) {m | m ∈ κ.source ∧ κ.toFun m ∈ S} :=
    .and κ.definableOver_mem_source (hS.comp κ.definableOver_toFun)
  have hS' : ∀ v ∈ S, ∃ m ∈ κ.source, κ.toFun m = v := fun v hv =>
    κ.mem_target_of_mem_Icc (κ.apply_mem_target hm₁) (κ.apply_mem_target hm₂) (hsub hv)
  obtain ⟨v, hv⟩ := hne
  obtain ⟨m, hm, rfl⟩ := hS' v hv
  have h₁ : ∀ x ∈ κ.source, κ.toFun x ∈ S → m₁ ≤ x ∧ x ≤ m₂ := fun x hx hxS =>
    ⟨(κ.strictMonoOn.le_iff_le hm₁ hx).1 (hsub hxS).1,
      (κ.strictMonoOn.le_iff_le hx hm₂).1 (hsub hxS).2⟩
  obtain ⟨c, hc⟩ := exists_isLUB_of_definable₁ (isDefinableSetOver_iff_definable₁.1 hdef)
    ⟨m, hm, hv⟩ ⟨m₂, fun x hx => (h₁ x hx.1 hx.2).2⟩
  have hc₁ : m₁ ≤ c := (h₁ m hm hv).1.trans (hc.1 ⟨hm, hv⟩)
  have hc₂ : c ≤ m₂ := hc.2 fun x hx => (h₁ x hx.1 hx.2).2
  have hc' : c ∈ κ.source := ⟨hm₁.1.trans_le hc₁, hc₂.trans_lt hm₂.2⟩
  refine ⟨κ.toFun c, ⟨κ.strictMonoOn.monotoneOn hm₁ hc' hc₁,
    κ.strictMonoOn.monotoneOn hc' hm₂ hc₂⟩, fun v hv => ?_, fun u hu => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hS' v hv
    exact κ.strictMonoOn.monotoneOn hx hc' (hc.1 ⟨hx, hv⟩)
  · by_contra! hlt
    obtain ⟨x, hx, rfl⟩ := κ.mem_target_of_mem_Icc (κ.apply_mem_target hm) (κ.apply_mem_target hc')
      ⟨hu hv, hlt.le⟩
    refine ((κ.strictMonoOn.lt_iff_lt hx hc').1 hlt).not_ge (hc.2 fun y hy => ?_)
    exact (κ.strictMonoOn.le_iff_le hy.1 hx).1 (hu hy.2)

variable [IsOrderedAddMonoid V]

/-- It is a definable condition that a function in a definable family is additive up to a given
point of the chart. -/
theorem definableOver_isAddUpTo {X : Type*} [PlotSpace L M X] {l : X → V → V}
    (hl : letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun p : X × V => l p.1 p.2)
    {d : X → M} (hd : L.DefinableOver (univ : Set M) d) :
    L.DefinableOver (univ : Set M) fun x => d x ∈ κ.source ∧ IsAddUpTo (κ.toFun (d x)) (l x) := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hκ := κ.definableOver_toFun
  have hs := κ.definableOver_mem_source
  obtain ⟨F, hF, hF'⟩ : ∃ F : X × V → V, L.DefinableOver (univ : Set M) F ∧
      ∀ x v, l x v = F (x, v) := ⟨_, hl, fun _ _ => rfl⟩
  -- it suffices to consider elements of the image of the chart
  have key : ∀ x, (d x ∈ κ.source ∧ IsAddUpTo (κ.toFun (d x)) (l x)) ↔ d x ∈ κ.source ∧ ∀ a b,
      (a ∈ κ.source ∧ κ.zero ≤ a) → (b ∈ κ.source ∧ κ.zero ≤ b) →
        κ.toFun a + κ.toFun b < κ.toFun (d x) →
          F (x, κ.toFun a + κ.toFun b) = F (x, κ.toFun a) + F (x, κ.toFun b) := by
    have hle : ∀ {a}, a ∈ κ.source → (0 ≤ κ.toFun a ↔ κ.zero ≤ a) := fun ha => by
      rw [← κ.map_zero, κ.strictMonoOn.le_iff_le κ.zero_mem_source ha]
    refine fun x => and_congr_right fun hx => ?_
    simp only [IsAddUpTo, hF']
    refine ⟨fun h a b ha hb => h _ _ ((hle ha.1).2 ha.2) ((hle hb.1).2 hb.2),
      fun h y z hy hz hyz => ?_⟩
    obtain ⟨a, ha, rfl⟩ := κ.mem_target_of_mem_Icc κ.zero_mem_target (κ.apply_mem_target hx)
      ⟨hy, ((le_add_of_nonneg_right hz).trans_lt hyz).le⟩
    obtain ⟨b, hb, rfl⟩ := κ.mem_target_of_mem_Icc κ.zero_mem_target (κ.apply_mem_target hx)
      ⟨hz, ((le_add_of_nonneg_left hy).trans_lt hyz).le⟩
    exact h a b ⟨ha, (hle ha).1 hy⟩ ⟨hb, (hle hb).1 hz⟩ hyz
  simp only [key]
  fun_prop

omit [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] [IsOrderedAddMonoid V] in
/-- A function that is additive near `0` is additive up to all small positive points of the
chart. -/
theorem eventually_isAddUpTo [TopologicalSpace M] [OrderTopology M] {l : V → V}
    (h : IsAddNearZero l) : ∀ᶠ t in 𝓝[>] κ.zero, t ∈ κ.source ∧ IsAddUpTo (κ.toFun t) l := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨m, hm, hm₀, -, hmδ⟩ := κ.exists_apply_lt hδ
  filter_upwards [Ioo_mem_nhdsGT hm₀] with t ht
  have hts : t ∈ κ.source := ⟨κ.lo_lt_zero.trans ht.1, ht.2.trans hm.2⟩
  exact ⟨hts, fun x y hx hy hxy =>
    h x y hx hy (hxy.trans ((κ.strictMonoOn hts hm ht.2).trans hmδ))⟩

/-- It is a definable condition that a function in a definable family is additive near `0`. -/
theorem definableOver_isAddNearZero {X : Type*} [PlotSpace L M X] {l : X → V → V}
    (hl : letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun p : X × V => l p.1 p.2) :
    L.DefinableOver (univ : Set M) fun x => IsAddNearZero (l x) := by
  let := κ.plotSpace
  have key : ∀ x, IsAddNearZero (l x) ↔ ∃ t, κ.zero < t ∧ t ∈ κ.source ∧
      IsAddUpTo (κ.toFun t) (l x) := fun x => by
    let : TopologicalSpace M := Preorder.topology M
    have : OrderTopology M := ⟨rfl⟩
    refine ⟨fun h => ?_, fun ⟨t, ht₀, ht, h⟩ => ⟨_, (κ.apply_pos_iff ht).2 ht₀, h⟩⟩
    have : (𝓝[>] κ.zero).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, κ.zero_lt_hi⟩
    exact ((eventually_mem_nhdsWithin (s := Ioi κ.zero)).and (κ.eventually_isAddUpTo h)).exists
  simp only [key]
  exact .exists_elem (P := fun x t => κ.zero < t ∧ t ∈ κ.source ∧ IsAddUpTo (κ.toFun t) (l x))
    (.and (.lt (.const_sort _) .snd) (κ.definableOver_isAddUpTo (X := X × M) (l := fun p => l p.1)
      (hl.comp ((DefinableOver.fst.comp .fst).prodMk .snd)) .snd))

variable [TopologicalSpace V] [OrderTopology V]

/-- A definable continuous function on `[a, b]` that is increasing to the right of every point is
strictly increasing. -/
theorem strictMonoOn_of_eventually_lt {g : V → V}
    (hg : letI := κ.plotSpace; L.DefinableOver (univ : Set M) g) {a b : V}
    (ha : a ∈ κ.target) (hb : b ∈ κ.target) (hcont : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Ico a b, ∀ᶠ y in 𝓝[>] (0 : V), g x < g (x + y)) : StrictMonoOn g (Icc a b) := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have := κ.neBot_nhdsGT_zero
  have hmem : ∀ x ∈ Icc a b, x ∈ κ.target := fun x hx => κ.mem_target_of_mem_Icc ha hb hx
  have hconst : ∀ x ∈ Icc a b, L.DefinableOver (univ : Set M) fun _ : V => x := fun x hx => by
    obtain ⟨m, -, rfl⟩ := hmem x hx
    exact κ.definableOver_toFun.comp (.const_sort m)
  -- the function is weakly increasing
  have key : ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b, x ≤ x' → g x ≤ g x' := by
    intro x hx x' hx' hxx'
    let S : Set V := {t | (x ≤ t ∧ t ≤ x') ∧ g x ≤ g t}
    have hSdef : L.DefinableOver (univ : Set M) fun t : V => t ∈ S :=
      .and (.and (.le_ordered (hconst x hx) .id) (.le_ordered .id (hconst x' hx')))
        (.le_ordered (hg.comp (hconst x hx)) hg)
    have hxS : x ∈ S := ⟨⟨le_rfl, hxx'⟩, le_rfl⟩
    obtain ⟨c, hc, hlub⟩ := κ.exists_isLUB hSdef ⟨x, hxS⟩ (hmem x hx) (hmem x' hx')
      fun t ht => ht.1
    have hcab : c ∈ Icc a b := ⟨hx.1.trans hc.1, hc.2.trans hx'.2⟩
    have hgc : g x ≤ g c := by
      have : (𝓝[S] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hlub.mem_closure ⟨x, hxS⟩)
      have hsub : S ⊆ Icc a b := fun t ht => ⟨hx.1.trans ht.1.1, ht.1.2.trans hx'.2⟩
      exact ge_of_tendsto ((hcont c hcab).mono hsub)
        (eventually_mem_nhdsWithin.mono fun t (ht : t ∈ S) => ht.2)
    rcases hc.2.eq_or_lt with rfl | hlt
    · exact hgc
    · obtain ⟨y, hy, hy₀, hy₁⟩ := ((h c ⟨hcab.1, hlt.trans_le hx'.2⟩).and
        (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
      have hyS : c + y ∈ S := ⟨⟨hc.1.trans (le_add_of_nonneg_right hy₀.le),
        (lt_sub_iff_add_lt'.1 hy₁).le⟩, hgc.trans hy.le⟩
      exact absurd (hlub.1 hyS) (lt_add_of_pos_right c hy₀).not_ge
  intro x hx x' hx' hlt
  obtain ⟨y, hy, hy₀, hy₁⟩ := ((h x ⟨hx.1, hlt.trans_le hx'.2⟩).and
    (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
  have h₁ : x + y ≤ x' := (lt_sub_iff_add_lt'.1 hy₁).le
  exact hy.trans_le (key _ ⟨hx.1.trans (le_add_of_nonneg_right hy₀.le), h₁.trans hx'.2⟩ _ hx' h₁)

/-- Let `P` be a definable property that holds for all small positive elements of `V`, and let `δ`
belong to the image of the chart. If `P y` implies `P (y + y)` for `y + y < δ`, then `P` holds on
the interval `(0, δ)`. The group `V` need not be Archimedean, so this is not true without
definability. -/
theorem forall_Ioo_of_eventually {P : V → Prop}
    (hP : letI := κ.plotSpace; L.DefinableOver (univ : Set M) P) {δ : V} (hδ : δ ∈ κ.target)
    (h₀ : ∀ᶠ y in 𝓝[>] (0 : V), P y) (h₁ : ∀ y, 0 < y → y + y < δ → P y → P (y + y)) :
    ∀ y ∈ Ioo 0 δ, P y := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  intro y₀ hy₀
  have hδ₀ : 0 < δ := hy₀.1.trans hy₀.2
  obtain ⟨d, hd, rfl⟩ := hδ
  -- the supremum of all `s` such that `P` holds on the interval `(0, s)`
  let S : Set V := {s | (0 ≤ s ∧ s ≤ κ.toFun d) ∧
    ∀ m, 0 < κ.toFun m → κ.toFun m < s → P (κ.toFun m)}
  have hκ : L.DefinableOver (univ : Set M) fun p : V × M => κ.toFun p.2 :=
    κ.definableOver_toFun.comp .snd
  have hSdef : L.DefinableOver (univ : Set M) fun s : V => s ∈ S :=
    .and (.and (.le_ordered κ.definableOver_const_zero .id)
      (.le_ordered .id (κ.definableOver_toFun.comp (.const_sort d))))
      (.forall_elem (P := fun s m => 0 < κ.toFun m → κ.toFun m < s → P (κ.toFun m))
        (.imp (.lt_ordered κ.definableOver_const_zero hκ) (.imp (.lt_ordered hκ .fst)
          (hP.comp hκ))))
  obtain ⟨c, hc, hlub⟩ := κ.exists_isLUB hSdef
    ⟨0, ⟨le_rfl, hδ₀.le⟩, fun m h h' => absurd h h'.not_gt⟩ κ.zero_mem_target
    (κ.apply_mem_target hd) fun s hs => hs.1
  have hPc : ∀ y, 0 < y → y < c → P y := by
    intro y hy hyc
    obtain ⟨s, hs, hys, -⟩ := hlub.exists_between hyc
    obtain ⟨m, -, -, -, rfl⟩ := κ.exists_apply_eq hd hy (hys.trans_le hs.1.2)
    exact hs.2 m hy hys
  have hc₀ : 0 < c := by
    obtain ⟨a, ha, ha₀, h⟩ := κ.eventually_nhdsGT_iff.1 h₀
    have ha' := (κ.apply_pos_iff ha).2 ha₀
    refine (lt_min ha' hδ₀).trans_le (hlub.1 ⟨⟨(lt_min ha' hδ₀).le, min_le_right _ _⟩, ?_⟩)
    intro m hm₀ hm
    obtain ⟨b, -, hb₀, hb, hb'⟩ := κ.exists_apply_eq ha hm₀ (hm.trans_le (min_le_left _ _))
    exact hb' ▸ h b hb₀ hb
  rcases hc.2.eq_or_lt with rfl | hlt
  · exact hPc _ hy₀.1 hy₀.2
  -- otherwise the property also holds on the larger interval `(0, c + c)`
  have h₂ : min (c + c) (κ.toFun d) ≤ c := by
    refine hlub.1 ⟨⟨(lt_min (add_pos hc₀ hc₀) hδ₀).le, min_le_right _ _⟩, fun m hm₀ hm => ?_⟩
    have hm' := hm.trans_le (min_le_right _ _)
    obtain ⟨m₁, hm₁, -, -, h₃⟩ := κ.exists_apply_eq hd hm₀ hm'
    obtain ⟨m₂, hm₂, h₄⟩ := κ.exists_two_nsmul_eq hm₁
    rw [two_nsmul, h₃] at h₄
    rw [← h₄] at hm₀ hm' hm ⊢
    have h₅ : 0 < κ.toFun m₂ := by
      by_contra! h
      exact hm₀.not_ge (add_nonpos h h)
    refine h₁ _ h₅ hm' (hPc _ h₅ ?_)
    by_contra! h
    exact (hm.trans_le (min_le_left _ _)).not_ge (add_le_add h h)
  exact absurd h₂ (lt_min (lt_add_of_pos_left c hc₀) hlt).not_ge

/-- **Germs of definable functions.** The germs at the right of `0` of the definable functions from
`V` to `V` form an ordered abelian group `W`. Here `g φ` is the germ of `φ`. -/
theorem exists_germs :
    letI := κ.plotSpace
    ∃ (W : Type w) (_ : AddCommGroup W) (_ : LinearOrder W) (_ : IsOrderedAddMonoid W)
      (g : (V → V) → W), (∀ φ ψ, L.DefinableOver (univ : Set M) φ →
        L.DefinableOver (univ : Set M) ψ → g (fun y => φ y + ψ y) = g φ + g ψ ∧
          (g φ ≤ g ψ ↔ ∀ᶠ y in 𝓝[>] (0 : V), φ y ≤ ψ y)) ∧
        ∀ γ, ∃ φ, L.DefinableOver (univ : Set M) φ ∧ g φ = γ := by
  classical
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  -- the germs of definable functions are a subgroup of the group of all germs
  let W : AddSubgroup ((𝓝[>] (0 : V)).Germ V) :=
    { carrier := {γ | ∃ φ : V → V, L.DefinableOver (univ : Set M) φ ∧ φ = γ}
      add_mem' := by
        rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
        exact ⟨_, hφ.add_ordered hψ, rfl⟩
      zero_mem' := ⟨_, κ.definableOver_const_zero, rfl⟩
      neg_mem' := by
        rintro _ ⟨φ, hφ, rfl⟩
        exact ⟨_, hφ.neg_ordered, rfl⟩ }
  -- two germs of definable functions are comparable
  have htotal (γ γ' : W) : γ ≤ γ' ∨ γ' ≤ γ := by
    obtain ⟨_, φ, hφ, rfl⟩ := γ
    obtain ⟨_, ψ, hψ, rfl⟩ := γ'
    rcases κ.eventually_nhdsGT_or (hφ.le_ordered hψ) with h | h
    · exact .inl h
    · exact .inr (h.mono fun y hy => (not_le.1 hy).le)
  let _ : LinearOrder W :=
    { (inferInstance : PartialOrder W) with
      le_total := htotal
      toDecidableLE := Classical.decRel _ }
  let g (φ : V → V) : W :=
    if h : L.DefinableOver (univ : Set M) φ then ⟨(φ : (𝓝[>] (0 : V)).Germ V), φ, h, rfl⟩ else 0
  have hg {φ : V → V} (h : L.DefinableOver (univ : Set M) φ) :
      g φ = ⟨(φ : (𝓝[>] (0 : V)).Germ V), φ, h, rfl⟩ := dite_eq_left h
  refine ⟨W, inferInstance, inferInstance, ?_, g, fun φ ψ hφ hψ => ⟨?_, ?_⟩, ?_⟩
  · exact { add_le_add_left := fun a b hab c => add_le_add_left (Subtype.coe_le_coe.2 hab) c.1 }
  · rw [hg hφ, hg hψ, hg (hφ.add_ordered hψ)]
    rfl
  · rw [hg hφ, hg hψ]
    exact Iff.rfl
  · rintro ⟨_, φ, hφ, rfl⟩
    exact ⟨φ, hφ, hg hφ⟩

omit [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] [IsOrderedAddMonoid V]
  [TopologicalSpace V] [OrderTopology V] in
/-- The image of the chart has no greatest element. -/
theorem exists_mem_target_gt {s t : V} (hs : s ∈ κ.target) (ht : t ∈ κ.target) :
    ∃ δ ∈ κ.target, s < δ ∧ t < δ := by
  obtain ⟨a, ha, rfl⟩ := hs
  obtain ⟨b, hb, rfl⟩ := ht
  obtain ⟨c, hc, hc'⟩ := exists_between (max_lt ha.2 hb.2)
  have hc₁ : c ∈ κ.source := ⟨ha.1.trans ((le_max_left _ _).trans_lt hc), hc'⟩
  exact ⟨κ.toFun c, ⟨c, hc₁, rfl⟩, κ.strictMonoOn ha hc₁ ((le_max_left _ _).trans_lt hc),
    κ.strictMonoOn hb hc₁ ((le_max_right _ _).trans_lt hc)⟩

/-- A definable additive function `l` on `[0, δ)` vanishes, or it is strictly monotone. -/
theorem eq_zero_or_strictMonoOn {l : V → V}
    (hl : letI := κ.plotSpace; L.DefinableOver (univ : Set M) l) {δ : V} (hδ : 0 < δ)
    (hδκ : δ ∈ κ.target) (hadd : IsAddUpTo δ l) :
    (∀ x ∈ Ico 0 δ, l x = 0) ∨ StrictMonoOn l (Ico 0 δ) ∨ StrictAntiOn l (Ico 0 δ) := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hzero : L.DefinableOver (univ : Set M) fun _ : V => (0 : V) := κ.definableOver_const_zero
  have h₀ : l 0 = 0 := hadd.apply_zero hδ
  -- the increments of `l` are values of `l`
  have hinc : ∀ x ∈ Ico 0 δ, ∀ y ∈ Ico 0 δ, x < y →
      y - x ∈ Ioo 0 δ ∧ l y = l x + l (y - x) := by
    intro x hx y hy hxy
    refine ⟨⟨sub_pos.2 hxy, (sub_le_self y hx.1).trans_lt hy.2⟩, ?_⟩
    rw [← hadd x (y - x) hx.1 (sub_pos.2 hxy).le (by rw [add_sub_cancel]; exact hy.2),
      add_sub_cancel]
  rcases κ.eventually_nhdsGT_or (hzero.lt_ordered hl) with h | h
  · have h₁ := κ.forall_Ioo_of_eventually (hzero.lt_ordered hl) hδκ h fun y hy hyδ hly => by
      rw [hadd y y hy.le hy.le hyδ]
      exact add_pos hly hly
    refine .inr (.inl fun x hx y hy hxy => ?_)
    obtain ⟨h₂, h₃⟩ := hinc x hx y hy hxy
    rw [h₃]
    exact lt_add_of_pos_right _ (h₁ _ h₂)
  rcases κ.eventually_nhdsGT_or (hl.lt_ordered hzero) with h' | h'
  · have h₁ := κ.forall_Ioo_of_eventually (hl.lt_ordered hzero) hδκ h' fun y hy hyδ hly => by
      rw [hadd y y hy.le hy.le hyδ]
      exact add_neg hly hly
    refine .inr (.inr fun x hx y hy hxy => ?_)
    obtain ⟨h₂, h₃⟩ := hinc x hx y hy hxy
    rw [h₃]
    exact add_lt_of_neg_right _ (h₁ _ h₂)
  · have h₁ := κ.forall_Ioo_of_eventually (hl.eq_ordered hzero) hδκ
      ((h.and h').mono fun y hy => le_antisymm (not_lt.1 hy.1) (not_lt.1 hy.2))
      fun y hy hyδ hly => by rw [hadd y y hy.le hy.le hyδ, hly, add_zero]
    refine .inl fun x hx => ?_
    rcases hx.1.eq_or_lt with rfl | hx₀
    · exact h₀
    · exact h₁ x ⟨hx₀, hx.2⟩

/-- The values of a definable additive function on `(0, δ)` are not bounded from below by a positive
element. Otherwise all positive elements `v` of the image of the chart would be lower bounds,
because `v ≤ l y` for all `y` implies `v + v ≤ l y`. But `l y` belongs to this image for some `y`:
the values have the form `2 ^ n • κ q` with a fixed `n`, and `y` can be divided by `2 ^ n`. -/
theorem exists_mem_Ioo_apply_lt_of_add {l : V → V}
    (hl : letI := κ.plotSpace; L.DefinableOver (univ : Set M) l) {δ : V} (hδ : 0 < δ)
    (hδκ : δ ∈ κ.target) (hadd : IsAddUpTo δ l)
    {ε : V} (hε : 0 < ε) : ∃ y ∈ Ioo 0 δ, l y < ε := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  by_contra! hbound
  obtain ⟨d, hd, rfl⟩ := hδκ
  have hhalf : ∀ y ∈ Ioo 0 (κ.toFun d), ∃ z ∈ Ioo 0 (κ.toFun d), z + z = y ∧ l y = l z + l z := by
    intro y hy
    obtain ⟨m, hm, -, -, rfl⟩ := κ.exists_apply_eq hd hy.1 hy.2
    obtain ⟨m', -, h⟩ := κ.exists_two_nsmul_eq hm
    rw [two_nsmul] at h
    have h₁ : 0 < κ.toFun m' := by
      by_contra! h'
      exact hy.1.not_ge (h ▸ add_nonpos h' h')
    have h₂ : κ.toFun m' + κ.toFun m' < κ.toFun d := h ▸ hy.2
    exact ⟨κ.toFun m', ⟨h₁, (lt_add_of_pos_left _ h₁).trans h₂⟩, h, by
      rw [← hadd _ _ h₁.le h₁.le h₂, h]⟩
  -- all positive elements of the image of the chart are lower bounds
  have hlower : ∀ v ∈ κ.target, 0 < v → ∀ y ∈ Ioo 0 (κ.toFun d), v ≤ l y := by
    intro v hv hv₀
    obtain ⟨δ', hδ', hvδ', -⟩ := κ.exists_mem_target_gt hv hv
    have hκ : L.DefinableOver (univ : Set M) fun p : V × M => κ.toFun p.2 :=
      κ.definableOver_toFun.comp .snd
    have hdef : L.DefinableOver (univ : Set M) fun v : V =>
        ∀ m, 0 < κ.toFun m → κ.toFun m < κ.toFun d → v ≤ l (κ.toFun m) :=
      .forall_elem (P := fun v m => 0 < κ.toFun m → κ.toFun m < κ.toFun d → v ≤ l (κ.toFun m))
        (.imp (.lt_ordered κ.definableOver_const_zero hκ)
          (.imp (.lt_ordered hκ (κ.definableOver_toFun.comp (.const_sort d)))
            (.le_ordered .fst (hl.comp hκ))))
    have h := κ.forall_Ioo_of_eventually hdef hδ' ?_ (fun u _ _ h m hm₀ hm => ?_) v ⟨hv₀, hvδ'⟩
    · intro y hy
      obtain ⟨m, -, -, -, rfl⟩ := κ.exists_apply_eq hd hy.1 hy.2
      exact h m hy.1 hy.2
    · filter_upwards [Ioo_mem_nhdsGT hε] with u hu m hm₀ hm
      exact hu.2.le.trans (hbound _ ⟨hm₀, hm⟩)
    · obtain ⟨z, hz, -, hlz⟩ := hhalf _ ⟨hm₀, hm⟩
      obtain ⟨m', -, -, -, rfl⟩ := κ.exists_apply_eq hd hz.1 hz.2
      rw [hlz]
      exact add_le_add (h m' hz.1 hz.2) (h m' hz.1 hz.2)
  -- so `l` has no values of the form `2 ^ n • κ q`
  have hne : ∀ (n : ℕ) (q : M), q ∈ κ.source → ∀ y ∈ Ioo 0 (κ.toFun d),
      l y ≠ (2 ^ n : ℕ) • κ.toFun q := by
    intro n q hq
    induction n with
    | zero =>
      intro y hy h
      obtain ⟨v, hv, hqv, hv₀⟩ := κ.exists_mem_target_gt (κ.apply_mem_target hq) κ.zero_mem_target
      rw [pow_zero, one_nsmul] at h
      exact (hqv.trans_le (hlower v hv hv₀ y hy)).ne' h
    | succ n ih =>
      intro y hy h
      obtain ⟨z, hz, -, hlz⟩ := hhalf y hy
      refine ih z hz ((nsmul_right_inj two_ne_zero).1 ?_)
      rw [two_nsmul, ← hlz, h, pow_succ, mul_nsmul]
  obtain ⟨n, q, -, hq⟩ := κ.definableOver_iff_exists.1
    (hl.comp (κ.definableOver_toFun.comp (DefinableOver.apply (0 : Fin 1))))
  obtain ⟨m, -, -, hm₀, hm⟩ := κ.exists_apply_lt hδ
  exact hne n _ (hq fun _ => m).1 _ ⟨hm₀, hm⟩ (hq fun _ => m).2

/-- A definable additive function has the limit `0` at `0`. -/
theorem tendsto_zero_of_add {l : V → V}
    (hl : letI := κ.plotSpace; L.DefinableOver (univ : Set M) l) {δ : V} (hδ : 0 < δ)
    (hadd : IsAddUpTo δ l) : Tendsto l (𝓝[>] 0) (𝓝 0) := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  -- we may assume that `δ` belongs to the image of the chart
  obtain ⟨a, ha, -, ha₀, haδ⟩ := κ.exists_apply_lt hδ
  have ha' := κ.apply_mem_target ha
  replace hadd := hadd.mono haδ.le
  have h₀ := hadd.apply_zero ha₀
  rcases κ.eq_zero_or_strictMonoOn hl ha₀ ha' hadd with h | h | h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ha₀] with y hy
    exact (h y ⟨hy.1.le, hy.2⟩).symm
  · refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT ha₀] with y hy
      exact hu.trans (h₀ ▸ h ⟨le_rfl, ha₀⟩ ⟨hy.1.le, hy.2⟩ hy.1)
    · obtain ⟨y, hy, hyu⟩ := κ.exists_mem_Ioo_apply_lt_of_add hl ha₀ ha' hadd hu
      filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
      exact (h ⟨hz.1.le, hz.2.trans hy.2⟩ ⟨hy.1.le, hy.2⟩ hz.2).trans hyu
  · refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
    · obtain ⟨y, hy, hyu⟩ := κ.exists_mem_Ioo_apply_lt_of_add hl.neg_ordered ha₀ ha' hadd.neg
        (neg_pos.2 hu)
      filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
      exact (neg_lt_neg_iff.1 hyu).trans (h ⟨hz.1.le, hz.2.trans hy.2⟩ ⟨hy.1.le, hy.2⟩ hz.2)
    · filter_upwards [Ioo_mem_nhdsGT ha₀] with y hy
      exact (h₀ ▸ h ⟨le_rfl, ha₀⟩ ⟨hy.1.le, hy.2⟩ hy.1 : l y < 0).trans hu

section Endomorphism

variable {l : V →+ V}

/-- **A definable endomorphism of the chart vanishes, or it is injective.** -/
theorem apply_eq_zero_of_apply_eq_zero (hl : letI := κ.plotSpace; L.DefinableOver (univ : Set M) l)
    {t : V} (ht : t ∈ κ.target) (ht₀ : 0 < t) (hlt : l t = 0) {a : V} (ha : a ∈ κ.target) :
    l a = 0 := by
  have ha' : |a| ∈ κ.target := by
    rcases abs_choice a with h₁ | h₁ <;> rw [h₁]
    · exact ha
    · exact κ.neg_mem a ha
  obtain ⟨δ, hδ, htδ, haδ⟩ := κ.exists_mem_target_gt ht ha'
  have h₀ : (0 : V) ∈ Ico 0 δ := ⟨le_rfl, ht₀.trans htδ⟩
  have h₁ : l |a| = 0 := by
    rcases κ.eq_zero_or_strictMonoOn hl (ht₀.trans htδ) hδ fun x y _ _ _ => map_add l x y with
      h₂ | h₂ | h₂
    · exact h₂ _ ⟨abs_nonneg a, haδ⟩
    · have h₃ := h₂ h₀ ⟨ht₀.le, htδ⟩ ht₀
      rw [_root_.map_zero, hlt] at h₃
      exact absurd h₃ (lt_irrefl _)
    · have h₃ := h₂ h₀ ⟨ht₀.le, htδ⟩ ht₀
      rw [_root_.map_zero, hlt] at h₃
      exact absurd h₃ (lt_irrefl _)
  rcases abs_choice a with h₂ | h₂ <;> rw [h₂] at h₁
  · exact h₁
  · rwa [map_neg, neg_eq_zero] at h₁

/-- A definable endomorphism that is positive at one positive point of the chart is positive at all
small positive points. -/
theorem eventually_apply_pos (hl : letI := κ.plotSpace; L.DefinableOver (univ : Set M) l)
    {t : V} (ht : t ∈ κ.target) (ht₀ : 0 < t) (hlt : 0 < l t) :
    ∀ᶠ x in 𝓝[>] (0 : V), 0 < l x := by
  obtain ⟨δ, hδ, htδ, -⟩ := κ.exists_mem_target_gt ht ht
  have h₀ : (0 : V) ∈ Ico 0 δ := ⟨le_rfl, ht₀.trans htδ⟩
  rcases κ.eq_zero_or_strictMonoOn hl (ht₀.trans htδ) hδ fun x y _ _ _ => map_add l x y with
    h₂ | h₂ | h₂
  · exact absurd (h₂ t ⟨ht₀.le, htδ⟩) hlt.ne'
  · filter_upwards [Ioo_mem_nhdsGT (ht₀.trans htδ)] with x hx
    have h₃ := h₂ h₀ ⟨hx.1.le, hx.2⟩ hx.1
    rwa [_root_.map_zero] at h₃
  · have h₃ := h₂ h₀ ⟨ht₀.le, htδ⟩ ht₀
    rw [_root_.map_zero] at h₃
    exact absurd h₃ hlt.not_gt

end Endomorphism

end IntervalChart

end P0109.General
