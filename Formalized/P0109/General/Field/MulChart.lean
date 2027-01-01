module

public import Formalized.P0109.General.Field.IntervalChart
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Formalized.Common.FieldSort
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Charts of ordered groups that need not be commutative

Let `M` be an o-minimal structure and let `V` be a group with a total order that is invariant under
all translations. We consider a strictly increasing map `κ` from an interval of `M` onto a symmetric
convex neighbourhood of `1` in `V`, such that the products of two elements of the image can be
compared definably (`IsMulChart`).

* `IsMulChart.apply_mem_of_frequently`: let `H` be a subgroup of `V` such that `κ b ∈ H` is a
  definable condition on `b`. If `H` contains arbitrarily small elements `κ b > 1`, then `H`
  contains the image of `κ`.
* `IsMulChart.commute`: the elements of the image of `κ` commute with each other. Let `u` be such an
  element. If the elements `v > 1` with `u * v = v * u` are not arbitrarily small, then there is a
  least such element `v`. The map `w ↦ v * w⁻¹` exchanges the elements `w` between `1` and `v` with
  `u * w < w * u` and the elements with `w * u < u * w`. This is not possible, because the interval
  between `1` and `v` is definably connected.
* `IsMulChart.exists_intervalChart`: if an ordered abelian group `W` is embedded into `V`, and the
  image of `W` contains the image of `κ`, then `κ` defines a chart of `W`.

We need this for the quotient of the group of germs by the negligible elements (file
`OrderedQuotient`). A priori, this quotient need not be commutative.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [L.Structure M] {V : Type*} [Group V]
  [LinearOrder V]

variable (L) in
/-- A strictly increasing map `κ` from the interval `(lo, hi)` of `M` onto a symmetric convex
neighbourhood of `1` in the ordered group `V`, such that the condition `κ a * κ b ≤ κ c * κ d` is
definable. -/
structure IsMulChart (lo hi o : M) (κ : M → V) : Prop where
  mem : o ∈ Ioo lo hi
  map_one : κ o = 1
  strictMonoOn : StrictMonoOn κ (Ioo lo hi)
  ordConnected : (κ '' Ioo lo hi).OrdConnected
  inv_mem : ∀ a ∈ Ioo lo hi, ∃ b ∈ Ioo lo hi, κ b = (κ a)⁻¹
  definable_le : L.DefinableOver (univ : Set M) fun p : (M × M) × M × M =>
    ((p.1.1 ∈ Ioo lo hi ∧ p.1.2 ∈ Ioo lo hi) ∧ p.2.1 ∈ Ioo lo hi ∧ p.2.2 ∈ Ioo lo hi) ∧
      κ p.1.1 * κ p.1.2 ≤ κ p.2.1 * κ p.2.2

namespace IsMulChart

variable {lo hi o : M} {κ : M → V}

/-- The intermediate value property. -/
theorem exists_apply_eq (h : IsMulChart L lo hi o κ) {a b : M} (ha : a ∈ Ioo lo hi)
    (hb : b ∈ Ioo lo hi) {v : V} (h₁ : κ a < v) (h₂ : v < κ b) : ∃ c ∈ Ioo a b, κ c = v := by
  obtain ⟨c, hc, rfl⟩ := h.ordConnected.out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨h₁.le, h₂.le⟩
  exact ⟨c, ⟨(h.strictMonoOn.lt_iff_lt ha hc).1 h₁, (h.strictMonoOn.lt_iff_lt hc hb).1 h₂⟩, rfl⟩

theorem one_lt (h : IsMulChart L lo hi o κ) {a : M} (ha : a ∈ Ioo o hi) : 1 < κ a := by
  have h₁ := h.strictMonoOn h.mem ⟨h.mem.1.trans ha.1, ha.2⟩ ha.1
  rwa [h.map_one] at h₁

/-- For `o < c < s` we have `κ s = κ d * κ c` with `o < d < s`. -/
theorem exists_mul_eq [MulLeftStrictMono V] [MulRightStrictMono V] (h : IsMulChart L lo hi o κ)
    {s c : M} (hs : s ∈ Ioo o hi) (hc : c ∈ Ioo o s) : ∃ d ∈ Ioo o s, κ d * κ c = κ s := by
  have hs' : s ∈ Ioo lo hi := ⟨h.mem.1.trans hs.1, hs.2⟩
  have hc' : c ∈ Ioo lo hi := ⟨h.mem.1.trans hc.1, hc.2.trans hs.2⟩
  obtain ⟨d, hd, hds⟩ := h.exists_apply_eq h.mem hs' (v := κ s * (κ c)⁻¹)
    (by rw [h.map_one, lt_mul_inv_iff_mul_lt, one_mul]; exact h.strictMonoOn hc' hs' hc.2)
    (mul_lt_of_lt_one_right' _ (Left.inv_lt_one_iff.2 (h.one_lt ⟨hc.1, hc'.2⟩)))
  exact ⟨d, hd, by rw [hds, inv_mul_cancel_right]⟩

/-- **From a chart of `V` to a chart of an ordered abelian group `W`.** Here `W` is embedded into
`V`, and its image contains the image of `κ`. -/
theorem exists_intervalChart (h : IsMulChart L lo hi o κ) {W : Type w} [AddCommGroup W]
    [LinearOrder W] (e : Multiplicative W →* V) (he : StrictMono e)
    (hr : ∀ a ∈ Ioo lo hi, κ a ∈ range e) :
    ∃ κ' : IntervalChart L M W, κ'.lo = lo ∧ κ'.hi = hi ∧ κ'.zero = o ∧
      ∀ a ∈ Ioo lo hi, e (.ofAdd (κ'.toFun a)) = κ a := by
  classical
  choose! f hf using hr
  let g : M → W := fun a => if a ∈ Ioo lo hi then (f a).toAdd else 0
  have hg : ∀ a ∈ Ioo lo hi, e (.ofAdd (g a)) = κ a := fun a ha => by
    simp only [g, ite_eq_left ha, ofAdd_toAdd, hf a ha]
  have hinj : ∀ {v v' : W}, e (.ofAdd v) = e (.ofAdd v') → v = v' := fun h₁ =>
    Multiplicative.ofAdd.injective (he.injective h₁)
  refine ⟨{
    lo := lo
    hi := hi
    zero := o
    toFun := g
    lo_lt_zero := h.mem.1
    zero_lt_hi := h.mem.2
    map_zero := hinj (v := g o) (v' := 0)
      (by rw [hg o h.mem, h.map_one, ofAdd_zero, _root_.map_one])
    apply_of_notMem := fun m hm => ite_eq_right hm
    strictMonoOn := fun a ha b hb hab => ?_
    ordConnected := ⟨?_⟩
    neg_mem := ?_
    definable_add := ?_ }, rfl, rfl, rfl, hg⟩
  · have h₁ := h.strictMonoOn ha hb hab
    rw [← hg a ha, ← hg b hb, he.lt_iff_lt] at h₁
    exact h₁
  · rintro - ⟨a, ha, rfl⟩ - ⟨b, hb, rfl⟩ v ⟨h₁, h₂⟩
    obtain ⟨c, hc, hcv⟩ := h.ordConnected.out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      (show e (.ofAdd v) ∈ Icc (κ a) (κ b) from
        ⟨hg a ha ▸ he.monotone h₁, hg b hb ▸ he.monotone h₂⟩)
    exact ⟨c, hc, hinj ((hg c hc).trans hcv)⟩
  · rintro - ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hba⟩ := h.inv_mem a ha
    exact ⟨b, hb, hinj (by rw [hg b hb, hba, ofAdd_neg, map_inv, hg a ha])⟩
  · have ho : L.DefinableOver (univ : Set M) fun _ : M × M × M => o :=
      .const_sort o
    refine ((h.definable_le.comp (g := fun p : M × M × M => ((p.1, p.2.1), p.2.2, o))
      (.prodMk (.prodMk .fst (.comp .fst .snd)) (.prodMk (.comp .snd .snd) ho))).and
        (h.definable_le.comp (g := fun p : M × M × M => ((p.2.2, o), p.1, p.2.1))
          (.prodMk (.prodMk (.comp .snd .snd) ho) (.prodMk .fst (.comp .fst .snd))))).congr'
            fun p => propext ?_
    have h₁ : p.1 ∈ Ioo lo hi → p.2.1 ∈ Ioo lo hi → p.2.2 ∈ Ioo lo hi →
        (g p.1 + g p.2.1 = g p.2.2 ↔ κ p.1 * κ p.2.1 = κ p.2.2 * κ o) := fun ha hb hc => by
      rw [h.map_one, mul_one, ← hg _ ha, ← hg _ hb, ← hg _ hc, ← map_mul, ← ofAdd_add]
      exact ⟨fun h₁ => by rw [h₁], hinj⟩
    constructor
    · rintro ⟨⟨⟨⟨ha, hb⟩, hc, -⟩, h₂⟩, -, h₃⟩
      exact ⟨⟨ha, hb, hc⟩, (h₁ ha hb hc).2 (h₂.antisymm h₃)⟩
    · rintro ⟨⟨ha, hb, hc⟩, h₂⟩
      have h₃ := (h₁ ha hb hc).1 h₂
      exact ⟨⟨⟨⟨ha, hb⟩, hc, h.mem⟩, h₃.le⟩, ⟨⟨hc, h.mem⟩, ha, hb⟩, h₃.ge⟩

variable [DenselyOrdered M] [TopologicalSpace M] [OrderTopology M]

/-- The map `κ` is continuous with respect to the order topology of `V`. -/
theorem continuousAt [TopologicalSpace V] [OrderTopology V] (h : IsMulChart L lo hi o κ) {a : M}
    (ha : a ∈ Ioo lo hi) : ContinuousAt κ a := by
  refine continuousAt_of_monotoneOn_of_exists_between h.strictMonoOn.monotoneOn
    (Ioo_mem_nhds ha.1 ha.2) (fun v hv => ?_) fun v hv => ?_
  · obtain ⟨c, hc, hvc⟩ : ∃ c ∈ Ioo lo a, v ≤ κ c := by
      obtain ⟨c, hc, hca⟩ := exists_between ha.1
      rcases le_total v (κ c) with h₁ | h₁
      · exact ⟨c, ⟨hc, hca⟩, h₁⟩
      · obtain ⟨d, hd, rfl⟩ := h.ordConnected.out ⟨c, ⟨hc, hca.trans ha.2⟩, rfl⟩ ⟨a, ha, rfl⟩
          ⟨h₁, hv.le⟩
        exact ⟨d, ⟨hd.1, (h.strictMonoOn.lt_iff_lt hd ha).1 hv⟩, le_rfl⟩
    obtain ⟨d, hcd, hda⟩ := exists_between hc.2
    have hd : d ∈ Ioo lo hi := ⟨hc.1.trans hcd, hda.trans ha.2⟩
    exact ⟨d, hd, hvc.trans_lt (h.strictMonoOn ⟨hc.1, hc.2.trans ha.2⟩ hd hcd),
      h.strictMonoOn hd ha hda⟩
  · obtain ⟨c, hc, hvc⟩ : ∃ c ∈ Ioo a hi, κ c ≤ v := by
      obtain ⟨c, hac, hc⟩ := exists_between ha.2
      rcases le_total (κ c) v with h₁ | h₁
      · exact ⟨c, ⟨hac, hc⟩, h₁⟩
      · obtain ⟨d, hd, rfl⟩ := h.ordConnected.out ⟨a, ha, rfl⟩ ⟨c, ⟨ha.1.trans hac, hc⟩, rfl⟩
          ⟨hv.le, h₁⟩
        exact ⟨d, ⟨(h.strictMonoOn.lt_iff_lt ha hd).1 hv, hd.2⟩, le_rfl⟩
    obtain ⟨d, had, hdc⟩ := exists_between hc.1
    have hd : d ∈ Ioo lo hi := ⟨ha.1.trans had, hdc.trans hc.2⟩
    exact ⟨d, hd, h.strictMonoOn ha hd had,
      (h.strictMonoOn hd ⟨ha.1.trans hc.1, hc.2⟩ hdc).trans_le hvc⟩

/-- If `s > o` and `c > o`, then all elements `κ t` with `t > s` close to `s` are contained in
`κ s * κ (o, c)`. -/
theorem eventually_exists_mul_eq [MulLeftStrictMono V] (h : IsMulChart L lo hi o κ) {s c : M}
    (hs : s ∈ Ioo o hi) (hc : c ∈ Ioo o hi) :
    ∀ᶠ t in 𝓝[>] s, t ∈ Ioo o hi ∧ ∃ d ∈ Ioo o c, κ t = κ s * κ d := by
  let : TopologicalSpace V := Preorder.topology V
  have : OrderTopology V := ⟨rfl⟩
  have hs' : s ∈ Ioo lo hi := ⟨h.mem.1.trans hs.1, hs.2⟩
  have hc' : c ∈ Ioo lo hi := ⟨h.mem.1.trans hc.1, hc.2⟩
  have h₁ : κ s < κ s * κ c := lt_mul_of_one_lt_right' _ (h.one_lt hc)
  filter_upwards [Ioo_mem_nhdsGT hs.2, nhdsWithin_le_nhds ((h.continuousAt hs').eventually
    (gt_mem_nhds h₁))] with t ht htc
  have ht' : t ∈ Ioo lo hi := ⟨hs'.1.trans ht.1, ht.2⟩
  obtain ⟨d, hd, hdt⟩ := h.exists_apply_eq h.mem hc' (v := (κ s)⁻¹ * κ t)
    (by rw [h.map_one, lt_inv_mul_iff_mul_lt, mul_one]; exact h.strictMonoOn hs' ht' ht.1)
    (by rwa [inv_mul_lt_iff_lt_mul])
  exact ⟨⟨hs.1.trans ht.1, ht.2⟩, d, hd, by rw [hdt, mul_inv_cancel_left]⟩

variable [MulLeftStrictMono V] [MulRightStrictMono V] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M]

/-- A subgroup `H` that contains arbitrarily small elements `κ b > 1` contains the image of `κ`. -/
theorem apply_mem_of_frequently (h : IsMulChart L lo hi o κ) {H : Subgroup V}
    (hH : L.DefinableOver (univ : Set M) fun b : M => b ∈ Ioo lo hi ∧ κ b ∈ H)
    (hsmall : ∀ e ∈ Ioo o hi, ∃ b ∈ Ioo o e, κ b ∈ H) {a : M} (ha : a ∈ Ioo lo hi) : κ a ∈ H := by
  have hB := (hH.comp (.apply (0 : Fin 1))).definable_oMinimalStructure
  have hright : ∀ᶠ y in 𝓝[>] o, y ∈ {b | b ∈ Ioo lo hi ∧ κ b ∈ H} := by
    refine (eventually_nhdsGT_or hH o).resolve_right fun h₁ => ?_
    obtain ⟨e, he, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h₁
    obtain ⟨e', he', he''⟩ := exists_between (lt_min he h.mem.2)
    obtain ⟨b, hb, hbH⟩ := hsmall e' ⟨he', he''.trans_le (min_le_right _ _)⟩
    exact hsub ⟨hb.1, hb.2.trans (he''.trans_le (min_le_left _ _))⟩ ⟨⟨h.mem.1.trans hb.1,
      hb.2.trans (he''.trans_le (min_le_right _ _))⟩, hbH⟩
  -- the elements that are greater than `1`
  have key : ∀ b ∈ Ioo o hi, κ b ∈ H := fun b hb => by
    refine (hB.inter_Ioi_subset (B := {b | b ∈ Ioo lo hi ∧ κ b ∈ H}) ordConnected_Ico
      (left_mem_Ico.2 h.mem.2) hright (fun y hy hoy hsub => ?_) (fun y hy hoy hyB => ?_)
      ⟨⟨hb.1.le, hb.2⟩, hb.1⟩).2
    · obtain ⟨c, hc⟩ := exists_between hoy
      obtain ⟨d, hd, hdc⟩ := h.exists_mul_eq ⟨hoy, hy.2⟩ hc
      exact ⟨⟨h.mem.1.trans hoy, hy.2⟩, hdc ▸ H.mul_mem (hsub hd).2 (hsub hc).2⟩
    · obtain ⟨e, he, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hright
      obtain ⟨c, hc, hc'⟩ := exists_between (lt_min he h.mem.2)
      filter_upwards [h.eventually_exists_mul_eq ⟨hoy, hy.2⟩
        ⟨hc, hc'.trans_le (min_le_right _ _)⟩] with t ht
      obtain ⟨ht, d, hd, hdt⟩ := ht
      exact ⟨⟨h.mem.1.trans ht.1, ht.2⟩, hdt ▸ H.mul_mem hyB.2 (hsub ⟨hd.1, hd.2.trans
        (hc'.trans_le (min_le_left _ _))⟩).2⟩
  rcases lt_trichotomy a o with h₁ | rfl | h₁
  · obtain ⟨b, hb, hba⟩ := h.inv_mem a ha
    have h₂ : κ o < κ b := by
      rw [hba, h.map_one, Left.one_lt_inv_iff, ← h.map_one]
      exact h.strictMonoOn ha h.mem h₁
    have h₃ := key b ⟨(h.strictMonoOn.lt_iff_lt h.mem hb).1 h₂, hb.2⟩
    rwa [hba, inv_mem_iff] at h₃
  · rw [h.map_one]
    exact H.one_mem
  · exact key a ⟨h₁, ha.2⟩

/-- If a subgroup `H` does not contain arbitrarily small elements `κ b > 1`, then it contains a
smallest such element, or no such element. -/
theorem exists_least (h : IsMulChart L lo hi o κ) {H : Subgroup V}
    (hH : L.DefinableOver (univ : Set M) fun b : M => b ∈ Ioo lo hi ∧ κ b ∈ H)
    {e : M} (he : e ∈ Ioo o hi) (hsmall : ∀ b ∈ Ioo o e, κ b ∉ H) {a : M} (ha : a ∈ Ioo o hi)
    (haH : κ a ∈ H) : ∃ s ∈ Ioo o hi, κ s ∈ H ∧ ∀ b ∈ Ioo o s, κ b ∉ H := by
  have hmem : ∀ {b}, b ∈ Ioo o hi → b ∈ Ioo lo hi := fun hb => ⟨h.mem.1.trans hb.1, hb.2⟩
  have hB := (((DefinableOver.const_sort o).lt .id).and hH).comp
    (.apply (0 : Fin 1))
  obtain ⟨s, hs⟩ := hB.definable_oMinimalStructure.exists_isGLB
    (A := {b | o < b ∧ b ∈ Ioo lo hi ∧ κ b ∈ H}) ⟨a, ha.1, hmem ha, haH⟩ ⟨o, fun b hb => hb.1.le⟩
  have hes : e ≤ s := hs.2 fun b hb => not_lt.1 fun hbe => hsmall b ⟨hb.1, hbe⟩ hb.2.2
  have hs' : s ∈ Ioo o hi := ⟨he.1.trans_le hes, (hs.1 ⟨ha.1, hmem ha, haH⟩).trans_lt ha.2⟩
  refine ⟨s, hs', ?_, fun b hb hbH =>
    (hs.1 ⟨hb.1, hmem ⟨hb.1, hb.2.trans hs'.2⟩, hbH⟩).not_gt hb.2⟩
  -- otherwise there are two elements of `H` close to `s`, and their quotient is small
  by_contra hsH
  obtain ⟨t, hst, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually_exists_mul_eq hs' he)
  obtain ⟨b, hb, hsb, hbt⟩ := hs.exists_between' (fun h₁ => hsH h₁.2.2) hst
  obtain ⟨c, hc, hsc, hcb⟩ := hs.exists_between' (fun h₁ => hsH h₁.2.2) hsb
  obtain ⟨-, d, hd, hbd⟩ := hsub ⟨hsb, hbt⟩
  obtain ⟨r, hr, hrv⟩ := h.exists_apply_eq h.mem (hmem ⟨hd.1, hd.2.trans he.2⟩)
    (v := (κ c)⁻¹ * κ b)
    (by rw [h.map_one, lt_inv_mul_iff_mul_lt, mul_one]; exact h.strictMonoOn hc.2.1 hb.2.1 hcb)
    (by
      rw [inv_mul_lt_iff_lt_mul, hbd]
      exact mul_lt_mul_left (h.strictMonoOn (hmem hs') hc.2.1 hsc) _)
  exact hsmall r ⟨hr.1, hr.2.trans hd.2⟩ (hrv ▸ H.mul_mem (H.inv_mem hc.2.2) hb.2.2)

/-- An element `κ a > 1` of a chart commutes with all elements of the chart. -/
theorem commute_of_gt (h : IsMulChart L lo hi o κ) {a b : M} (ha : a ∈ Ioo o hi)
    (hb : b ∈ Ioo lo hi) : κ a * κ b = κ b * κ a := by
  have hmem : ∀ {b}, b ∈ Ioo o hi → b ∈ Ioo lo hi := fun hb => ⟨h.mem.1.trans hb.1, hb.2⟩
  have hadcl : L.DefinableOver (univ : Set M) fun _ : M => a :=
    .const_sort a
  -- the centralizer of `κ a` is definable
  have hle : L.DefinableOver (univ : Set M) fun b => b ∈ Ioo lo hi ∧ κ a * κ b ≤ κ b * κ a :=
    (h.definable_le.comp (g := fun b : M => ((a, b), b, a)) ((hadcl.prodMk .id).prodMk
      (.prodMk .id hadcl))).congr' fun b => propext
        ⟨fun h₁ => ⟨h₁.1.1.2, h₁.2⟩, fun h₁ => ⟨⟨⟨hmem ha, h₁.1⟩, h₁.1, hmem ha⟩, h₁.2⟩⟩
  have hge : L.DefinableOver (univ : Set M) fun b => b ∈ Ioo lo hi ∧ κ b * κ a ≤ κ a * κ b :=
    (h.definable_le.comp (g := fun b : M => ((b, a), a, b)) ((DefinableOver.id.prodMk hadcl).prodMk
      (.prodMk hadcl .id))).congr' fun b => propext
        ⟨fun h₁ => ⟨h₁.1.1.1, h₁.2⟩, fun h₁ => ⟨⟨⟨h₁.1, hmem ha⟩, hmem ha, h₁.1⟩, h₁.2⟩⟩
  have hcent : ∀ v, v ∈ Subgroup.centralizer {κ a} ↔ κ a * v = v * κ a := fun v =>
    Subgroup.mem_centralizer_singleton_iff.trans ⟨fun h₁ => h₁.eq.symm, fun h₁ => h₁.symm⟩
  have hH : L.DefinableOver (univ : Set M) fun b : M =>
      b ∈ Ioo lo hi ∧ κ b ∈ Subgroup.centralizer {κ a} :=
    (hle.and hge).congr' fun b => propext
      ⟨fun h₁ => ⟨h₁.1.1, (hcent _).2 (h₁.1.2.antisymm h₁.2.2)⟩,
        fun h₁ => ⟨⟨h₁.1, ((hcent _).1 h₁.2).le⟩, h₁.1, ((hcent _).1 h₁.2).ge⟩⟩
  refine (hcent _).1 (h.apply_mem_of_frequently hH ?_ hb)
  by_contra! hcon
  obtain ⟨e, he, hsmall⟩ := hcon
  -- the least element that commutes with `κ a`
  obtain ⟨s, hs, hsH, hsleast⟩ := h.exists_least hH he hsmall ha ((hcent _).2 rfl)
  have hss : ∀ {b}, b ∈ Ioo o s → b ∈ Ioo lo hi := fun hb => hmem ⟨hb.1, hb.2.trans hs.2⟩
  -- the map `v ↦ κ s * v⁻¹` changes the sign of the commutator with `κ a`
  have hswap : ∀ b ∈ Ioo o s, ∃ d ∈ Ioo o s, (κ a * κ b < κ b * κ a → κ d * κ a < κ a * κ d) ∧
      (κ b * κ a < κ a * κ b → κ a * κ d < κ d * κ a) := fun b hb => by
    obtain ⟨d, hd, hdb⟩ := h.exists_mul_eq hs hb
    have h₁ : κ a * κ d * κ b = κ d * κ b * κ a := by
      rw [mul_assoc, hdb]
      exact (hcent _).1 hsH
    refine ⟨d, hd, fun h₂ => ?_, fun h₂ => ?_⟩
    · refine lt_of_mul_lt_mul_right' (a := κ b) ?_
      rw [h₁, mul_assoc, mul_assoc]
      exact mul_lt_mul_right h₂ _
    · refine lt_of_mul_lt_mul_right' (a := κ b) ?_
      rw [h₁, mul_assoc, mul_assoc]
      exact mul_lt_mul_right h₂ _
  -- the two signs define open sets
  let : TopologicalSpace V := Preorder.topology V
  have : OrderTopology V := ⟨rfl⟩
  have : MulLeftMono V := mulLeftMono_of_mulLeftStrictMono V
  have : MulRightMono V := mulRightMono_of_mulRightStrictMono V
  have hcont₁ : ∀ b ∈ Ioo lo hi, ContinuousAt (fun b => κ a * κ b) b := fun b hb =>
    (OrderIso.mulLeft (κ a)).continuous.continuousAt.comp (h.continuousAt hb)
  have hcont₂ : ∀ b ∈ Ioo lo hi, ContinuousAt (fun b => κ b * κ a) b := fun b hb =>
    (OrderIso.mulRight (κ a)).continuous.continuousAt.comp (h.continuousAt hb)
  have hopen : ∀ {f g : M → V}, (∀ b ∈ Ioo lo hi, ContinuousAt f b) →
      (∀ b ∈ Ioo lo hi, ContinuousAt g b) → IsOpen {b | b ∈ Ioo lo hi ∧ f b < g b} :=
    fun hf hg => isOpen_iff_mem_nhds.2 fun b hb => by
      filter_upwards [Ioo_mem_nhds hb.1.1 hb.1.2, (hf b hb.1).eventually_lt (hg b hb.1) hb.2]
        with t h₁ h₂ using ⟨h₁, h₂⟩
  have hU : L.DefinableOver (univ : Set M) fun b => b ∈ Ioo lo hi ∧ κ a * κ b < κ b * κ a :=
    (hle.and hge.not).congr' fun b => propext
      ⟨fun h₁ => ⟨h₁.1.1, not_le.1 fun h₂ => h₁.2 ⟨h₁.1.1, h₂⟩⟩,
        fun h₁ => ⟨⟨h₁.1, h₁.2.le⟩, fun h₂ => h₂.2.not_gt h₁.2⟩⟩
  obtain ⟨b₀, hb₀⟩ := exists_between hs.1
  obtain ⟨d, hd, h₁, h₂⟩ := hswap b₀ hb₀
  rcases (hU.comp (.apply (0 : Fin 1))).definable_oMinimalStructure.subset_or_subset_of_ordConnected
    (U := {b | b ∈ Ioo lo hi ∧ κ a * κ b < κ b * κ a})
    (V := {b | b ∈ Ioo lo hi ∧ κ b * κ a < κ a * κ b}) (I := Ioo o s) ordConnected_Ioo
    ((hopen hcont₁ hcont₂).preimage continuous_subtypeVal)
    ((hopen hcont₂ hcont₁).preimage continuous_subtypeVal)
    (fun b hb => (lt_or_gt_of_ne fun h₃ => hsleast b hb ((hcent _).2 h₃)).imp
      (fun h₃ => ⟨hss hb, h₃⟩) fun h₃ => ⟨hss hb, h₃⟩)
    (disjoint_left.2 fun b hb hb' => hb.2.2.not_gt hb'.2.2) with h₃ | h₃
  · exact (h₁ (h₃ hb₀).2).not_gt (h₃ hd).2
  · exact (h₂ (h₃ hb₀).2).not_gt (h₃ hd).2

/-- **The elements of a chart commute.** -/
theorem commute (h : IsMulChart L lo hi o κ) {a b : M} (ha : a ∈ Ioo lo hi) (hb : b ∈ Ioo lo hi) :
    κ a * κ b = κ b * κ a := by
  rcases lt_trichotomy a o with h₁ | rfl | h₁
  · obtain ⟨c, hc, hca⟩ := h.inv_mem a ha
    have h₂ : κ o < κ c := by
      rw [hca, h.map_one, Left.one_lt_inv_iff, ← h.map_one]
      exact h.strictMonoOn ha h.mem h₁
    have h₃ : Commute (κ c) (κ b) :=
      h.commute_of_gt ⟨(h.strictMonoOn.lt_iff_lt h.mem hc).1 h₂, hc.2⟩ hb
    rw [hca, Commute.inv_left_iff] at h₃
    exact h₃
  · rw [h.map_one, one_mul, mul_one]
  · exact h.commute_of_gt ⟨h₁, ha.2⟩ hb

end IsMulChart

end P0109.General
