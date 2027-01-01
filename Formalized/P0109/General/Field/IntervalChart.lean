module

public import Formalized.P0109.General.Field.Boxes
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Charts of ordered groups

Let `M` be an o-minimal structure and `V` an ordered abelian group. An `IntervalChart` is a strictly
increasing map from an open interval of `M` onto a symmetric convex neighbourhood of `0` in `V` such
that the addition of small elements of `V` is definable in `M`. The group `V` itself need not be
definable.

* `IntervalChart.plotSpace`: `V` as a space with plots. A map to `V` is definable if it has the form
  `2 ^ n • κ (q x)` with a natural number `n` and a definable map `q` to the interval. The addition
  and the order of `V` are definable in this sense (`IntervalChart.definableOrderedAdd`), so the
  tactic `fun_prop` can be used for expressions in `V`. One can quantify over the interval in `M`,
  but not over `V`.
* `IntervalChart.symm`: the inverse of the chart. The chart and its inverse are definable
  (`IntervalChart.definableOver_toFun`, `IntervalChart.definableOver_symm`).

All this follows from one fact: every element of the image of the chart can be divided by two
(`IntervalChart.exists_two_nsmul_eq`), because definable sets have suprema. So two definable maps
`2 ^ m • κ q` and `2 ^ n • κ q'` can be written with the same exponent, and then in the sum
`2 ^ n • (κ q + κ q')` the bracket is twice the mean value of `κ q` and `κ q'`, which lies between
them and belongs to the image of the chart.

The files `MulChart`, `LetterFamily` and `OrderedQuotient` show how such charts arise from families
in ordered groups. The file `ChartedGroup` contains the first facts on definable functions in `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set PlotSpace

universe u v w

namespace P0109.General

section Plots

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {X Y : Type*} [PlotSpace L M X]
  [PlotSpace L M Y]

/-- A map is definable if its compositions with all definable maps from powers of `M` are. -/
private theorem definableOver_of_plots {f : X → Y} (h : ∀ (ι : Type) [Finite ι] (p : (ι → M) → X),
    L.DefinableOver (univ : Set M) p → L.DefinableOver (univ : Set M) fun v => f (p v)) :
    L.DefinableOver (univ : Set M) f := fun B hB ι _ p hp => by
  obtain rfl : B = univ := univ_subset_iff.1 hB
  have h₁ : L.DefinableOver (univ : Set M) p := fun C hC _ _ _ hg =>
    isPlot_comp (PlotSpace.mono hC hp) hg
  exact h ι p h₁ univ subset_rfl ι (fun v => v) fun _ => DefinableFun.proj L

/-- **Unique choice.** If for every `x` in a definable set there is exactly one `m` with `P x m`,
then there is a definable function that maps `x` to `m`. -/
private theorem exists_definableOver_of_existsUnique (c : M) {S : X → Prop} {P : X → M → Prop}
    (hS : L.DefinableOver (univ : Set M) S)
    (hP : L.DefinableOver (univ : Set M) fun p : X × M => P p.1 p.2)
    (h : ∀ x, S x → ∃! m, P x m) :
    ∃ f : X → M, L.DefinableOver (univ : Set M) f ∧ ∀ x, S x → P x (f x) := by
  classical
  refine ⟨fun x => if hx : S x then (h x hx).choose else c, .of_graph ?_, fun x hx => ?_⟩
  · refine (congrArg _ (funext fun p => propext ?_)).mp
      (((hS.comp .fst).and hP).or ((hS.comp .fst).not.and
        (DefinableOver.snd.eq (DefinableOver.const_sort c))) :
        L.DefinableOver (univ : Set M) fun p : X × M => (S p.1 ∧ P p.1 p.2) ∨ ¬ S p.1 ∧ p.2 = c)
    by_cases hx : S p.1
    · simp only [hx, true_and, not_true_eq_false, false_and, or_false, dite_true]
      exact ⟨fun h' => ((h p.1 hx).choose_spec.2 _ h').symm,
        fun h' => h' ▸ (h p.1 hx).choose_spec.1⟩
    · simp [hx, eq_comm]
  · simp only [hx, dite_true]
    exact (h x hx).choose_spec.1

end Plots

section Class

variable (L : Language.{u, v}) (M : Type w) [L.Structure M] (V : Type*) [AddCommGroup V]
  [LinearOrder V] [PlotSpace L M V]

/-- The addition and the order of `V` are definable. -/
class DefinableOrderedAdd : Prop where
  definableOver_add : L.DefinableOver (univ : Set M) fun p : V × V => p.1 + p.2
  definableOver_neg : L.DefinableOver (univ : Set M) fun v : V => -v
  definableOver_le : L.DefinableOver (univ : Set M) fun p : V × V => p.1 ≤ p.2

variable {L M V} [DefinableOrderedAdd L M V] {X : Type*} [PlotSpace L M X] {f g : X → V}

@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.add_ordered
    (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x + g x :=
  DefinableOrderedAdd.definableOver_add.comp (hf.prodMk hg)

@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.neg_ordered
    (hf : L.DefinableOver (univ : Set M) f) : L.DefinableOver (univ : Set M) fun x => -f x :=
  DefinableOrderedAdd.definableOver_neg.comp hf

@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.sub_ordered
    (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add_ordered hg.neg_ordered

@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.le_ordered
    (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x ≤ g x :=
  DefinableOrderedAdd.definableOver_le.comp (hf.prodMk hg)

@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.lt_ordered
    (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x < g x := by
  simpa only [not_le] using (hg.le_ordered hf).not

@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.eq_ordered
    (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x = g x := by
  simpa only [le_antisymm_iff] using (hf.le_ordered hg).and (hg.le_ordered hf)

end Class

variable (L : Language.{u, v}) (M : Type w) [LinearOrder M] [L.Structure M] (V : Type w)
  [AddCommGroup V] [LinearOrder V]

/-- A strictly increasing map `toFun` from an open interval of `M` onto a symmetric convex
neighbourhood of `0` in the ordered abelian group `V` such that the addition of `V` is definable on
the interval. -/
structure IntervalChart where
  /-- The lower end of the interval. -/
  lo : M
  /-- The upper end of the interval. -/
  hi : M
  /-- The point of the interval that belongs to `0`. -/
  zero : M
  /-- The map from the interval to `V`. Outside of the interval its value is `0`. -/
  toFun : M → V
  lo_lt_zero : lo < zero
  zero_lt_hi : zero < hi
  map_zero : toFun zero = 0
  apply_of_notMem : ∀ m, m ∉ Ioo lo hi → toFun m = 0
  strictMonoOn : StrictMonoOn toFun (Ioo lo hi)
  ordConnected : (toFun '' Ioo lo hi).OrdConnected
  neg_mem : ∀ v ∈ toFun '' Ioo lo hi, -v ∈ toFun '' Ioo lo hi
  definable_add : L.DefinableOver (univ : Set M) fun p : M × M × M =>
    (p.1 ∈ Ioo lo hi ∧ p.2.1 ∈ Ioo lo hi ∧ p.2.2 ∈ Ioo lo hi) ∧
      toFun p.1 + toFun p.2.1 = toFun p.2.2

variable {L M V}

namespace IntervalChart

variable (κ : IntervalChart L M V)

/-- The interval of `M` on which the chart is defined. -/
def source : Set M := Ioo κ.lo κ.hi

/-- The image of the chart, a symmetric convex neighbourhood of `0`. -/
def target : Set V := κ.toFun '' κ.source

/-- The group `V` as a space with plots: a map to `V` is a plot if it has the form
`2 ^ n • κ (q x)` with a definable map `q` to the interval. -/
@[reducible] def plotSpace : PlotSpace L M V where
  IsPlot A ι _ p := ∃ (n : ℕ) (q : (ι → M) → M), PlotSpace.IsPlot (L := L) A q ∧
    ∀ v, q v ∈ κ.source ∧ p v = (2 ^ n : ℕ) • κ.toFun (q v)
  mono_dcl h := fun ⟨n, q, hq, hp⟩ => ⟨n, q, PlotSpace.mono_dcl h hq, hp⟩
  isPlot_comp := fun ⟨n, _, hq, hp⟩ hg =>
    ⟨n, _, PlotSpace.isPlot_comp hq hg, fun _ => hp _⟩

open scoped Classical in
/-- The inverse of the chart. Outside of the image of the chart the value is `κ.zero`. -/
noncomputable def symm (v : V) : M := if h : v ∈ κ.target then h.choose else κ.zero

theorem symm_mem (v : V) : κ.symm v ∈ κ.source := by
  classical
  rw [symm]
  split_ifs with h
  · exact h.choose_spec.1
  · exact ⟨κ.lo_lt_zero, κ.zero_lt_hi⟩

theorem apply_symm {v : V} (hv : v ∈ κ.target) : κ.toFun (κ.symm v) = v := by
  classical
  rw [symm, dite_eq_left hv]
  exact hv.choose_spec.2

theorem symm_of_notMem {v : V} (hv : v ∉ κ.target) : κ.symm v = κ.zero := by
  classical
  rw [symm, dite_eq_right hv]

theorem symm_apply {m : M} (hm : m ∈ κ.source) : κ.symm (κ.toFun m) = m :=
  κ.strictMonoOn.injOn (κ.symm_mem _) hm (κ.apply_symm ⟨m, hm, rfl⟩)

theorem zero_mem_source : κ.zero ∈ κ.source := ⟨κ.lo_lt_zero, κ.zero_lt_hi⟩

theorem zero_mem_target : (0 : V) ∈ κ.target := ⟨κ.zero, κ.zero_mem_source, κ.map_zero⟩

/-- An element between two elements of the image of the chart belongs to the image. -/
theorem mem_target_of_mem_Icc {u v w : V} (hu : u ∈ κ.target) (hw : w ∈ κ.target)
    (hv : v ∈ Icc u w) : v ∈ κ.target := κ.ordConnected.out hu hw hv

theorem apply_mem_target {m : M} (hm : m ∈ κ.source) : κ.toFun m ∈ κ.target := ⟨m, hm, rfl⟩

theorem apply_pos_iff {m : M} (hm : m ∈ κ.source) : 0 < κ.toFun m ↔ κ.zero < m := by
  rw [← κ.map_zero, κ.strictMonoOn.lt_iff_lt κ.zero_mem_source hm]

/-- An element between `0` and an element of the image of the chart is the image of a point between
the two points. -/
theorem exists_apply_eq {d : M} (hd : d ∈ κ.source) {v : V} (h₀ : 0 < v) (h₁ : v < κ.toFun d) :
    ∃ m ∈ κ.source, κ.zero < m ∧ m < d ∧ κ.toFun m = v := by
  obtain ⟨m, hm, rfl⟩ := κ.mem_target_of_mem_Icc κ.zero_mem_target (κ.apply_mem_target hd)
    ⟨h₀.le, h₁.le⟩
  exact ⟨m, hm, (κ.apply_pos_iff hm).1 h₀, (κ.strictMonoOn.lt_iff_lt hm hd).1 h₁, rfl⟩

section Dense

variable [DenselyOrdered M]

/-- There are arbitrarily small positive points of the chart. -/
theorem exists_apply_lt {v : V} (hv : 0 < v) :
    ∃ a ∈ κ.source, κ.zero < a ∧ 0 < κ.toFun a ∧ κ.toFun a < v := by
  have key : ∀ {m}, m ∈ κ.source → κ.zero < m → 0 < κ.toFun m := fun hm h₁ => by
    have h₂ := κ.strictMonoOn κ.zero_mem_source hm h₁
    rwa [κ.map_zero] at h₂
  obtain ⟨m, hm₁, hm₂⟩ := exists_between κ.zero_lt_hi
  have hm : m ∈ κ.source := ⟨κ.lo_lt_zero.trans hm₁, hm₂⟩
  rcases lt_or_ge (κ.toFun m) v with h₁ | h₁
  · exact ⟨m, hm, hm₁, key hm hm₁, h₁⟩
  · obtain ⟨m', hm', rfl⟩ := κ.ordConnected.out κ.zero_mem_target ⟨m, hm, rfl⟩ ⟨hv.le, h₁⟩
    have h₂ : κ.zero < m' := by
      rwa [← κ.strictMonoOn.lt_iff_lt κ.zero_mem_source hm', κ.map_zero]
    obtain ⟨a, ha₁, ha₂⟩ := exists_between h₂
    have ha : a ∈ κ.source := ⟨κ.lo_lt_zero.trans ha₁, ha₂.trans hm'.2⟩
    exact ⟨a, ha, ha₁, key ha ha₁, κ.strictMonoOn ha hm' ha₂⟩

include κ in
/-- The group is densely ordered. -/
theorem densely [IsOrderedAddMonoid V] : DenselyOrdered V := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨a, -, -, ha₁, ha₂⟩ := κ.exists_apply_lt (sub_pos.2 hxy)
  exact ⟨x + κ.toFun a, lt_add_of_pos_right x ha₁, lt_sub_iff_add_lt'.1 ha₂⟩

end Dense

section Definable

variable [L.IsOrdered] [L.OrderedStructure M]

/-- The interval of the chart is definable. -/
theorem definableOver_mem_source :
    L.DefinableOver (univ : Set M) fun m : M => m ∈ κ.source :=
  isDefinableSetOver_Ioo _ _

omit [L.IsOrdered] [L.OrderedStructure M] in
/-- The addition of `V` in the chart is a definable relation. -/
theorem definableOver_apply_add_apply_eq {X : Type*} [PlotSpace L M X] {f g h : X → M}
    (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g)
    (hh : L.DefinableOver (univ : Set M) h) :
    L.DefinableOver (univ : Set M) fun x => (f x ∈ κ.source ∧ g x ∈ κ.source ∧ h x ∈ κ.source) ∧
      κ.toFun (f x) + κ.toFun (g x) = κ.toFun (h x) :=
  κ.definable_add.comp (hf.prodMk (hg.prodMk hh))

end Definable

section Half

variable [DenselyOrdered M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]
  [IsOrderedAddMonoid V]

omit [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] in
/-- There are arbitrarily small positive points of the chart, also after doubling. -/
theorem exists_apply_add_apply_lt {v : V} (hv : 0 < v) :
    ∃ a ∈ κ.source, κ.zero < a ∧ 0 < κ.toFun a ∧ κ.toFun a + κ.toFun a < v := by
  obtain ⟨a, ha, ha₀, ha₁, ha₂⟩ := κ.exists_apply_lt hv
  obtain ⟨b, hb, hb₀, hb₁, hb₂⟩ := κ.exists_apply_lt (lt_min ha₁ (sub_pos.2 ha₂))
  refine ⟨b, hb, hb₀, hb₁, ?_⟩
  calc κ.toFun b + κ.toFun b < κ.toFun a + (v - κ.toFun a) :=
        add_lt_add (hb₂.trans_le (min_le_left _ _)) (hb₂.trans_le (min_le_right _ _))
    _ = v := add_sub_cancel _ _

/-- Every element of the image of the chart can be divided by two. -/
theorem exists_two_nsmul_eq {m : M} (hm : m ∈ κ.source) :
    ∃ m' ∈ κ.source, 2 • κ.toFun m' = κ.toFun m := by
  -- it suffices to consider positive elements
  have key : ∀ m ∈ κ.source, κ.zero < m → ∃ m' ∈ κ.source, 2 • κ.toFun m' = κ.toFun m := by
    intro m hm hm₀
    have hpos : 0 < κ.toFun m := (κ.apply_pos_iff hm).2 hm₀
    -- the supremum of the points `b` with `2 • κ b ≤ κ m`
    let S : Set M := {b | (κ.zero ≤ b ∧ b ≤ m) ∧ ∃ c,
      ((b ∈ κ.source ∧ b ∈ κ.source ∧ c ∈ κ.source) ∧ κ.toFun b + κ.toFun b = κ.toFun c) ∧ c ≤ m}
    have hSdef : L.IsDefinableSetOver (univ : Set M) S :=
      .and (.and (.le (.const_sort _) .id) (.le .id (.const_sort _)))
        (.exists_elem (P := fun b c => ((b ∈ κ.source ∧ b ∈ κ.source ∧ c ∈ κ.source) ∧
          κ.toFun b + κ.toFun b = κ.toFun c) ∧ c ≤ m)
          (.and (κ.definableOver_apply_add_apply_eq .fst .fst .snd)
            (.le .snd (.const_sort _))))
    have hS : ∀ b, b ∈ S ↔ (κ.zero ≤ b ∧ b ≤ m) ∧ κ.toFun b + κ.toFun b ≤ κ.toFun m := by
      intro b
      refine and_congr_right fun hb => ⟨?_, fun h => ?_⟩
      · rintro ⟨c, ⟨⟨-, -, hc⟩, h⟩, hcm⟩
        rw [h]
        exact κ.strictMonoOn.monotoneOn hc hm hcm
      · have hb' : b ∈ κ.source := ⟨κ.lo_lt_zero.trans_le hb.1, hb.2.trans_lt hm.2⟩
        have hb₀ : 0 ≤ κ.toFun b :=
          κ.map_zero ▸ κ.strictMonoOn.monotoneOn κ.zero_mem_source hb' hb.1
        obtain ⟨c, hc, h'⟩ := κ.mem_target_of_mem_Icc κ.zero_mem_target (κ.apply_mem_target hm)
          ⟨add_nonneg hb₀ hb₀, h⟩
        refine ⟨c, ⟨⟨hb', hb', hc⟩, h'.symm⟩, ?_⟩
        rwa [← κ.strictMonoOn.le_iff_le hc hm, h']
    have hzero : κ.zero ∈ S := (hS _).2 ⟨⟨le_rfl, hm₀.le⟩, by simpa [κ.map_zero] using hpos.le⟩
    obtain ⟨b, hb⟩ := exists_isLUB_of_definable₁ (isDefinableSetOver_iff_definable₁.1 hSdef)
      ⟨_, hzero⟩ ⟨m, fun b hb => hb.1.2⟩
    have hb₀ : κ.zero ≤ b := hb.1 hzero
    have hbm : b ≤ m := hb.2 fun b hb => hb.1.2
    have hb' : b ∈ κ.source := ⟨κ.lo_lt_zero.trans_le hb₀, hbm.trans_lt hm.2⟩
    have hκb₀ : 0 ≤ κ.toFun b := κ.map_zero ▸ κ.strictMonoOn.monotoneOn κ.zero_mem_source hb' hb₀
    refine ⟨b, hb', ?_⟩
    rw [two_nsmul]
    rcases lt_trichotomy (κ.toFun b + κ.toFun b) (κ.toFun m) with h | h | h
    · -- a slightly larger point also belongs to the set
      obtain ⟨a, ha, -, ha₁, ha₂⟩ := κ.exists_apply_add_apply_lt (sub_pos.2 h)
      have h₁ : (κ.toFun b + κ.toFun a) + (κ.toFun b + κ.toFun a) < κ.toFun m := by
        have := lt_sub_iff_add_lt'.1 ha₂
        rwa [add_add_add_comm]
      have h₂ : κ.toFun b + κ.toFun a < κ.toFun m :=
        (lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos hκb₀ ha₁)).trans h₁
      obtain ⟨c, hc, hcb, hcm, hc'⟩ := κ.exists_apply_eq hm (add_pos_of_nonneg_of_pos hκb₀ ha₁) h₂
      have h₃ : c ∈ S := (hS c).2 ⟨⟨hcb.le, hcm.le⟩, by rw [hc']; exact h₁.le⟩
      have h₄ := κ.strictMonoOn.monotoneOn hc hb' (hb.1 h₃)
      rw [hc'] at h₄
      exact absurd h₄ (lt_add_of_pos_right _ ha₁).not_ge
    · exact h
    · -- a slightly smaller point is an upper bound
      have hκb : 0 < κ.toFun b := hκb₀.lt_of_ne fun h' => by
        rw [← h', add_zero] at h
        exact h.not_ge hpos.le
      obtain ⟨a, ha, -, ha₁, ha₂⟩ := κ.exists_apply_add_apply_lt (lt_min hκb (sub_pos.2 h))
      have h₁ : κ.toFun a < κ.toFun b :=
        (lt_add_of_pos_right _ ha₁).trans (ha₂.trans_le (min_le_left _ _))
      have h₂ : κ.toFun m < (κ.toFun b - κ.toFun a) + (κ.toFun b - κ.toFun a) := by
        have := lt_sub_comm.1 (ha₂.trans_le (min_le_right _ _))
        rwa [sub_add_sub_comm]
      obtain ⟨c, hc, -, hcb, hc'⟩ := κ.exists_apply_eq hb' (sub_pos.2 h₁)
        (sub_lt_self _ ha₁)
      refine absurd (hb.2 fun s hs => ?_) hcb.not_ge
      by_contra! hcs
      have hs' : s ∈ κ.source := ⟨κ.lo_lt_zero.trans_le hs.1.1, hs.1.2.trans_lt hm.2⟩
      have h₃ := κ.strictMonoOn hc hs' hcs
      rw [hc'] at h₃
      exact (h₂.trans (add_lt_add h₃ h₃)).not_ge ((hS s).1 hs).2
  rcases lt_trichotomy κ.zero m with h | rfl | h
  · exact key m hm h
  · exact ⟨κ.zero, hm, by simp [κ.map_zero]⟩
  · have hneg : κ.toFun m < 0 := κ.map_zero ▸ κ.strictMonoOn hm κ.zero_mem_source h
    obtain ⟨m₁, hm₁, h₁⟩ := κ.neg_mem _ (κ.apply_mem_target hm)
    obtain ⟨m₂, hm₂, h₂⟩ := key m₁ hm₁ ((κ.apply_pos_iff hm₁).1 (h₁ ▸ neg_pos.2 hneg))
    obtain ⟨m₃, hm₃, h₃⟩ := κ.neg_mem _ (κ.apply_mem_target hm₂)
    exact ⟨m₃, hm₃, by rw [h₃, neg_nsmul, h₂, h₁, neg_neg]⟩

/-- Every element of the image of the chart can be divided by `2 ^ n`. -/
theorem exists_two_pow_nsmul_eq (n : ℕ) {m : M} (hm : m ∈ κ.source) :
    ∃ m' ∈ κ.source, (2 ^ n : ℕ) • κ.toFun m' = κ.toFun m := by
  induction n with
  | zero => exact ⟨m, hm, by simp⟩
  | succ n ih =>
    obtain ⟨m₁, hm₁, h₁⟩ := ih
    obtain ⟨m₂, hm₂, h₂⟩ := κ.exists_two_nsmul_eq hm₁
    exact ⟨m₂, hm₂, by rw [pow_succ, mul_nsmul', h₂, h₁]⟩

end Half

section Calculus

/-- The definable maps from a power of `M` to `V` are the maps `2 ^ n • κ q` with a natural number
`n` and a definable map `q` to the interval of the chart. -/
theorem definableOver_iff_exists {ι : Type} [Finite ι] {p : (ι → M) → V} :
    (letI := κ.plotSpace; L.DefinableOver (univ : Set M) p) ↔
      ∃ (n : ℕ) (q : (ι → M) → M), L.DefinableOver (univ : Set M) q ∧
        ∀ v, q v ∈ κ.source ∧ p v = (2 ^ n : ℕ) • κ.toFun (q v) := by
  let := κ.plotSpace
  constructor
  · intro hp
    obtain ⟨n, q, hq, h⟩ := hp univ subset_rfl ι (fun v => v) fun _ => DefinableFun.proj L
    exact ⟨n, q, definableOver_iff_definableFun.2 hq, h⟩
  · rintro ⟨n, q, hq, h⟩ B hB κ' _ g hg
    exact ⟨n, _, hq B hB κ' g hg, fun v => h _⟩

variable [L.IsOrdered] [L.OrderedStructure M]

/-- There is a definable function `n : M → M` such that `κ (n a) = - κ a`. -/
theorem exists_neg : ∃ n : M → M, L.DefinableOver (univ : Set M) n ∧
    ∀ a ∈ κ.source, n a ∈ κ.source ∧ κ.toFun (n a) = -κ.toFun a := by
  have huniq : ∀ a ∈ κ.source, ∃! b, (a ∈ κ.source ∧ b ∈ κ.source ∧ κ.zero ∈ κ.source) ∧
      κ.toFun a + κ.toFun b = κ.toFun κ.zero := by
    intro a ha
    obtain ⟨b, hb, h⟩ := κ.neg_mem _ (κ.apply_mem_target ha)
    refine ⟨b, ⟨⟨ha, hb, κ.zero_mem_source⟩, by rw [h, add_neg_cancel, κ.map_zero]⟩, ?_⟩
    rintro b' ⟨⟨-, hb', -⟩, h'⟩
    refine κ.strictMonoOn.injOn hb' hb ?_
    rw [κ.map_zero] at h'
    rw [h, eq_neg_of_add_eq_zero_right h']
  obtain ⟨f, hf, h⟩ := exists_definableOver_of_existsUnique (L := L) κ.zero
    κ.definableOver_mem_source
    (κ.definableOver_apply_add_apply_eq .fst .snd (.const_sort _)) huniq
  refine ⟨f, hf, fun a ha => ?_⟩
  obtain ⟨⟨-, h₁, -⟩, h₂⟩ := h a ha
  rw [κ.map_zero] at h₂
  exact ⟨h₁, eq_neg_of_add_eq_zero_right h₂⟩

variable [DenselyOrdered M] [L.IsOMinimal M] [IsOrderedAddMonoid V]

/-- There is a definable function `m : M × M → M` such that `κ (m (a, b))` is the mean value of
`κ a` and `κ b`. -/
theorem exists_mean : ∃ m : M × M → M, L.DefinableOver (univ : Set M) m ∧
    ∀ a ∈ κ.source, ∀ b ∈ κ.source, m (a, b) ∈ κ.source ∧
      2 • κ.toFun (m (a, b)) = κ.toFun a + κ.toFun b := by
  -- the addition as a relation on `M`
  obtain ⟨R, hR, hR'⟩ : ∃ R : M × M × M → Prop, L.DefinableOver (univ : Set M) R ∧
      ∀ a b c, R (a, b, c) ↔ (a ∈ κ.source ∧ b ∈ κ.source ∧ c ∈ κ.source) ∧
        κ.toFun a + κ.toFun b = κ.toFun c := ⟨_, κ.definable_add, fun _ _ _ => Iff.rfl⟩
  have huniq : ∀ p : M × M, p.1 ∈ κ.source ∧ p.2 ∈ κ.source →
      ∃! c, ∃ a b, R (a, a, p.1) ∧ R (b, b, p.2) ∧ R (a, b, c) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    obtain ⟨a', ha', h₁⟩ := κ.exists_two_nsmul_eq ha
    obtain ⟨b', hb', h₂⟩ := κ.exists_two_nsmul_eq hb
    rw [two_nsmul] at h₁ h₂
    have h₃ : κ.toFun a' + κ.toFun b' ∈ κ.target := by
      rcases le_total (κ.toFun a') (κ.toFun b') with h | h
      · exact κ.mem_target_of_mem_Icc (κ.apply_mem_target ha) (κ.apply_mem_target hb)
          ⟨h₁ ▸ add_le_add le_rfl h, h₂ ▸ add_le_add h le_rfl⟩
      · exact κ.mem_target_of_mem_Icc (κ.apply_mem_target hb) (κ.apply_mem_target ha)
          ⟨h₂ ▸ add_le_add h le_rfl, h₁ ▸ add_le_add le_rfl h⟩
    obtain ⟨c, hc, h₄⟩ := h₃
    refine ⟨c, ⟨a', b', (hR' _ _ _).2 ⟨⟨ha', ha', ha⟩, h₁⟩, (hR' _ _ _).2 ⟨⟨hb', hb', hb⟩, h₂⟩,
      (hR' _ _ _).2 ⟨⟨ha', hb', hc⟩, h₄.symm⟩⟩, ?_⟩
    rintro c' ⟨a'', b'', h₅, h₆, h₇⟩
    rw [hR'] at h₅ h₆ h₇
    have hdouble : ∀ {x y : V}, x + x = y + y → x = y := fun {x y} h =>
      (nsmul_right_inj two_ne_zero).1 (by simpa only [two_nsmul] using h)
    refine κ.strictMonoOn.injOn h₇.1.2.2 hc ?_
    rw [h₄, ← h₇.2, hdouble (h₅.2.trans h₁.symm), hdouble (h₆.2.trans h₂.symm)]
  obtain ⟨f, hf, h⟩ := exists_definableOver_of_existsUnique (L := L) κ.zero
    (.and (κ.definableOver_mem_source.comp .fst) (κ.definableOver_mem_source.comp .snd))
    (by fun_prop) huniq
  refine ⟨f, hf, fun a ha b hb => ?_⟩
  obtain ⟨a', b', h₁, h₂, h₃⟩ := h (a, b) ⟨ha, hb⟩
  rw [hR'] at h₁ h₂ h₃
  refine ⟨h₃.1.2.2, ?_⟩
  rw [← h₃.2, two_nsmul, add_add_add_comm, h₁.2, h₂.2]

/-- Two definable maps from a power of `M` to `V` can be written in the form `2 ^ n • κ q` and
`2 ^ n • κ q'` with the same number `n`. -/
theorem exists_common_power {ι : Type} [Finite ι] {p p' : (ι → M) → V}
    (hp : letI := κ.plotSpace; L.DefinableOver (univ : Set M) p)
    (hp' : letI := κ.plotSpace; L.DefinableOver (univ : Set M) p') :
    ∃ (n : ℕ) (q q' : (ι → M) → M), L.DefinableOver (univ : Set M) q ∧
      L.DefinableOver (univ : Set M) q' ∧ ∀ v, (q v ∈ κ.source ∧ q' v ∈ κ.source) ∧
        p v = (2 ^ n : ℕ) • κ.toFun (q v) ∧ p' v = (2 ^ n : ℕ) • κ.toFun (q' v) := by
  obtain ⟨m, hm, hm'⟩ := κ.exists_mean
  -- the exponent can be increased
  have key : ∀ (k n : ℕ) (r : (ι → M) → V) (q : (ι → M) → M), L.DefinableOver (univ : Set M) q →
      (∀ v, q v ∈ κ.source ∧ r v = (2 ^ n : ℕ) • κ.toFun (q v)) →
      ∃ q' : (ι → M) → M, L.DefinableOver (univ : Set M) q' ∧
        ∀ v, q' v ∈ κ.source ∧ r v = (2 ^ (n + k) : ℕ) • κ.toFun (q' v) := by
    intro k n r q hq h
    induction k with
    | zero => exact ⟨q, hq, h⟩
    | succ k ih =>
      obtain ⟨q', hq', h'⟩ := ih
      refine ⟨fun v => m (q' v, κ.zero), hm.comp (hq'.prodMk (.const_sort _)), fun v => ?_⟩
      obtain ⟨h₁, h₂⟩ := hm' _ (h' v).1 _ κ.zero_mem_source
      rw [κ.map_zero, add_zero] at h₂
      exact ⟨h₁, by rw [(h' v).2, ← add_assoc, pow_succ, mul_nsmul', h₂]⟩
  obtain ⟨n, q, hq, h⟩ := κ.definableOver_iff_exists.1 hp
  obtain ⟨n', q', hq', h'⟩ := κ.definableOver_iff_exists.1 hp'
  obtain ⟨r, hr, h₁⟩ := key n' n p q hq h
  obtain ⟨r', hr', h₂⟩ := key n n' p' q' hq' h'
  refine ⟨n + n', r, r', hr, hr', fun v => ⟨⟨(h₁ v).1, (h₂ v).1⟩, (h₁ v).2, ?_⟩⟩
  rw [(h₂ v).2, add_comm n n']

/-- The addition and the order of `V` are definable. -/
theorem definableOrderedAdd : letI := κ.plotSpace; DefinableOrderedAdd L M V := by
  let := κ.plotSpace
  obtain ⟨m, hm, hm'⟩ := κ.exists_mean
  obtain ⟨n, hn, hn'⟩ := κ.exists_neg
  refine ⟨definableOver_of_plots fun ι _ p hp => ?_, definableOver_of_plots fun ι _ p hp => ?_,
    definableOver_of_plots fun ι _ p hp => ?_⟩
  · obtain ⟨k, q, q', hq, hq', h⟩ := κ.exists_common_power (DefinableOver.fst.comp hp)
      (DefinableOver.snd.comp hp)
    refine κ.definableOver_iff_exists.2 ⟨k + 1, fun v => m (q v, q' v), hm.comp (hq.prodMk hq'),
      fun v => ?_⟩
    obtain ⟨h₁, h₂⟩ := hm' _ (h v).1.1 _ (h v).1.2
    exact ⟨h₁, by rw [(h v).2.1, (h v).2.2, pow_succ, mul_nsmul', h₂, nsmul_add]⟩
  · obtain ⟨k, q, hq, h⟩ := κ.definableOver_iff_exists.1 hp
    refine κ.definableOver_iff_exists.2 ⟨k, fun v => n (q v), hn.comp hq, fun v => ?_⟩
    obtain ⟨h₁, h₂⟩ := hn' _ (h v).1
    exact ⟨h₁, by rw [(h v).2, h₂, neg_nsmul]⟩
  · obtain ⟨k, q, q', hq, hq', h⟩ := κ.exists_common_power (DefinableOver.fst.comp hp)
      (DefinableOver.snd.comp hp)
    refine (congrArg _ (funext fun v => propext ?_)).mp (hq.le hq')
    rw [(h v).2.1, (h v).2.2, nsmul_le_nsmul_iff_right (pow_ne_zero k two_ne_zero),
      κ.strictMonoOn.le_iff_le (h v).1.1 (h v).1.2]

omit [DenselyOrdered M] [L.IsOMinimal M] [IsOrderedAddMonoid V] in
/-- The chart is definable. -/
theorem definableOver_toFun : letI := κ.plotSpace; L.DefinableOver (univ : Set M) κ.toFun := by
  classical
  let := κ.plotSpace
  refine definableOver_of_plots fun ι _ p hp => κ.definableOver_iff_exists.2
    ⟨0, fun v => if p v ∈ κ.source then p v else κ.zero,
      .ite (κ.definableOver_mem_source.comp hp) hp (.const_sort _), fun v => ?_⟩
  by_cases h : p v ∈ κ.source
  · simp [h]
  · simp only [h, ite_false, pow_zero, one_nsmul]
    exact ⟨κ.zero_mem_source, by rw [κ.map_zero, κ.apply_of_notMem _ h]⟩

omit [L.IsOrdered] [L.OrderedStructure M] [DenselyOrdered M] [L.IsOMinimal M]
  [IsOrderedAddMonoid V] in
/-- The element `0` is allowed as a constant. -/
theorem definableOver_const_zero {X : Type*} [PlotSpace L M X] :
    letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun _ : X => (0 : V) := by
  let := κ.plotSpace
  exact definableOver_of_plots fun ι _ p hp => κ.definableOver_iff_exists.2
    ⟨0, fun _ => κ.zero, .const_sort _, fun v => ⟨κ.zero_mem_source, by simp [κ.map_zero]⟩⟩

/-- Definitions by cases. -/
theorem definableOver_ite {X : Type*} [PlotSpace L M X] {P : X → Prop} [DecidablePred P]
    {f g : X → V} (hP : L.DefinableOver (univ : Set M) P)
    (hf : letI := κ.plotSpace; L.DefinableOver (univ : Set M) f)
    (hg : letI := κ.plotSpace; L.DefinableOver (univ : Set M) g) :
    letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun x => if P x then f x else g x := by
  let := κ.plotSpace
  refine definableOver_of_plots fun ι _ p hp => ?_
  obtain ⟨k, q, q', hq, hq', h⟩ := κ.exists_common_power (hf.comp hp) (hg.comp hp)
  refine κ.definableOver_iff_exists.2 ⟨k, fun v => if P (p v) then q v else q' v, ?_, fun v => ?_⟩
  · convert DefinableOver.ite (hP.comp hp) hq hq'
  by_cases hv : P (p v)
  · simpa [hv] using ⟨(h v).1.1, (h v).2.1⟩
  · simpa [hv] using ⟨(h v).1.2, (h v).2.2⟩

/-- The image of the chart is definable. -/
theorem definableOver_mem_target :
    letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun v : V => v ∈ κ.target := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  exact .exists_elem (P := fun v m => m ∈ κ.source ∧ κ.toFun m = v)
    (.and (κ.definableOver_mem_source.comp .snd)
      ((κ.definableOver_toFun.comp .snd).eq_ordered .fst))

/-- The inverse of the chart is definable. -/
theorem definableOver_symm : letI := κ.plotSpace; L.DefinableOver (univ : Set M) κ.symm := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  refine .of_graph ((congrArg _ (funext fun p => propext ?_)).mp (.or
    (.and (κ.definableOver_mem_source.comp .snd)
      ((κ.definableOver_toFun.comp .snd).eq_ordered .fst))
    (.and (κ.definableOver_mem_target.comp .fst).not (.eq .snd (DefinableOver.const_sort κ.zero))) :
      L.DefinableOver (univ : Set M) fun p : V × M =>
        (p.2 ∈ κ.source ∧ κ.toFun p.2 = p.1) ∨ p.1 ∉ κ.target ∧ p.2 = κ.zero))
  obtain ⟨v, m⟩ := p
  change (m ∈ κ.source ∧ κ.toFun m = v) ∨ v ∉ κ.target ∧ m = κ.zero ↔ κ.symm v = m
  constructor
  · rintro (⟨hm, rfl⟩ | ⟨hv, rfl⟩)
    · exact κ.symm_apply hm
    · exact κ.symm_of_notMem hv
  · rintro rfl
    by_cases hv : v ∈ κ.target
    · exact .inl ⟨κ.symm_mem v, κ.apply_symm hv⟩
    · exact .inr ⟨hv, κ.symm_of_notMem hv⟩

end Calculus

end IntervalChart

end P0109.General
