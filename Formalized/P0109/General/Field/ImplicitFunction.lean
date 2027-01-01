module

public import Formalized.Common.DefinableSort
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
import Formalized.Common.SortOverMap
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Equations in one variable that depend on parameters

Let `M` be an o-minimal expansion of a dense linear order. The order need not be complete, but
nonempty bounded definable subsets of `M` have suprema. So definable continuous functions have the
intermediate value property (`exists_mem_Ioo_apply_eq`).

* `exists_definableOver_of_unique`: a definable property that holds for exactly one element of `M`
  gives a definable function. We use this for inverse functions and for functions that are defined
  by an equation.
* `exists_solution`: let `f p` be a definable family of strictly monotone functions such that
  `f p x` is continuous in `(p, x)`. Then the solution `x` of the equation `f p x = y p` is a
  definable and continuous function of `p`.
* `map_nhdsGT_of_strictMonoOn`: a definable, continuous and strictly increasing function maps small
  intervals at the right of a point onto small intervals at the right of its image.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

namespace P0109.General

section Unique

variable {L : Language} {M : Type*} [L.Structure M] [Nonempty M] {X : Type*} [PlotSpace L M X]

/-- If a definable property `P x` holds for exactly one element of `M`, then this element is the
value of a definable function of `x`. -/
theorem exists_definableOver_of_unique {P : X → M → Prop}
    (hP : L.DefinableOver (univ : Set M) fun z : X × M => P z.1 z.2) :
    ∃ g : X → M, L.DefinableOver (univ : Set M) g ∧
      ∀ x y, P x y → (∀ y', P x y' → y' = y) → g x = y := by
  obtain ⟨d⟩ := ‹Nonempty M›
  refine ⟨fun x => SortOver.uniqueOr (P x) d, .of_graph ?_, fun x y hy h =>
    SortOver.uniqueOr_eq hy h⟩
  have key : L.DefinableOver (univ : Set M) fun z : X × M =>
      P z.1 z.2 ∧ ∀ y', P z.1 y' → y' = z.2 :=
    hP.and (.forall_elem (P := fun (z : X × M) y' => P z.1 y' → y' = z.2)
      (.imp (hP.comp ((DefinableOver.fst.comp .fst).prodMk .snd)) (.eq .snd (.comp .snd .fst))))
  simp only [SortOver.uniqueOr_eq_iff]
  exact key.or (.and (DefinableOver.exists_elem
    (P := fun (z : X × M) y => P z.1 y ∧ ∀ y', P z.1 y' → y' = y)
    (key.comp ((DefinableOver.fst.comp .fst).prodMk .snd))).not (.eq (.const_sort d) .snd))

end Unique

variable {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M] [L.IsOrdered]
  [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M] [TopologicalSpace M] [OrderTopology M]

/-- **Intermediate value theorem.** A definable function that is continuous on a closed interval
takes all values between its values at the end points. -/
theorem exists_mem_Ioo_apply_eq {f : M → M} (hf : L.DefinableOver (univ : Set M) f) {lo hi y : M}
    (hlt : lo < hi) (hcont : ContinuousOn f (Icc lo hi))
    (hy : (f lo < y ∧ y < f hi) ∨ (f hi < y ∧ y < f lo)) : ∃ x ∈ Ioo lo hi, f x = y := by
  by_contra! hne
  have hne' : ∀ x ∈ Icc lo hi, f x ≠ y := fun x hx h => by
    rcases eq_or_lt_of_le hx.1 with rfl | h₁
    · exact hy.elim (fun h' => h'.1.ne h) fun h' => h'.2.ne' h
    rcases eq_or_lt_of_le hx.2 with rfl | h₂
    · exact hy.elim (fun h' => h'.2.ne' h) fun h' => h'.1.ne h
    · exact hne x ⟨h₁, h₂⟩ h
  have hIcc : L.DefinableOver (univ : Set M) fun x => x ∈ Icc lo hi :=
    .and (.le (.const_sort lo) .id) (.le .id (.const_sort hi))
  have hUV : ({x ∈ Icc lo hi | f x < y}.Nonempty) ∧ {x ∈ Icc lo hi | y < f x}.Nonempty :=
    hy.elim (fun h => ⟨⟨lo, left_mem_Icc.2 hlt.le, h.1⟩, ⟨hi, right_mem_Icc.2 hlt.le, h.2⟩⟩)
      fun h => ⟨⟨hi, right_mem_Icc.2 hlt.le, h.1⟩, ⟨lo, left_mem_Icc.2 hlt.le, h.2⟩⟩
  refine not_exists_definable₁_open_partition_Icc (L := L) hlt.le
    ⟨{x ∈ Icc lo hi | f x < y}, {x ∈ Icc lo hi | y < f x},
      definableOver_iff_definable₁.1 (hIcc.and (hf.lt (.const_sort y))),
      definableOver_iff_definable₁.1 (hIcc.and (.lt (.const_sort y) hf)), sep_subset _ _,
      sep_subset _ _, hUV.1, hUV.2, disjoint_left.2 fun x hx hx' => hx.2.not_gt hx'.2, ?_, ?_, ?_⟩
  · ext x
    exact ⟨fun hx => (hne' x hx).lt_or_gt.imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩,
      fun hx => hx.elim (fun h => h.1) fun h => h.1⟩
  · refine (congrArg IsOpen ?_).mp (isOpen_lt hcont.domRestrict (continuous_const (y := y)))
    ext x
    exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  · refine (congrArg IsOpen ?_).mp (isOpen_lt (continuous_const (y := y)) hcont.domRestrict)
    ext x
    exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩

/-- **Solutions of equations.** Let `f p` be a definable family of functions that are strictly
increasing on `[lo, hi]` for all `p` in `W`, or strictly decreasing for all `p` in `W`, and suppose
that `f p x` is continuous in `(p, x)` and that `y p` lies between the values of `f p` at the end
points. Then the solution `x` of the equation `f p x = y p` in the interval `(lo, hi)` is a
definable function of `p`, and it is continuous on `W`. -/
theorem exists_solution {P : Type*} [PlotSpace L M P] [IsSort L M P] [TopologicalSpace P]
    {f : P → M → M} (hf : L.DefinableOver (univ : Set M) fun z : P × M => f z.1 z.2) {y : P → M}
    (hy : L.DefinableOver (univ : Set M) y) {W : Set P} {lo hi : M} (hlt : lo < hi)
    (hcont : ContinuousOn (fun z : P × M => f z.1 z.2) (W ×ˢ Icc lo hi)) (hycont : ContinuousOn y W)
    (hmono : (∀ p ∈ W, StrictMonoOn (f p) (Icc lo hi) ∧ f p lo < y p ∧ y p < f p hi) ∨
      ∀ p ∈ W, StrictAntiOn (f p) (Icc lo hi) ∧ f p hi < y p ∧ y p < f p lo) :
    ∃ g : P → M, L.DefinableOver (univ : Set M) g ∧ ContinuousOn g W ∧
      ∀ p ∈ W, g p ∈ Ioo lo hi ∧ f p (g p) = y p ∧ ∀ x ∈ Icc lo hi, f p x = y p → x = g p := by
  have : Nonempty M := ⟨lo⟩
  have hinj : ∀ p ∈ W, InjOn (f p) (Icc lo hi) := fun p hp =>
    hmono.elim (fun h => (h p hp).1.injOn) fun h => (h p hp).1.injOn
  have hmem : ∀ {u}, u ∈ Ioo lo hi → u ∈ Icc lo hi := fun hu => Ioo_subset_Icc_self hu
  -- the solution exists
  have hex : ∀ p ∈ W, ∃ x ∈ Ioo lo hi, f p x = y p := fun p hp =>
    exists_mem_Ioo_apply_eq (hf.comp (g := fun x : M => (p, x)) ((DefinableOver.const_sort p).prodMk
      .id)) hlt (hcont.comp (Continuous.prodMk_right p).continuousOn fun x hx => ⟨hp, hx⟩)
      (hmono.imp (fun h => (h p hp).2) fun h => (h p hp).2)
  -- it is a definable function
  obtain ⟨g, hg, hgu⟩ := exists_definableOver_of_unique (L := L) (M := M)
    (P := fun (p : P) x => (lo < x ∧ x < hi) ∧ f p x = y p)
    (.and (.and (.lt (.const_sort lo) .snd) (.lt .snd (.const_sort hi))) (.eq hf (hy.comp .fst)))
  have hgW : ∀ p ∈ W, g p ∈ Ioo lo hi ∧ f p (g p) = y p := fun p hp => by
    obtain ⟨x, hx, hxy⟩ := hex p hp
    rw [hgu p x ⟨hx, hxy⟩ fun x' hx' => hinj p hp (hmem hx'.1) (hmem hx) (hx'.2.trans hxy.symm)]
    exact ⟨hx, hxy⟩
  refine ⟨g, hg, fun p hp => ?_, fun p hp => ⟨(hgW p hp).1, (hgW p hp).2, fun x hx hxy =>
    hinj p hp hx (hmem (hgW p hp).1) (hxy.trans (hgW p hp).2.symm)⟩⟩
  -- it is continuous: compare the values of `f p` and `y p` at points close to the solution
  have hcu : ∀ u ∈ Icc lo hi, ContinuousWithinAt (fun q => f q u) W p := fun u hu =>
    hcont.comp (Continuous.prodMk_left u).continuousOn (fun q hq => ⟨hq, hu⟩) p hp
  have hlt' : ∀ u ∈ Icc lo hi, f p u < y p → ∀ᶠ q in 𝓝[W] p, f q u < y q := fun u hu h =>
    (hcu u hu).eventually_lt (hycont p hp) h
  have hgt' : ∀ u ∈ Icc lo hi, y p < f p u → ∀ᶠ q in 𝓝[W] p, y q < f q u := fun u hu h =>
    (hycont p hp).eventually_lt (hcu u hu) h
  have hW : ∀ᶠ q in 𝓝[W] p, q ∈ W := self_mem_nhdsWithin
  obtain ⟨hgp, hfp⟩ := hgW p hp
  refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
  · rcases le_or_gt u lo with hu' | hu'
    · exact hW.mono fun q hq => hu'.trans_lt (hgW q hq).1.1
    have huI : u ∈ Icc lo hi := ⟨hu'.le, (hu.trans hgp.2).le⟩
    rcases hmono with h | h
    · filter_upwards [hW, hlt' u huI (hfp ▸ (h p hp).1 huI (hmem hgp) hu)] with q hq hq'
      rw [← (hgW q hq).2] at hq'
      exact ((h q hq).1.lt_iff_lt huI (hmem (hgW q hq).1)).1 hq'
    · filter_upwards [hW, hgt' u huI (hfp ▸ (h p hp).1 huI (hmem hgp) hu)] with q hq hq'
      rw [← (hgW q hq).2] at hq'
      exact ((h q hq).1.lt_iff_gt (hmem (hgW q hq).1) huI).1 hq'
  · rcases le_or_gt hi u with hu' | hu'
    · exact hW.mono fun q hq => (hgW q hq).1.2.trans_le hu'
    have huI : u ∈ Icc lo hi := ⟨(hgp.1.trans hu).le, hu'.le⟩
    rcases hmono with h | h
    · filter_upwards [hW, hgt' u huI (hfp ▸ (h p hp).1 (hmem hgp) huI hu)] with q hq hq'
      rw [← (hgW q hq).2] at hq'
      exact ((h q hq).1.lt_iff_lt (hmem (hgW q hq).1) huI).1 hq'
    · filter_upwards [hW, hlt' u huI (hfp ▸ (h p hp).1 (hmem hgp) huI hu)] with q hq hq'
      rw [← (hgW q hq).2] at hq'
      exact ((h q hq).1.lt_iff_gt huI (hmem (hgW q hq).1)).1 hq'

/-- A definable function that is continuous and strictly increasing on `[i, q)` maps small intervals
at the right of `i` onto small intervals at the right of `f i`. -/
theorem map_nhdsGT_of_strictMonoOn [NoMaxOrder M] {f : M → M}
    (hf : L.DefinableOver (univ : Set M) f) {i q : M} (hiq : i < q)
    (hcont : ContinuousOn f (Ico i q)) (hmono : StrictMonoOn f (Ico i q)) :
    map f (𝓝[>] i) = 𝓝[>] f i := by
  have hi : i ∈ Ico i q := ⟨le_rfl, hiq⟩
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) fun s hs => ?_
  · rw [← nhdsWithin_Ioo_eq_nhdsGT hiq]
    exact (hcont i hi).mono Ioo_subset_Ico_self
  · filter_upwards [Ioo_mem_nhdsGT hiq] with x hx using hmono hi ⟨hx.1.le, hx.2⟩ hx.1
  · obtain ⟨u', hu', huq⟩ := exists_between hiq
    obtain ⟨u, hu, hus⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hu').1 hs
    have huI : Icc i u ⊆ Ico i q := fun x hx => ⟨hx.1, hx.2.trans_lt (hu.2.trans_lt huq)⟩
    refine mem_of_superset (Ioo_mem_nhdsGT (hmono hi (huI ⟨hu.1.le, le_rfl⟩) hu.1)) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := exists_mem_Ioo_apply_eq hf hu.1 (hcont.mono huI) (.inl hy)
    exact hus hx

end P0109.General
