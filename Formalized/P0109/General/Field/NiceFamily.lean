module

public import Formalized.P0109.General.Field.Boxes
import Formalized.P0109.General.Field.ImplicitFunction

/-!
# Nice families of functions

Let `M` be an o-minimal structure. A *nice family* is a definable function `F i j a x` such that
`F i j a` is a continuous and strictly increasing function whose graph passes through the point
`(i, j)`. We call this graph the line through `(i, j)` with the slope `a`. The slope of a line is
the same at all its points, and two lines with different slopes meet at most once; to the right of
the point where they meet, the line with the larger slope is above the other line
(`IsNiceFamily`).

The slopes belong to an ordered set `S`, which is `M` or `M` with the opposite order. If one passes
to the inverse functions, then the order of the slopes changes (`IsNiceFamily.exists_inverse`).

* `exists_isNiceFamily_of_two_parameters`: a nice family from a definable function `G a b x` that
  depends on two parameters `a` and `b`. One only has to know what happens to the right of the
  points where two members of the family have the same value; it follows that two members cross at
  most once (`apply_lt_apply_of_two_parameters`).
* `IsLine`: an ordered sort that is isomorphic to `M` or to `M` with the opposite order.

A definable group that is not commutative gives a nice family (file `OfGroup`), and a nice family
gives a definable field (file `OfNiceFamily`).

These notions are due to Y. Peterzil and S. Starchenko, *A trichotomy theorem for o-minimal
structures*, Proc. London Math. Soc. (3) 77 (1998), 481–523, Section 4.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

section OrderDual

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {S : Type w} [PlotSpace L M S]

/-- A sort with the opposite order. -/
instance instPlotSpaceOrderDual : PlotSpace L M Sᵒᵈ := inferInstanceAs (PlotSpace L M S)

instance instIsSortOrderDual [IsSort L M S] : IsSort L M Sᵒᵈ := inferInstanceAs (IsSort L M S)

variable {X : Type*} [PlotSpace L M X] {A : Set M}

theorem definableOver_ofDual_iff {f : X → Sᵒᵈ} :
    L.DefinableOver A (fun x => OrderDual.ofDual (f x)) ↔ L.DefinableOver A f := Iff.rfl

variable (L M S) in
/-- An ordered sort that is isomorphic to `M` or to `M` with the opposite order. -/
class IsLine [LinearOrder M] [LinearOrder S] : Prop where
  exists_orderIso : (∃ e : S ≃o M, L.DefinableOver (univ : Set M) (e : S → M)) ∨
    ∃ e : S ≃o Mᵒᵈ, L.DefinableOver (univ : Set M) (e : S → Mᵒᵈ)

instance instIsLine [LinearOrder M] : IsLine L M M := ⟨.inl ⟨OrderIso.refl M, .id⟩⟩

instance instIsLineOrderDual [LinearOrder M] [LinearOrder S] [h : IsLine L M S] :
    IsLine L M Sᵒᵈ := by
  obtain ⟨e, he⟩ | ⟨e, he⟩ := h.exists_orderIso
  · exact ⟨.inr ⟨e.dual, he⟩⟩
  · exact ⟨.inl ⟨e.dual.trans (OrderIso.dualDual M).symm, he⟩⟩

end OrderDual

section Basic

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [L.Structure M] [TopologicalSpace M]
  {S : Type w} [LinearOrder S] [TopologicalSpace S] [PlotSpace L M S]

variable (L) in
/-- A nice family of functions on the intervals `X` and `Y`, with slopes in the interval `A`. For
`i ∈ X`, `j ∈ Y` and `a ∈ A` the function `F i j a` is strictly increasing and continuous on `X`,
and its graph passes through `(i, j)`. -/
structure IsNiceFamily (X Y : Set M) (A : Set S) (F : M → M → S → M → M) : Prop where
  isInterval_source : IsInterval X
  isInterval_target : IsInterval Y
  isInterval_slopes : IsInterval A
  definable : L.DefinableOver (univ : Set M) fun p : M × M × S × M => F p.1 p.2.1 p.2.2.1 p.2.2.2
  /-- The line passes through `(i, j)`. -/
  apply_self : ∀ i ∈ X, ∀ j ∈ Y, ∀ a ∈ A, F i j a i = j
  /-- The slope is the same at all points of a line. -/
  apply_apply : ∀ i ∈ X, ∀ j ∈ Y, ∀ a ∈ A, ∀ i' ∈ X, F i j a i' ∈ Y →
    ∀ x ∈ X, F i' (F i j a i') a x = F i j a x
  continuousOn : ContinuousOn (fun p : M × M × S × M => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (X ×ˢ Y ×ˢ A ×ˢ X)
  strictMonoOn : ∀ i ∈ X, ∀ j ∈ Y, ∀ a ∈ A, StrictMonoOn (F i j a) X
  lt_of_lt : ∀ i ∈ X, ∀ j ∈ Y, ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ x ∈ X, i < x →
    F i j a x < F i j a' x
  gt_of_lt : ∀ i ∈ X, ∀ j ∈ Y, ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ x ∈ X, x < i →
    F i j a' x < F i j a x

namespace IsNiceFamily

variable {X Y : Set M} {A : Set S} {F : M → M → S → M → M}

/-- A nice family stays nice on smaller intervals. -/
theorem mono (hF : IsNiceFamily L X Y A F) {X' Y' : Set M} {A' : Set S} (hX : IsInterval X')
    (hXX : X' ⊆ X) (hY : IsInterval Y') (hYY : Y' ⊆ Y) (hA : IsInterval A') (hAA : A' ⊆ A) :
    IsNiceFamily L X' Y' A' F where
  isInterval_source := hX
  isInterval_target := hY
  isInterval_slopes := hA
  definable := hF.definable
  apply_self i hi j hj a ha := hF.apply_self i (hXX hi) j (hYY hj) a (hAA ha)
  apply_apply i hi j hj a ha i' hi' h x hx :=
    hF.apply_apply i (hXX hi) j (hYY hj) a (hAA ha) i' (hXX hi') (hYY h) x (hXX hx)
  continuousOn := hF.continuousOn.mono
    (prod_mono hXX (prod_mono hYY (prod_mono hAA hXX)))
  strictMonoOn i hi j hj a ha := (hF.strictMonoOn i (hXX hi) j (hYY hj) a (hAA ha)).mono hXX
  lt_of_lt i hi j hj a ha a' ha' h x hx :=
    hF.lt_of_lt i (hXX hi) j (hYY hj) a (hAA ha) a' (hAA ha') h x (hXX hx)
  gt_of_lt i hi j hj a ha a' ha' h x hx :=
    hF.gt_of_lt i (hXX hi) j (hYY hj) a (hAA ha) a' (hAA ha') h x (hXX hx)

/-- The slopes can be replaced by their images under a definable order isomorphism. -/
theorem comp_orderIso [OrderTopology S] {S' : Type w} [LinearOrder S'] [TopologicalSpace S']
    [OrderTopology S'] [PlotSpace L M S'] (hF : IsNiceFamily L X Y A F) (e : S' ≃o S)
    (he : L.DefinableOver (univ : Set M) (e : S' → S)) :
    IsNiceFamily L X Y (e ⁻¹' A) fun i j a => F i j (e a) where
  isInterval_source := hF.isInterval_source
  isInterval_target := hF.isInterval_target
  isInterval_slopes := by
    obtain ⟨p, q, hpq, rfl⟩ := hF.isInterval_slopes
    exact ⟨e.symm p, e.symm q, e.symm.lt_iff_lt.2 hpq, e.preimage_Ioo p q⟩
  definable := hF.definable.comp (g := fun p : M × M × S' × M => (p.1, p.2.1, e p.2.2.1, p.2.2.2))
    (.prodMk .fst (.prodMk (.comp .fst .snd) (.prodMk (he.comp (.comp .fst (.comp .snd .snd)))
      (.comp .snd (.comp .snd .snd)))))
  apply_self i hi j hj a ha := hF.apply_self i hi j hj (e a) ha
  apply_apply i hi j hj a ha := hF.apply_apply i hi j hj (e a) ha
  continuousOn := hF.continuousOn.comp (t := X ×ˢ Y ×ˢ A ×ˢ X)
    (f := fun p : M × M × S' × M => (p.1, p.2.1, e p.2.2.1, p.2.2.2))
    (Continuous.continuousOn (by
      have := e.continuous
      fun_prop)) fun _ hp => hp
  strictMonoOn i hi j hj a ha := hF.strictMonoOn i hi j hj (e a) ha
  lt_of_lt i hi j hj a ha a' ha' h := hF.lt_of_lt i hi j hj (e a) ha (e a') ha' (e.lt_iff_lt.2 h)
  gt_of_lt i hi j hj a ha a' ha' h := hF.gt_of_lt i hi j hj (e a) ha (e a') ha' (e.lt_iff_lt.2 h)

/-! ### A single line -/

/-- The lines through one point form a definable family. -/
theorem definable_lines (hF : IsNiceFamily L X Y A F) (i j : M) :
    L.DefinableOver (univ : Set M) fun p : S × M => F i j p.1 p.2 :=
  hF.definable.comp (g := fun p : S × M => (i, j, p.1, p.2))
    ((DefinableOver.const_sort i).prodMk ((DefinableOver.const_sort j).prodMk (.prodMk .fst .snd)))

theorem definable_line [IsSort L M S] (hF : IsNiceFamily L X Y A F) (i j : M) (a : S) :
    L.DefinableOver (univ : Set M) (F i j a) :=
  (hF.definable_lines i j).comp (g := fun x : M => (a, x)) ((DefinableOver.const_sort a).prodMk .id)

theorem continuousOn_line (hF : IsNiceFamily L X Y A F) {i j : M} {a : S} (hi : i ∈ X)
    (hj : j ∈ Y) (ha : a ∈ A) : ContinuousOn (F i j a) X :=
  hF.continuousOn.comp (f := fun x => (i, j, a, x)) (by fun_prop) fun _ hx => ⟨hi, hj, ha, hx⟩

theorem continuousOn_slope (hF : IsNiceFamily L X Y A F) {i j x : M} (hi : i ∈ X) (hj : j ∈ Y)
    (hx : x ∈ X) : ContinuousOn (fun a => F i j a x) A :=
  hF.continuousOn.comp (f := fun a => (i, j, a, x)) (by fun_prop) fun _ ha => ⟨hi, hj, ha, hx⟩

theorem continuousAt_slope [OrderTopology S] (hF : IsNiceFamily L X Y A F) {i j x : M} {a : S}
    (hi : i ∈ X) (hj : j ∈ Y) (ha : a ∈ A) (hx : x ∈ X) : ContinuousAt (fun a => F i j a x) a :=
  (hF.continuousOn_slope hi hj hx).continuousAt (hF.isInterval_slopes.mem_nhds ha)

variable [OrderTopology M]

theorem continuousAt_line (hF : IsNiceFamily L X Y A F) {i j x : M} {a : S} (hi : i ∈ X)
    (hj : j ∈ Y) (ha : a ∈ A) (hx : x ∈ X) : ContinuousAt (F i j a) x :=
  (hF.continuousOn_line hi hj ha).continuousAt (hF.isInterval_source.mem_nhds hx)

/-- If `x` tends to `i` from the right, then a line through `(i, j)` tends to `j` from the right. -/
theorem tendsto_line (hF : IsNiceFamily L X Y A F) {i j : M} {a : S} (hi : i ∈ X) (hj : j ∈ Y)
    (ha : a ∈ A) : Tendsto (F i j a) (𝓝[>] i) (𝓝[>] j) := by
  have h := (hF.continuousAt_line hi hj ha hi).tendsto
  rw [hF.apply_self i hi j hj a ha] at h
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (h.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hF.isInterval_source.mem_nhds hi)] with x hx hxX
  have h' := hF.strictMonoOn i hi j hj a ha hi hxX hx
  rwa [hF.apply_self i hi j hj a ha] at h'

end IsNiceFamily

end Basic

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  [TopologicalSpace M] [OrderTopology M]
  {S : Type w} [LinearOrder S] [TopologicalSpace S] [PlotSpace L M S]

namespace IsNiceFamily

variable {X Y : Set M} {A : Set S} {F : M → M → S → M → M}

omit [NoMinOrder M] [Nonempty M] in
/-- A line through `(i, j)` maps small intervals at the right of `i` onto small intervals at the
right of `j`. -/
theorem map_nhdsGT (hF : IsNiceFamily L X Y A F) [IsSort L M S] {i j : M} {a : S} (hi : i ∈ X)
    (hj : j ∈ Y) (ha : a ∈ A) : map (F i j a) (𝓝[>] i) = 𝓝[>] j := by
  obtain ⟨p, q, hpq, rfl⟩ := hF.isInterval_source
  have hsub : Ico i q ⊆ Ioo p q := fun x hx => ⟨hi.1.trans_le hx.1, hx.2⟩
  have h := map_nhdsGT_of_strictMonoOn (hF.definable_line i j a) hi.2
    ((hF.continuousOn_line hi hj ha).mono hsub) ((hF.strictMonoOn i hi j hj a ha).mono hsub)
  rwa [hF.apply_self i hi j hj a ha] at h

omit [Nonempty M] in
/-- **The inverse family.** If the lines are regarded as functions of the second coordinate, then
one gets a nice family on smaller intervals, with the opposite order of the slopes. The point
`F' j i a y` is the point of `X` where the line `F i j a` has the value `y`. -/
theorem exists_inverse [OrderTopology S] [DenselyOrdered S] [NoMinOrder S] [NoMaxOrder S]
    [IsSort L M S] (hF : IsNiceFamily L X Y A F) :
    ∃ (X' Y' : Set M) (A' : Set S) (F' : M → M → Sᵒᵈ → M → M), X' ⊆ X ∧ Y' ⊆ Y ∧ A' ⊆ A ∧
      IsNiceFamily L Y' X' (OrderDual.ofDual ⁻¹' A') F' ∧
      ∀ i ∈ X', ∀ j ∈ Y', ∀ a ∈ A', ∀ y ∈ Y',
        F' j i (OrderDual.toDual a) y ∈ X ∧ F i j a (F' j i (OrderDual.toDual a) y) = y := by
  obtain ⟨i₀, hi₀⟩ := hF.isInterval_source.nonempty
  obtain ⟨j₀, hj₀⟩ := hF.isInterval_target.nonempty
  obtain ⟨a₀, ha₀⟩ := hF.isInterval_slopes.nonempty
  have hXn := hF.isInterval_source.mem_nhds hi₀
  have hYn := hF.isInterval_target.mem_nhds hj₀
  have hAn := hF.isInterval_slopes.mem_nhds ha₀
  obtain ⟨p, q, hpq, rfl⟩ := hF.isInterval_source
  obtain ⟨lo, hlo, hlo'⟩ := exists_between hi₀.1
  obtain ⟨hi, hhi, hhi'⟩ := exists_between hi₀.2
  have hIcc : Icc lo hi ⊆ Ioo p q := Icc_subset_Ioo hlo hhi'
  have hlohi : lo < hi := hlo'.trans hhi
  have hloX : lo ∈ Ioo p q := hIcc ⟨le_rfl, hlohi.le⟩
  have hhiX : hi ∈ Ioo p q := hIcc ⟨hlohi.le, le_rfl⟩
  -- for lines close to a given line, all values close to `j₀` are taken between `lo` and `hi`
  have hc : ∀ u ∈ Ioo p q, ContinuousAt (fun z : M × M × S × M => F z.1 z.2.1 z.2.2.1 u)
      (i₀, j₀, a₀, j₀) := fun u hu =>
    ContinuousAt.comp (f := fun z : M × M × S × M => (z.1, z.2.1, z.2.2.1, u))
      (hF.continuousOn.continuousAt (prod_mem_nhds hXn (prod_mem_nhds hYn (prod_mem_nhds hAn
        (hF.isInterval_source.mem_nhds hu))))) (by fun_prop)
  have hV : {z : M × M × S × M | F z.1 z.2.1 z.2.2.1 lo < z.2.2.2 ∧
      z.2.2.2 < F z.1 z.2.1 z.2.2.1 hi} ∈ 𝓝 (i₀, j₀, a₀, j₀) := by
    have hs : ContinuousAt (fun z : M × M × S × M => z.2.2.2) (i₀, j₀, a₀, j₀) := by fun_prop
    have h₀ := hF.apply_self i₀ hi₀ j₀ hj₀ a₀ ha₀
    refine ((hc lo hloX).eventually_lt hs ?_).and (hs.eventually_lt (hc hi hhiX) ?_)
    · exact (hF.strictMonoOn i₀ hi₀ j₀ hj₀ a₀ ha₀ hloX hi₀ hlo').trans_eq h₀
    · exact h₀.symm.trans_lt (hF.strictMonoOn i₀ hi₀ j₀ hj₀ a₀ ha₀ hi₀ hhiX hhi)
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV₁⟩ := mem_nhds_prod_iff.1 hV
  obtain ⟨U₂, hU₂, V₂, hV₂, hUV₂⟩ := mem_nhds_prod_iff.1 hV₁
  obtain ⟨U₃, hU₃, U₄, hU₄, hUV₃⟩ := mem_nhds_prod_iff.1 hV₂
  obtain ⟨X', hX', -, hXU⟩ := exists_isInterval_subset (inter_mem hU₁ (Ioo_mem_nhds hlo' hhi))
  obtain ⟨Y', hY', -, hYU⟩ := exists_isInterval_subset (inter_mem (inter_mem hU₂ hU₄) hYn)
  obtain ⟨A', hA', -, hAU⟩ := exists_isInterval_subset (inter_mem hU₃ hAn)
  have hXI : X' ⊆ Ioo lo hi := fun i h => (hXU h).2
  have hXX : X' ⊆ Ioo p q := hXI.trans (Ioo_subset_Icc_self.trans hIcc)
  have hYY : Y' ⊆ Y := fun j h => (hYU h).2
  have hAA : A' ⊆ A := fun a h => (hAU h).2
  have hval : ∀ i ∈ X', ∀ j ∈ Y', ∀ a ∈ A', ∀ y ∈ Y', F i j a lo < y ∧ y < F i j a hi :=
    fun i h₁ j h₂ a h₃ y h₄ => hUV₁ (mk_mem_prod (hXU h₁).1 (hUV₂ (mk_mem_prod (hYU h₂).1.1
      (hUV₃ (mk_mem_prod (hAU h₃).1 (hYU h₄).1.2)))))
  -- the inverse functions
  obtain ⟨g, hg, hgc, hgs⟩ := exists_solution (L := L) (M := M) (P := M × M × Sᵒᵈ × M)
    (f := fun z x => F z.2.1 z.1 (OrderDual.ofDual z.2.2.1) x) (y := fun z => z.2.2.2)
    (hF.definable.comp (g := fun z : (M × M × Sᵒᵈ × M) × M =>
        (z.1.2.1, z.1.1, OrderDual.ofDual z.1.2.2.1, z.2))
      ((DefinableOver.fst.comp (.comp .snd .fst)).prodMk ((DefinableOver.fst.comp .fst).prodMk
        (((DefinableOver.fst.comp (.comp .snd (.comp .snd .fst))) :
          L.DefinableOver univ fun z : (M × M × Sᵒᵈ × M) × M => z.1.2.2.1).prodMk .snd))))
    (.comp .snd (.comp .snd .snd)) (W := Y' ×ˢ X' ×ˢ (OrderDual.ofDual ⁻¹' A') ×ˢ Y') hlohi
    (hF.continuousOn.comp (f := fun z : (M × M × Sᵒᵈ × M) × M =>
        (z.1.2.1, z.1.1, OrderDual.ofDual z.1.2.2.1, z.2))
      (Continuous.continuousOn (by
        have : Continuous (OrderDual.ofDual : Sᵒᵈ → S) := continuous_ofDual
        fun_prop))
      fun z hz => ⟨hXX hz.1.2.1, hYY hz.1.1, hAA hz.1.2.2.1, hIcc hz.2⟩)
    (by fun_prop)
    (.inl fun z hz => ⟨(hF.strictMonoOn _ (hXX hz.2.1) _ (hYY hz.1) _ (hAA hz.2.2.1)).mono hIcc,
      hval _ hz.2.1 _ hz.1 _ hz.2.2.1 _ hz.2.2.2⟩)
  have hgs' : ∀ j ∈ Y', ∀ i ∈ X', ∀ a : Sᵒᵈ, OrderDual.ofDual a ∈ A' → ∀ y ∈ Y',
      g (j, i, a, y) ∈ Ioo lo hi ∧ F i j (OrderDual.ofDual a) (g (j, i, a, y)) = y ∧
        ∀ x ∈ Icc lo hi, F i j (OrderDual.ofDual a) x = y → x = g (j, i, a, y) :=
    fun j hj i hi a ha y hy => hgs (j, i, a, y) ⟨hj, hi, ha, hy⟩
  have hgX : ∀ j ∈ Y', ∀ i ∈ X', ∀ a : Sᵒᵈ, OrderDual.ofDual a ∈ A' → ∀ y ∈ Y',
      g (j, i, a, y) ∈ Ioo p q := fun j hj i hi a ha y hy =>
    hIcc (Ioo_subset_Icc_self (hgs' j hj i hi a ha y hy).1)
  refine ⟨X', Y', A', fun j i a y => g (j, i, a, y), hXX, hYY, hAA, ?_, fun i hi j hj a ha y hy =>
    ⟨hgX j hj i hi _ ha y hy, (hgs' j hj i hi _ ha y hy).2.1⟩⟩
  have hmono : ∀ j ∈ Y', ∀ i ∈ X', ∀ a : Sᵒᵈ, OrderDual.ofDual a ∈ A' →
      StrictMonoOn (F i j (OrderDual.ofDual a)) (Ioo p q) := fun j hj i hi a ha =>
    hF.strictMonoOn i (hXX hi) j (hYY hj) _ (hAA ha)
  -- the order of `y` and `j` is the order of the solution and `i`
  have hself : ∀ j ∈ Y', ∀ i ∈ X', ∀ a : Sᵒᵈ, OrderDual.ofDual a ∈ A' →
      F i j (OrderDual.ofDual a) i = j := fun j hj i hi a ha =>
    hF.apply_self i (hXX hi) j (hYY hj) _ (hAA ha)
  have hleft : ∀ j ∈ Y', ∀ i ∈ X', ∀ a : Sᵒᵈ, OrderDual.ofDual a ∈ A' → ∀ y ∈ Y',
      (j < y ↔ i < g (j, i, a, y)) ∧ (y < j ↔ g (j, i, a, y) < i) := by
    intro j hj i hi a ha y hy
    have h₁ := (hmono j hj i hi a ha).lt_iff_lt (hXX hi) (hgX j hj i hi a ha y hy)
    have h₂ := (hmono j hj i hi a ha).lt_iff_lt (hgX j hj i hi a ha y hy) (hXX hi)
    rw [(hgs' j hj i hi a ha y hy).2.1, hself j hj i hi a ha] at h₁ h₂
    exact ⟨h₁, h₂⟩
  exact
  { isInterval_source := hY'
    isInterval_target := hX'
    isInterval_slopes := by
      obtain ⟨r, s, hrs, rfl⟩ := hA'
      exact ⟨OrderDual.toDual s, OrderDual.toDual r, hrs, by
        ext a
        exact and_comm⟩
    definable := hg
    apply_self := fun j hj i hi a ha => ((hgs' j hj i hi a ha j hj).2.2 i
      (Ioo_subset_Icc_self (hXI hi)) (hself j hj i hi a ha)).symm
    apply_apply := fun j hj i hi a ha j' hj' hi' y hy => by
      refine ((hgs' j' hj' _ hi' a ha y hy).2.2 _
        (Ioo_subset_Icc_self (hgs' j hj i hi a ha y hy).1) ?_).symm
      have h := hF.apply_apply i (hXX hi) j (hYY hj) (OrderDual.ofDual a) (hAA ha) _ (hXX hi')
        (by rw [(hgs' j hj i hi a ha j' hj').2.1]; exact hYY hj') _ (hgX j hj i hi a ha y hy)
      rw [(hgs' j hj i hi a ha j' hj').2.1] at h
      exact h.trans (hgs' j hj i hi a ha y hy).2.1
    continuousOn := hgc
    strictMonoOn := fun j hj i hi a ha y hy y' hy' hlt => by
      refine ((hmono j hj i hi a ha).lt_iff_lt (hgX j hj i hi a ha y hy)
        (hgX j hj i hi a ha y' hy')).1 ?_
      rwa [(hgs' j hj i hi a ha y hy).2.1, (hgs' j hj i hi a ha y' hy').2.1]
    lt_of_lt := fun j hj i hi a ha a' ha' haa' y hy hlt => by
      have h := hF.lt_of_lt i (hXX hi) j (hYY hj) (OrderDual.ofDual a') (hAA ha')
        (OrderDual.ofDual a) (hAA ha) haa' _ (hgX j hj i hi a ha y hy)
        ((hleft j hj i hi a ha y hy).1.1 hlt)
      exact ((hmono j hj i hi a' ha').lt_iff_lt (hgX j hj i hi a ha y hy)
        (hgX j hj i hi a' ha' y hy)).1 (h.trans_eq ((hgs' j hj i hi a ha y hy).2.1.trans
          (hgs' j hj i hi a' ha' y hy).2.1.symm))
    gt_of_lt := fun j hj i hi a ha a' ha' haa' y hy hlt => by
      have h := hF.gt_of_lt i (hXX hi) j (hYY hj) (OrderDual.ofDual a') (hAA ha')
        (OrderDual.ofDual a) (hAA ha) haa' _ (hgX j hj i hi a' ha' y hy)
        ((hleft j hj i hi a' ha' y hy).2.1 hlt)
      exact ((hmono j hj i hi a ha).lt_iff_lt (hgX j hj i hi a' ha' y hy)
        (hgX j hj i hi a ha y hy)).1 (h.trans_eq ((hgs' j hj i hi a' ha' y hy).2.1.trans
          (hgs' j hj i hi a ha y hy).2.1.symm)) }

end IsNiceFamily

section TwoParameters

variable {G : S → M → M → M} [IsSort L M S] {A : Set S} {B X : Set M}

omit [Nonempty M] in
/-- Let `G a b x` be a definable function that is continuous on a box and strictly monotone in `b`.
Suppose that if two members of the family with `a < a'` have the same value at `x`, then to the
right of `x` the member that belongs to `a'` is larger. If `a < a'` and `G a b ≤ G a' b'` at a point
`x₀`, then `G a b < G a' b'` at all points on the right of `x₀`. So two members of the family cross
at most once. -/
theorem apply_lt_apply_of_two_parameters
    (hG : L.DefinableOver (univ : Set M) fun p : S × M × M => G p.1 p.2.1 p.2.2)
    (hB : IsInterval B) (hX : IsInterval X)
    (hcont : ContinuousOn (fun p : S × M × M => G p.1 p.2.1 p.2.2) (A ×ˢ B ×ˢ X))
    (hb : (∀ a ∈ A, ∀ x ∈ X, StrictMonoOn (fun b => G a b x) B) ∨
      ∀ a ∈ A, ∀ x ∈ X, StrictAntiOn (fun b => G a b x) B)
    (hlt : ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ b ∈ B, ∀ b' ∈ B, ∀ x ∈ X, G a b x = G a' b' x →
      ∀ᶠ t in 𝓝[>] x, G a b t < G a' b' t)
    {a a' : S} (ha : a ∈ A) (ha' : a' ∈ A) (haa' : a < a') {b b' : M} (hbB : b ∈ B) (hbB' : b' ∈ B)
    {x₀ t₀ : M} (hx₀ : x₀ ∈ X) (ht₀ : t₀ ∈ X) (hx : x₀ < t₀) (h : G a b x₀ ≤ G a' b' x₀) :
    G a b t₀ < G a' b' t₀ := by
  obtain ⟨x₁, hx₁, hx, h⟩ : ∃ x₁ ∈ X, x₁ < t₀ ∧ G a b x₁ < G a' b' x₁ := by
    rcases h.lt_or_eq with h | h
    · exact ⟨x₀, hx₀, hx, h⟩
    · obtain ⟨t, h₁, h₂⟩ := ((hlt a ha a' ha' haa' b hbB b' hbB' x₀ hx₀ h).and
        (Ioo_mem_nhdsGT hx)).exists
      obtain ⟨p, q, -, rfl⟩ := hX
      exact ⟨t, ⟨hx₀.1.trans h₂.1, h₂.2.trans ht₀.2⟩, h₂.2, h₁⟩
  have hdef : ∀ (a : S) (b : M), L.DefinableOver (univ : Set M) (G a b) := fun a b =>
    hG.comp (g := fun x : M => (a, b, x)) ((DefinableOver.const_sort a).prodMk
      ((DefinableOver.const_sort b).prodMk .id))
  have hsub : Icc x₁ t₀ ⊆ X := by
    obtain ⟨p, q, -, rfl⟩ := hX
    exact Icc_subset_Ioo hx₁.1 ht₀.2
  have hcx : ∀ {a b}, a ∈ A → b ∈ B → ContinuousOn (G a b) (Icc x₁ t₀) := fun {a b} ha hb =>
    hcont.comp (f := fun x : M => (a, b, x)) (by fun_prop) fun x hx => ⟨ha, hb, hsub hx⟩
  by_contra! hge
  -- change `b'` a little
  obtain ⟨c, hcB, hc₁, hc₂⟩ : ∃ c ∈ B, G a b x₁ < G a' c x₁ ∧ G a' c t₀ < G a' b' t₀ := by
    have h₁ : ContinuousAt (fun c => G a' c x₁) b' :=
      (hcont.comp (f := fun c : M => (a', c, x₁)) (by fun_prop)
        fun c hc => ⟨ha', hc, hx₁⟩).continuousAt (hB.mem_nhds hbB')
    have h₂ : ∀ᶠ c in 𝓝 b', c ∈ B ∧ G a b x₁ < G a' c x₁ :=
      Filter.Eventually.and (hB.mem_nhds hbB') (h₁.eventually (lt_mem_nhds h))
    rcases hb with hb | hb
    · obtain ⟨c, ⟨h₃, h₄⟩, h₅⟩ := ((h₂.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Iio b' ∈ 𝓝[<] b')).exists
      exact ⟨c, h₃, h₄, hb a' ha' t₀ ht₀ h₃ hbB' h₅⟩
    · obtain ⟨c, ⟨h₃, h₄⟩, h₅⟩ := ((h₂.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi b' ∈ 𝓝[>] b')).exists
      exact ⟨c, h₃, h₄, hb a' ha' t₀ ht₀ hbB' h₃ h₅⟩
  have hc₃ : G a' c t₀ < G a b t₀ := hc₂.trans_le hge
  -- the last point `t₁` with `G a b t₁ ≤ G a' c t₁`
  have hD : L.IsDefinableSetOver (univ : Set M) {t ∈ Icc x₁ t₀ | G a b t ≤ G a' c t} :=
    .and (.and (.le (.const_sort x₁) .id) (.le .id (.const_sort t₀))) (.le (hdef a b) (hdef a' c))
  have hx₁D : x₁ ∈ {t ∈ Icc x₁ t₀ | G a b t ≤ G a' c t} := ⟨⟨le_rfl, hx.le⟩, hc₁.le⟩
  obtain ⟨t₁, ht₁⟩ := exists_isLUB_of_definable₁ (isDefinableSetOver_iff_definable₁.1 hD)
    ⟨x₁, hx₁D⟩ ⟨t₀, fun t ht => ht.1.2⟩
  have ht₁D := (isClosed_Icc.isClosed_le (hcx ha hbB) (hcx ha' hcB)).isLUB_mem ht₁ ⟨x₁, hx₁D⟩
  have ht₁₀ : t₁ < t₀ := lt_of_le_of_ne ht₁D.1.2 fun h => (h ▸ ht₁D.2).not_gt hc₃
  have hright : ∀ t ∈ Ioo t₁ t₀, G a' c t < G a b t := fun t ht => not_le.1 fun h' =>
    (ht₁.1 ⟨⟨ht₁D.1.1.trans ht.1.le, ht.2.le⟩, h'⟩).not_gt ht.1
  -- the values at this point are equal
  have hlim : ∀ {a b}, a ∈ A → b ∈ B → Tendsto (G a b) (𝓝[>] t₁) (𝓝 (G a b t₁)) :=
    fun {a b} ha hb => by
      rw [← nhdsWithin_Ioo_eq_nhdsGT ht₁₀]
      exact (hcx ha hb t₁ ht₁D.1).mono fun x hx => ⟨ht₁D.1.1.trans hx.1.le, hx.2.le⟩
  have heq : G a b t₁ = G a' c t₁ := le_antisymm ht₁D.2
    (le_of_tendsto_of_tendsto (hlim ha' hcB) (hlim ha hbB)
      (mem_of_superset (Ioo_mem_nhdsGT ht₁₀) fun t ht => (hright t ht).le))
  obtain ⟨t, h₁, h₂⟩ := ((hlt a ha a' ha' haa' b hbB c hcB t₁ (hsub ht₁D.1) heq).and
    (Ioo_mem_nhdsGT ht₁₀)).exists
  exact h₁.not_gt (hright t h₂)

end TwoParameters

omit [Nonempty M] in
/-- **A nice family from a function with two parameters.** Let `G a b x` be a definable function
that is continuous on a box, strictly increasing in `x` and strictly monotone in `b`. Suppose that
if two members of the family with `a < a'` have the same value at `x`, then to the right of `x` the
member that belongs to `a'` is larger. Then the family is nice on smaller intervals: the slope is
`a`. -/
theorem exists_isNiceFamily_of_two_parameters {G : S → M → M → M}
    [OrderTopology S] [DenselyOrdered S] [NoMinOrder S] [NoMaxOrder S] [IsSort L M S]
    (hG : L.DefinableOver (univ : Set M) fun p : S × M × M => G p.1 p.2.1 p.2.2)
    {A : Set S} {B X : Set M} (hA : IsInterval A) (hB : IsInterval B) (hX : IsInterval X)
    (hcont : ContinuousOn (fun p : S × M × M => G p.1 p.2.1 p.2.2) (A ×ˢ B ×ˢ X))
    (hmono : ∀ a ∈ A, ∀ b ∈ B, StrictMonoOn (G a b) X)
    (hb : (∀ a ∈ A, ∀ x ∈ X, StrictMonoOn (fun b => G a b x) B) ∨
      ∀ a ∈ A, ∀ x ∈ X, StrictAntiOn (fun b => G a b x) B)
    (hlt : ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ b ∈ B, ∀ b' ∈ B, ∀ x ∈ X, G a b x = G a' b' x →
      ∀ᶠ t in 𝓝[>] x, G a b t < G a' b' t) :
    ∃ (X' Y' : Set M) (A' : Set S) (F : M → M → S → M → M), X' ⊆ X ∧ A' ⊆ A ∧
      Y' ⊆ {y | ∃ a ∈ A, ∃ b ∈ B, ∃ x ∈ X, G a b x = y} ∧ IsNiceFamily L X' Y' A' F := by
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  obtain ⟨b₀, hb₀⟩ := hB.nonempty
  obtain ⟨x₀, hx₀⟩ := hX.nonempty
  have hBn : ∀ u ∈ B, B ∈ 𝓝 u := fun u hu => hB.mem_nhds hu
  obtain ⟨lo, hi, hlo, hhi, hIcc⟩ : ∃ lo hi, lo < b₀ ∧ b₀ < hi ∧ Icc lo hi ⊆ B := by
    obtain ⟨p, q, hpq, rfl⟩ := hB
    obtain ⟨lo, hlo, hlo'⟩ := exists_between hb₀.1
    obtain ⟨hi, hhi, hhi'⟩ := exists_between hb₀.2
    exact ⟨lo, hi, hlo', hhi, Icc_subset_Ioo hlo hhi'⟩
  have hlohi : lo < hi := hlo.trans hhi
  have hloB : lo ∈ B := hIcc ⟨le_rfl, hlohi.le⟩
  have hhiB : hi ∈ B := hIcc ⟨hlohi.le, le_rfl⟩
  have hc : ∀ u ∈ B, ContinuousAt (fun z : M × M × S => G z.2.2 u z.1) (x₀, G a₀ b₀ x₀, a₀) :=
    fun u hu => ContinuousAt.comp (f := fun z : M × M × S => (z.2.2, u, z.1))
      (hcont.continuousAt (prod_mem_nhds (hA.mem_nhds ha₀) (prod_mem_nhds (hBn u hu)
        (hX.mem_nhds hx₀)))) (by fun_prop)
  have hs : ContinuousAt (fun z : M × M × S => z.2.1) (x₀, G a₀ b₀ x₀, a₀) := by fun_prop
  -- for points and slopes in small intervals, the parameter is found between `lo` and `hi`
  obtain ⟨X', Y', A', hX', hY', hA', hXX, hAA, hW⟩ : ∃ (X' Y' : Set M) (A' : Set S),
      IsInterval X' ∧ IsInterval Y' ∧ IsInterval A' ∧ X' ⊆ X ∧ A' ⊆ A ∧
        ((∀ z ∈ X' ×ˢ Y' ×ˢ A', StrictMonoOn (fun b => G z.2.2 b z.1) (Icc lo hi) ∧
          G z.2.2 lo z.1 < z.2.1 ∧ z.2.1 < G z.2.2 hi z.1) ∨
        ∀ z ∈ X' ×ˢ Y' ×ˢ A', StrictAntiOn (fun b => G z.2.2 b z.1) (Icc lo hi) ∧
          G z.2.2 hi z.1 < z.2.1 ∧ z.2.1 < G z.2.2 lo z.1) := by
    have hbox : ∀ V ∈ 𝓝 (x₀, G a₀ b₀ x₀, a₀), ∃ (X' Y' : Set M) (A' : Set S),
        IsInterval X' ∧ IsInterval Y' ∧ IsInterval A' ∧ X' ⊆ X ∧ A' ⊆ A ∧
          X' ×ˢ Y' ×ˢ A' ⊆ V := by
      intro V hV
      obtain ⟨U₁, hU₁, V₁, hV₁, hUV₁⟩ := mem_nhds_prod_iff.1 hV
      obtain ⟨U₂, hU₂, U₃, hU₃, hUV₂⟩ := mem_nhds_prod_iff.1 hV₁
      obtain ⟨X', hX', -, hXU⟩ := exists_isInterval_subset (inter_mem hU₁ (hX.mem_nhds hx₀))
      obtain ⟨Y', hY', -, hYU⟩ := exists_isInterval_subset hU₂
      obtain ⟨A', hA', -, hAU⟩ := exists_isInterval_subset (inter_mem hU₃ (hA.mem_nhds ha₀))
      exact ⟨X', Y', A', hX', hY', hA', fun x h => (hXU h).2, fun x h => (hAU h).2,
        fun z hz => hUV₁ (mk_mem_prod (hXU hz.1).1 (hUV₂ (mk_mem_prod (hYU hz.2.1)
          (hAU hz.2.2).1)))⟩
    rcases hb with hb | hb
    · obtain ⟨X', Y', A', hX', hY', hA', hXX, hAA, h⟩ := hbox _
        (((hc lo hloB).eventually_lt hs (hb a₀ ha₀ x₀ hx₀ hloB hb₀ hlo)).and
          (hs.eventually_lt (hc hi hhiB) (hb a₀ ha₀ x₀ hx₀ hb₀ hhiB hhi)))
      exact ⟨X', Y', A', hX', hY', hA', hXX, hAA, .inl fun z hz =>
        ⟨(hb _ (hAA hz.2.2) _ (hXX hz.1)).mono hIcc, h hz⟩⟩
    · obtain ⟨X', Y', A', hX', hY', hA', hXX, hAA, h⟩ := hbox _
        (((hc hi hhiB).eventually_lt hs (hb a₀ ha₀ x₀ hx₀ hb₀ hhiB hhi)).and
          (hs.eventually_lt (hc lo hloB) (hb a₀ ha₀ x₀ hx₀ hloB hb₀ hlo)))
      exact ⟨X', Y', A', hX', hY', hA', hXX, hAA, .inr fun z hz =>
        ⟨(hb _ (hAA hz.2.2) _ (hXX hz.1)).mono hIcc, h hz⟩⟩
  -- the parameter `β (i, j, a)` such that the function takes the value `j` at `i`
  obtain ⟨β, hβ, hβc, hβs⟩ := exists_solution (L := L) (M := M) (P := M × M × S)
    (f := fun z b => G z.2.2 b z.1) (y := fun z => z.2.1)
    (hG.comp (g := fun z : (M × M × S) × M => (z.1.2.2, z.2, z.1.1))
      ((DefinableOver.snd.comp (.comp .snd .fst)).prodMk (.prodMk .snd (.comp .fst .fst))))
    (.comp .fst .snd) (W := X' ×ˢ Y' ×ˢ A') hlohi
    (hcont.comp (f := fun z : (M × M × S) × M => (z.1.2.2, z.2, z.1.1)) (by fun_prop)
      fun z hz => ⟨hAA hz.1.2.2, hIcc hz.2, hXX hz.1.1⟩) (by fun_prop) hW
  have hβB : ∀ z ∈ X' ×ˢ Y' ×ˢ A', β z ∈ B := fun z hz =>
    hIcc (Ioo_subset_Icc_self (hβs z hz).1)
  have hself : ∀ i ∈ X', ∀ j ∈ Y', ∀ a ∈ A', G a (β (i, j, a)) i = j := fun i hi j hj a ha =>
    (hβs (i, j, a) ⟨hi, hj, ha⟩).2.1
  -- two functions with different slopes cross at most once
  have hcross : ∀ i ∈ X', ∀ j ∈ Y', ∀ a ∈ A', ∀ a' ∈ A', a < a' → ∀ x ∈ X', ∀ x' ∈ X', x < x' →
      G a (β (i, j, a)) x ≤ G a' (β (i, j, a')) x →
        G a (β (i, j, a)) x' < G a' (β (i, j, a')) x' :=
    fun i hi j hj a ha a' ha' haa' x hx x' hx' hxx' h =>
      apply_lt_apply_of_two_parameters hG hB hX hcont hb hlt (hAA ha) (hAA ha') haa'
        (hβB _ ⟨hi, hj, ha⟩) (hβB _ ⟨hi, hj, ha'⟩) (hXX hx) (hXX hx') hxx' h
  refine ⟨X', Y', A', fun i j a x => G a (β (i, j, a)) x, hXX, hAA, fun j hj => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hX'.nonempty
    obtain ⟨a, ha⟩ := hA'.nonempty
    exact ⟨a, hAA ha, _, hβB (i, j, a) ⟨hi, hj, ha⟩, i, hXX hi, hself i hi j hj a ha⟩
  exact
  { isInterval_source := hX'
    isInterval_target := hY'
    isInterval_slopes := hA'
    definable := hG.comp
      (g := fun p : M × M × S × M => (p.2.2.1, β (p.1, p.2.1, p.2.2.1), p.2.2.2))
      ((DefinableOver.fst.comp (.comp .snd .snd)).prodMk ((hβ.comp (.prodMk .fst (.prodMk
        (.comp .fst .snd) (.comp .fst (.comp .snd .snd))))).prodMk (.comp .snd (.comp .snd .snd))))
    apply_self := hself
    apply_apply := fun i hi j hj a ha i' hi' hj' x _ => by
      have h := (hβs (i', _, a) ⟨hi', hj', ha⟩).2.2 (β (i, j, a))
        (Ioo_subset_Icc_self (hβs (i, j, a) ⟨hi, hj, ha⟩).1) rfl
      exact congrArg (fun b => G a b x) h.symm
    continuousOn := by
      refine hcont.comp
        (f := fun p : M × M × S × M => (p.2.2.1, β (p.1, p.2.1, p.2.2.1), p.2.2.2)) ?_
        fun p hp => ⟨hAA hp.2.2.1, hβB _ ⟨hp.1, hp.2.1, hp.2.2.1⟩, hXX hp.2.2.2⟩
      have h : ContinuousOn (fun p : M × M × S × M => β (p.1, p.2.1, p.2.2.1))
          (X' ×ˢ Y' ×ˢ A' ×ˢ X') :=
        hβc.comp (f := fun p : M × M × S × M => (p.1, p.2.1, p.2.2.1)) (by fun_prop)
          fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩
      exact ContinuousOn.prodMk (by fun_prop) (h.prodMk (by fun_prop))
    strictMonoOn := fun i hi j hj a ha =>
      (hmono a (hAA ha) _ (hβB (i, j, a) ⟨hi, hj, ha⟩)).mono hXX
    lt_of_lt := fun i hi j hj a ha a' ha' haa' x hx hix =>
      hcross i hi j hj a ha a' ha' haa' i hi x hx hix
        ((hself i hi j hj a ha).trans (hself i hi j hj a' ha').symm).le
    gt_of_lt := fun i hi j hj a ha a' ha' haa' x hx hxi => not_le.1 fun h =>
      (hcross i hi j hj a ha a' ha' haa' x hx i hi hxi h).ne
        ((hself i hi j hj a ha).trans (hself i hi j hj a' ha').symm) }

end P0109.General
