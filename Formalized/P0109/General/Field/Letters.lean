module

public import Formalized.P0109.General.Field.Crossing
import Formalized.P0109.General.Field.Lines

/-!
# Small changes of the slopes

Let `F` be a nice family on `X × Y` and `G` a nice family on `Y × Z`. After the intervals have been
made smaller, every change of the slope in one of the families outweighs all sufficiently small
changes of the slope in the other one (`IsGoodPair`, `exists_isGoodPair`). So the lines of `F`
through a point are a family of letters (`IsLetterFamily`) in the group of germs; see the file
`OfNiceFamily`.

If the statement fails for the changes of the slope of `G`, then there are smaller intervals on
which every change of the slope of `F` outweighs all changes of the slope of `G`. This is impossible
by `IsNiceFamily.exists_not_lt_left`. In the same way we use `IsNiceFamily.exists_not_lt_right` for
the changes of the slope of `F`. The step from single slopes to intervals of slopes is
`exists_small_change`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [TopologicalSpace M]
  {S : Type w} [LinearOrder S] {T : Type w} [LinearOrder T]

/-- Every change of the slope in one of the families `F` and `G` outweighs all sufficiently small
changes of the slope in the other family. We compare compositions of a line of `F` through `(i, j)`
with a line of `G` through `(j, k)` to the right of `i`. -/
structure IsGoodPair (X Y Z : Set M) (A : Set S) (C : Set T) (F : M → M → S → M → M)
    (G : M → M → T → M → M) : Prop where
  exists_gt_left : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, ∀ a ∈ A, ∀ c ∈ C, ∀ c' ∈ C, c < c' →
    ∃ a' ∈ A, a < a' ∧ ∀ᶠ x in 𝓝[>] i, G j k c (F i j a' x) ≤ G j k c' (F i j a x)
  exists_lt_left : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, ∀ a ∈ A, ∀ c ∈ C, ∀ c' ∈ C, c < c' →
    ∃ a' ∈ A, a' < a ∧ ∀ᶠ x in 𝓝[>] i, G j k c (F i j a x) ≤ G j k c' (F i j a' x)
  exists_gt_right : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, ∀ c ∈ C, ∀ a ∈ A, ∀ a' ∈ A, a < a' →
    ∃ c' ∈ C, c < c' ∧ ∀ᶠ x in 𝓝[>] i, G j k c' (F i j a x) ≤ G j k c (F i j a' x)
  exists_lt_right : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, ∀ c ∈ C, ∀ a ∈ A, ∀ a' ∈ A, a < a' →
    ∃ c' ∈ C, c' < c ∧ ∀ᶠ x in 𝓝[>] i, G j k c (F i j a x) ≤ G j k c' (F i j a' x)

variable [L.Structure M] [OrderTopology M] [TopologicalSpace S] [PlotSpace L M S]
  [TopologicalSpace T] [PlotSpace L M T]
  {X Y Z : Set M} {A : Set S} {C : Set T} {F : M → M → S → M → M} {G : M → M → T → M → M}

/-- A composition of two lines becomes larger to the right of the given point if the slopes
become larger. -/
theorem IsNiceFamily.eventually_comp_le (hF : IsNiceFamily L X Y A F) (hG : IsNiceFamily L Y Z C G)
    {i j k : M} (hi : i ∈ X) (hj : j ∈ Y) (hk : k ∈ Z) {a a' : S} (ha : a ∈ A) (ha' : a' ∈ A)
    (haa' : a ≤ a') {c c' : T} (hc : c ∈ C) (hc' : c' ∈ C) (hcc' : c ≤ c') :
    ∀ᶠ x in 𝓝[>] i, G j k c (F i j a x) ≤ G j k c' (F i j a' x) := by
  have hY : ∀ᶠ y in 𝓝[>] j, y ∈ Y ∧ j < y :=
    .and (mem_nhdsWithin_of_mem_nhds (hF.isInterval_target.mem_nhds hj)) self_mem_nhdsWithin
  filter_upwards [(hF.tendsto_line hi hj ha).eventually hY,
    (hF.tendsto_line hi hj ha').eventually hY,
    mem_nhdsWithin_of_mem_nhds (hF.isInterval_source.mem_nhds hi), self_mem_nhdsWithin]
    with x h₁ h₂ hx hix
  have h₃ : F i j a x ≤ F i j a' x := by
    obtain rfl | h := haa'.eq_or_lt
    · exact le_rfl
    · exact (hF.lt_of_lt i hi j hj a ha a' ha' h x hx hix).le
  refine ((hG.strictMonoOn j hj k hk c hc).monotoneOn h₁.1 h₂.1 h₃).trans ?_
  obtain rfl | h := hcc'.eq_or_lt
  · exact le_rfl
  · exact (hG.lt_of_lt j hj k hk c hc c' hc' h _ h₂.1 h₂.2).le

variable [DenselyOrdered S] [DenselyOrdered T]

/-- For the four properties of a good pair on small intervals it is enough that the new slopes lie
in the large intervals, because a new slope can be moved towards the old one. -/
theorem IsNiceFamily.isGoodPair_of_subset (hF : IsNiceFamily L X Y A F)
    (hG : IsNiceFamily L Y Z C G) {X' Y' Z' : Set M} {A' : Set S} {C' : Set T} (hX : X' ⊆ X)
    (hY : Y' ⊆ Y) (hZ : Z' ⊆ Z) (hA : A' ⊆ A) (hA' : IsInterval A') (hC : C' ⊆ C)
    (hC' : IsInterval C')
    (h₁ : ∀ i ∈ X', ∀ j ∈ Y', ∀ k ∈ Z', ∀ a ∈ A', ∀ c ∈ C', ∀ c' ∈ C', c < c' →
      (∃ a' ∈ A, a < a' ∧ ∀ᶠ x in 𝓝[>] i, G j k c (F i j a' x) ≤ G j k c' (F i j a x)) ∧
        ∃ a' ∈ A, a' < a ∧ ∀ᶠ x in 𝓝[>] i, G j k c (F i j a x) ≤ G j k c' (F i j a' x))
    (h₂ : ∀ i ∈ X', ∀ j ∈ Y', ∀ k ∈ Z', ∀ c ∈ C', ∀ a ∈ A', ∀ a' ∈ A', a < a' →
      (∃ c' ∈ C, c < c' ∧ ∀ᶠ x in 𝓝[>] i, G j k c' (F i j a x) ≤ G j k c (F i j a' x)) ∧
        ∃ c' ∈ C, c' < c ∧ ∀ᶠ x in 𝓝[>] i, G j k c (F i j a x) ≤ G j k c' (F i j a' x)) :
    IsGoodPair X' Y' Z' A' C' F G where
  exists_gt_left i hi j hj k hk a ha c hc c' hc' hcc' := by
    obtain ⟨a', ha', haa', h⟩ := (h₁ i hi j hj k hk a ha c hc c' hc' hcc').1
    obtain ⟨b, hb, hab, hba⟩ := hA'.exists_gt ha haa'
    refine ⟨b, hb, hab, ((hF.eventually_comp_le hG (hX hi) (hY hj) (hZ hk) (hA hb) ha' hba (hC hc)
      (hC hc) le_rfl).and h).mono fun _ h => h.1.trans h.2⟩
  exists_lt_left i hi j hj k hk a ha c hc c' hc' hcc' := by
    obtain ⟨a', ha', haa', h⟩ := (h₁ i hi j hj k hk a ha c hc c' hc' hcc').2
    obtain ⟨b, hb, hba, hab⟩ := hA'.exists_lt ha haa'
    refine ⟨b, hb, hba, (h.and (hF.eventually_comp_le hG (hX hi) (hY hj) (hZ hk) ha' (hA hb) hab
      (hC hc') (hC hc') le_rfl)).mono fun _ h => h.1.trans h.2⟩
  exists_gt_right i hi j hj k hk c hc a ha a' ha' haa' := by
    obtain ⟨c', hc', hcc', h⟩ := (h₂ i hi j hj k hk c hc a ha a' ha' haa').1
    obtain ⟨d, hd, hcd, hdc⟩ := hC'.exists_gt hc hcc'
    refine ⟨d, hd, hcd, ((hF.eventually_comp_le hG (hX hi) (hY hj) (hZ hk) (hA ha) (hA ha) le_rfl
      (hC hd) hc' hdc).and h).mono fun _ h => h.1.trans h.2⟩
  exists_lt_right i hi j hj k hk c hc a ha a' ha' haa' := by
    obtain ⟨c', hc', hcc', h⟩ := (h₂ i hi j hj k hk c hc a ha a' ha' haa').2
    obtain ⟨d, hd, hdc, hcd⟩ := hC'.exists_lt hc hcc'
    refine ⟨d, hd, hdc, (h.and (hF.eventually_comp_le hG (hX hi) (hY hj) (hZ hk) (hA ha') (hA ha')
      le_rfl hc' (hC hd) hcd)).mono fun _ h => h.1.trans h.2⟩

/-- The property is inherited by smaller intervals. -/
theorem IsGoodPair.mono (hF : IsNiceFamily L X Y A F) (hG : IsNiceFamily L Y Z C G)
    (h : IsGoodPair X Y Z A C F G) {X' Y' Z' : Set M} {A' : Set S} {C' : Set T} (hX : X' ⊆ X)
    (hY : Y' ⊆ Y) (hZ : Z' ⊆ Z) (hA : A' ⊆ A) (hA' : IsInterval A') (hC : C' ⊆ C)
    (hC' : IsInterval C') : IsGoodPair X' Y' Z' A' C' F G :=
  hF.isGoodPair_of_subset hG hX hY hZ hA hA' hC hC'
    (fun i hi j hj k hk a ha c hc c' hc' hcc' =>
      ⟨h.exists_gt_left i (hX hi) j (hY hj) k (hZ hk) a (hA ha) c (hC hc) c' (hC hc') hcc',
        h.exists_lt_left i (hX hi) j (hY hj) k (hZ hk) a (hA ha) c (hC hc) c' (hC hc') hcc'⟩)
    fun i hi j hj k hk c hc a ha a' ha' haa' =>
      ⟨h.exists_gt_right i (hX hi) j (hY hj) k (hZ hk) c (hC hc) a (hA ha) a' (hA ha') haa',
        h.exists_lt_right i (hX hi) j (hY hj) k (hZ hk) c (hC hc) a (hA ha) a' (hA ha') haa'⟩

variable [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered] [L.OrderedStructure M]
  [L.IsOMinimal M] [OrderTopology S] [NoMinOrder S] [NoMaxOrder S] [IsSort L M S] [IsLine L M S]
  [OrderTopology T] [NoMinOrder T] [NoMaxOrder T] [IsSort L M T] [IsLine L M T]

/-- **Small changes of the slopes.** -/
theorem exists_isGoodPair (hF : IsNiceFamily L X Y A F) (hG : IsNiceFamily L Y Z C G) :
    ∃ (X' Y' Z' : Set M) (A' : Set S) (C' : Set T), IsInterval X' ∧ X' ⊆ X ∧ IsInterval Y' ∧
      Y' ⊆ Y ∧ IsInterval Z' ∧ Z' ⊆ Z ∧ IsInterval A' ∧ A' ⊆ A ∧ IsInterval C' ∧ C' ⊆ C ∧
      IsGoodPair X' Y' Z' A' C' F G := by
  obtain ⟨p₀, q₀, h₀, hX⟩ := hF.isInterval_source
  obtain ⟨p₁, q₁, h₁, hY⟩ := hF.isInterval_target
  obtain ⟨p₂, q₂, h₂, hZ⟩ := hG.isInterval_target
  -- The relation "the composition with the slopes `s`, `t` has a smaller slope than the composition
  -- with the slopes `s'`, `t'`" at the points `x = (i, j, k)`.
  let D : (Fin 3 → M) → S → T → S → T → Prop := fun x s t s' t' =>
    ∀ᶠ u in 𝓝[>] (x 0), G (x 1) (x 2) t (F (x 0) (x 1) s u) < G (x 1) (x 2) t' (F (x 0) (x 1) s' u)
  have hdef : ∀ {V : Type w} [PlotSpace L M V] {i j k x : V → M} {a : V → S} {c : V → T},
      L.DefinableOver (univ : Set M) i → L.DefinableOver (univ : Set M) j →
      L.DefinableOver (univ : Set M) k → L.DefinableOver (univ : Set M) x →
      L.DefinableOver (univ : Set M) a → L.DefinableOver (univ : Set M) c →
      L.DefinableOver (univ : Set M) fun v => G (j v) (k v) (c v) (F (i v) (j v) (a v) (x v)) :=
    fun hi hj hk hx ha hc => hG.definable.comp (hj.prodMk (hk.prodMk (hc.prodMk
      (hF.definable.comp (hi.prodMk (hj.prodMk (ha.prodMk hx)))))))
  have hD : L.DefinableOver (univ : Set M) fun p : (Fin 3 → M) × (S × T) × S × T =>
      D p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 :=
    definableOver_eventually_nhdsGT (c := fun p : (Fin 3 → M) × (S × T) × S × T => p.1 0)
      (by fun_prop) (.lt (hdef (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop)) (hdef (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop)))
  have hnot {x : Fin 3 → M} {s s' : S} {t t' : T} (h : ¬ D x s t s' t') : ∀ᶠ u in 𝓝[>] (x 0),
      G (x 1) (x 2) t' (F (x 0) (x 1) s' u) ≤ G (x 1) (x 2) t (F (x 0) (x 1) s u) :=
    (eventually_le_or_lt (hdef (.const_sort _) (.const_sort _) (.const_sort _) .id (.const_sort _)
      (.const_sort _)) (hdef (.const_sort _) (.const_sort _) (.const_sort _) .id (.const_sort _)
        (.const_sort _)) (x 0)).resolve_right h
  have hbox {x : Fin 3 → M} (hx : x ∈ box ![p₀, p₁, p₂] ![q₀, q₁, q₂]) :
      x 0 ∈ X ∧ x 1 ∈ Y ∧ x 2 ∈ Z := ⟨hX ▸ hx 0, hY ▸ hx 1, hZ ▸ hx 2⟩
  have hmono {x : Fin 3 → M} (hx : x ∈ box ![p₀, p₁, p₂] ![q₀, q₁, q₂]) {s s' r r' : S}
      (hs : s ∈ A) (hr : r ∈ A) (hrs : r ≤ s) (hs' : s' ∈ A) (hr' : r' ∈ A) (hrs' : s' ≤ r')
      {t t' v v' : T} (ht : t ∈ C) (hv : v ∈ C) (hvt : v ≤ t) (ht' : t' ∈ C) (hv' : v' ∈ C)
      (hvt' : t' ≤ v') (h : D x s t s' t') : D x r v r' v' := by
    obtain ⟨hi, hj, hk⟩ := hbox hx
    filter_upwards [h, hF.eventually_comp_le hG hi hj hk hr hs hrs hv ht hvt,
      hF.eventually_comp_le hG hi hj hk hs' hr' hrs' ht' hv' hvt'] with u h₁ h₂ h₃
    exact h₂.trans_lt (h₁.trans_le h₃)
  -- The sides of a smaller box are intervals in `X`, `Y` and `Z`.
  have hint {a b : Fin 3 → M} (h : IsSubbox ![p₀, p₁, p₂] ![q₀, q₁, q₂] a b) (l : Fin 3) :
      IsInterval (Ioo (a l) (b l)) := ⟨_, _, h.lt l, rfl⟩
  have hside {a b : Fin 3 → M} (h : IsSubbox ![p₀, p₁, p₂] ![q₀, q₁, q₂] a b) :
      Ioo (a 0) (b 0) ⊆ X ∧ Ioo (a 1) (b 1) ⊆ Y ∧ Ioo (a 2) (b 2) ⊆ Z :=
    ⟨hX ▸ h.Ioo_subset 0, hY ▸ h.Ioo_subset 1, hZ ▸ h.Ioo_subset 2⟩
  have hF' {a b : Fin 3 → M} (h : IsSubbox ![p₀, p₁, p₂] ![q₀, q₁, q₂] a b) {A' : Set S}
      (hA' : IsInterval A') (hAA : A' ⊆ A) :
      IsNiceFamily L (Ioo (a 0) (b 0)) (Ioo (a 1) (b 1)) A' F :=
    hF.mono (hint h 0) (hside h).1 (hint h 1) (hside h).2.1 hA' hAA
  have hG' {a b : Fin 3 → M} (h : IsSubbox ![p₀, p₁, p₂] ![q₀, q₁, q₂] a b) {C' : Set T}
      (hC' : IsInterval C') (hCC : C' ⊆ C) :
      IsNiceFamily L (Ioo (a 1) (b 1)) (Ioo (a 2) (b 2)) C' G :=
    hG.mono (hint h 1) (hside h).2.1 (hint h 2) (hside h).2.2 hC' hCC
  -- First we make the box and the interval `A` smaller, then the box and the interval `C`.
  obtain ⟨a₁, b₁, A₁, hsub₁, hA₁, hAA₁, h₃⟩ := exists_small_change hD
    (a := ![p₀, p₁, p₂]) (b := ![q₀, q₁, q₂]) (by simp [Fin.forall_fin_succ, h₀, h₁, h₂])
    hF.isInterval_slopes hG.isInterval_slopes
    (fun x hx s hs s' hs' t ht r hr hrt t' ht' r' hr' htr h =>
      hmono hx hs hs le_rfl hs' hs' le_rfl ht hr hrt ht' hr' htr h)
    fun a b A' C' hsub hA' hAA hC' hCC h =>
      (hF' hsub hA' hAA).exists_not_lt_left (hG' hsub hC' hCC)
        fun i hi j hj k hk a ha a' ha' haa' c hc c' hc' =>
          h _ (vec_mem_box hi hj hk) a ha a' ha' haa' c hc c' hc'
  obtain ⟨a₂, b₂, C₂, hsub₂, hC₂, hCC₂, h₄⟩ := exists_small_change
    (D := fun x t s t' s' => D x s t s' t')
    (hD.comp (g := fun p : (Fin 3 → M) × (T × S) × T × S =>
      (p.1, (p.2.1.2, p.2.1.1), p.2.2.2, p.2.2.1)) (by fun_prop)) hsub₁.lt
    hG.isInterval_slopes hF.isInterval_slopes
    (fun x hx t ht t' ht' s hs r hr hrs s' hs' r' hr' hsr h =>
      hmono (hsub₁.subset hx) hs hr hrs hs' hr' hsr ht ht le_rfl ht' ht' le_rfl h)
    fun a b C' A' hsub hC' hCC hA' hAA h =>
      (hF' (hsub₁.trans hsub) hA' hAA).exists_not_lt_right (hG' (hsub₁.trans hsub) hC' hCC)
        fun i hi j hj k hk a ha a' ha' c hc c' hc' hcc' =>
          h _ (vec_mem_box hi hj hk) c hc c' hc' hcc' a ha a' ha'
  have hsub := hsub₁.trans hsub₂
  obtain ⟨hXX, hYY, hZZ⟩ := hside hsub
  refine ⟨_, _, _, A₁, C₂, hint hsub 0, hXX, hint hsub 1, hYY, hint hsub 2, hZZ, hA₁, hAA₁, hC₂,
    hCC₂, hF.isGoodPair_of_subset hG hXX hYY hZZ hAA₁ hA₁ hCC₂ hC₂
      (fun i hi j hj k hk a ha c hc c' hc' hcc' => ?_)
      fun i hi j hj k hk c hc a ha a' ha' haa' => ?_⟩
  · obtain ⟨⟨s, hs, has, h⟩, s', hs', has', h'⟩ := h₃ _ (hsub₂.subset (vec_mem_box hi hj hk)) a ha
      c (hCC₂ hc) c' (hCC₂ hc') hcc'
    exact ⟨⟨s, hs, has, hnot h⟩, s', hs', has', hnot h'⟩
  · obtain ⟨⟨t, ht, hct, h⟩, t', ht', hct', h'⟩ := h₄ _ (vec_mem_box hi hj hk) c hc
      a (hAA₁ ha) a' (hAA₁ ha') haa'
    exact ⟨⟨t, ht, hct, hnot h⟩, t', ht', hct', hnot h'⟩

end P0109.General
