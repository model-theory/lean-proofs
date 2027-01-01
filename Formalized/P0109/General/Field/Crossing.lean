module

public import Formalized.P0109.General.Field.NiceFamily
import Formalized.P0109.General.Field.IntervalLemmas

/-!
# Compositions of lines from two nice families

Let `F` be a nice family on `X × Y` and `G` a nice family on `Y × Z`. We compose a line through
`(i, j)` of the first family with a line through `(j, k)` of the second one. Let `a < a'` be slopes
for the first line. We show that the change from `a` to `a'` cannot always outweigh every change of
the slope of the second line (`IsNiceFamily.exists_not_lt_left`), and vice versa
(`IsNiceFamily.exists_not_lt_right`).

In differential calculus, this is clear, because the slope of the composition is the product of the
slopes. Here we have no derivatives. The idea of the proof is that two curves that cross each other
still cross after a small change of one of them.

In more detail: we fix the slopes `a` and `c` of the two lines. After shrinking the intervals, the
slope of the composition is a monotone function of the middle point `j`
(`IsNiceFamily.exists_monotone_middle`). Let `H` be the composition of two lines with these slopes.
We decrease the slope of the second line; the new curve crosses `H` from above at some point. If we
now increase the slope of the first line a little, the curves still cross from above at some point
`t`. But at this point the first line has a larger slope, and the middle point has moved in the
direction in which the slope of the composition does not decrease. So the new curve is above `H` to
the right of `t`, a contradiction (`IsNiceFamily.false_of_crossing`).

In the file `Letters` we conclude that every change of one of the slopes outweighs all sufficiently
small changes of the other one.

This is Lemma 5.2 of Y. Peterzil and S. Starchenko, *A trichotomy theorem for o-minimal structures*,
Proc. London Math. Soc. (3) 77 (1998), 481–523.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

namespace IsNiceFamily

section Line

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [L.Structure M] [TopologicalSpace M]
  {S : Type w} [LinearOrder S] [TopologicalSpace S] [PlotSpace L M S]
  {T : Type w} [LinearOrder T] [TopologicalSpace T] [PlotSpace L M T]
  {X Y Z : Set M} {A : Set S} {C : Set T} {F : M → M → S → M → M} {G : M → M → T → M → M}

variable [OrderTopology M]

/-- We assume that the slope of the first line always dominates the slope of the second line. Let
two compositions of lines have the same value `k'` at `i'`, and let the first line of the second
composition have the larger slope `a'`. The middle points `F i j a i'` and `F i j a' i'` are
different in general. If the slope of the composition does not decrease when we pass from the first
middle point to the second one, then the second composition is larger to the right of `i'`. -/
theorem eventually_lt_of_apply_eq (hF : IsNiceFamily L X Y A F) (hG : IsNiceFamily L Y Z C G)
    (hdom : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ c ∈ C, ∀ c' ∈ C,
      ∀ᶠ x in 𝓝[>] i, G j k c (F i j a x) < G j k c' (F i j a' x))
    {i i' j j' k k' : M} {a a' : S} {c c' : T} (hi : i ∈ X) (hi' : i' ∈ X) (hj : j ∈ Y)
    (hj' : j' ∈ Y) (hk : k ∈ Z) (hk' : k' ∈ Z) (ha : a ∈ A) (ha' : a' ∈ A) (haa' : a < a')
    (hc : c ∈ C) (hc' : c' ∈ C) (hY : F i j a i' ∈ Y) (hY' : F i j a' i' ∈ Y)
    (hZ : G j' k c (F i j a i') = k') (hZ' : G j' k c' (F i j a' i') = k')
    (hle : ∀ᶠ x in 𝓝[>] i', G (F i j a i') k' c (F i' (F i j a i') a x) ≤
      G (F i j a' i') k' c (F i' (F i j a' i') a x)) :
    ∀ᶠ x in 𝓝[>] i', G j' k c (F i j a x) < G j' k c' (F i j a' x) := by
  have hX := hF.isInterval_source.mem_nhds hi'
  have h₁ := (hF.continuousAt_line hi hj ha hi').eventually (hF.isInterval_target.mem_nhds hY)
  have h₂ := (hF.continuousAt_line hi hj ha' hi').eventually (hF.isInterval_target.mem_nhds hY')
  filter_upwards [mem_nhdsWithin_of_mem_nhds hX, mem_nhdsWithin_of_mem_nhds h₁,
    mem_nhdsWithin_of_mem_nhds h₂, hle,
    hdom i' hi' _ hY' k' hk' a ha a' ha' haa' c hc c' hc'] with x hx hy hy' h₃ h₄
  have h₅ : G (F i j a i') k' c (F i' (F i j a i') a x) = G j' k c (F i j a x) := by
    rw [hF.apply_apply i hi j hj a ha i' hi' hY x hx, ← hZ]
    exact hG.apply_apply j' hj' k hk c hc _ hY (hZ ▸ hk') _ hy
  have h₆ : G (F i j a' i') k' c' (F i' (F i j a' i') a' x) = G j' k c' (F i j a' x) := by
    rw [hF.apply_apply i hi j hj a' ha' i' hi' hY' x hx, ← hZ']
    exact hG.apply_apply j' hj' k hk c' hc' _ hY' (hZ' ▸ hk') _ hy'
  rw [← h₅, ← h₆]
  exact h₃.trans_lt h₄

end Line

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  [TopologicalSpace M] [OrderTopology M]
  {S : Type w} [LinearOrder S] [TopologicalSpace S] [OrderTopology S] [DenselyOrdered S]
  [NoMinOrder S] [NoMaxOrder S] [PlotSpace L M S] [IsSort L M S]
  {T : Type w} [LinearOrder T] [TopologicalSpace T] [OrderTopology T] [DenselyOrdered T]
  [NoMinOrder T] [NoMaxOrder T] [PlotSpace L M T] [IsSort L M T]
  {X Y Z : Set M} {A : Set S} {C : Set T} {F : M → M → S → M → M} {G : M → M → T → M → M}

omit [NoMinOrder M] [NoMinOrder S] [OrderTopology T] [DenselyOrdered T]
  [NoMinOrder T] [NoMaxOrder T] in
/-- We assume that the slope of the first line always dominates the slope of the second line. Let
`H` be a composition of lines with the slopes `a` and `c`. A composition with the slopes `a'` and
`c'` cannot cross `H` from above between `p` and `q` for all `a' > a` close to `a`, if the slope of
the composition does not decrease when the middle point moves from the line with the slope `a` to
the line with the slope `a'`. -/
theorem false_of_crossing (hF : IsNiceFamily L X Y A F) (hG : IsNiceFamily L Y Z C G)
    (hdom : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ c ∈ C, ∀ c' ∈ C,
      ∀ᶠ x in 𝓝[>] i, G j k c (F i j a x) < G j k c' (F i j a' x))
    {i j j' k p q : M} {a : S} {c c' : T} (hi : i ∈ X) (hj : j ∈ Y) (hj' : j' ∈ Y) (hk : k ∈ Z)
    (ha : a ∈ A) (hc : c ∈ C) (hc' : c' ∈ C) (hpq : p ≤ q) (hX : Icc p q ⊆ X)
    (hY : ∀ x ∈ Icc p q, F i j a x ∈ Y) (hZ : ∀ x ∈ Icc p q, G j' k c (F i j a x) ∈ Z)
    (hp : ∀ᶠ a' in 𝓝[>] a, F i j a' p ∈ Y ∧ G j' k c (F i j a p) < G j' k c' (F i j a' p))
    (hq : ∀ᶠ a' in 𝓝[>] a, F i j a' q ∈ Y ∧ G j' k c' (F i j a' q) < G j' k c (F i j a q))
    (hle : ∀ i' ∈ Icc p q, ∀ a' ∈ A, a < a' → F i j a' i' ∈ Y → ∀ k' ∈ Z,
      ∀ᶠ x in 𝓝[>] i', G (F i j a i') k' c (F i' (F i j a i') a x) ≤
        G (F i j a' i') k' c (F i' (F i j a' i') a x)) : False := by
  obtain ⟨a', ⟨⟨hpY, hp⟩, hqY, hq⟩, haa', ha'⟩ := ((hp.and hq).and (eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (hF.isInterval_slopes.mem_nhds ha)))).exists
  have hY' : ∀ x ∈ Icc p q, F i j a' x ∈ Y := fun x hx => by
    have hmono := (hF.strictMonoOn i hi j hj a' ha').monotoneOn
    obtain ⟨y, z, -, rfl⟩ := hF.isInterval_target
    exact ⟨hpY.1.trans_le (hmono (hX (left_mem_Icc.2 hpq)) (hX hx) hx.1),
      (hmono (hX hx) (hX (right_mem_Icc.2 hpq)) hx.2).trans_lt hqY.2⟩
  have hdef : ∀ (a : S) (c : T), L.DefinableOver (univ : Set M) fun x => G j' k c (F i j a x) :=
    fun a c => hG.definable.comp (g := fun x => (j', k, c, F i j a x)) (.prodMk (.const_sort _)
      (.prodMk (.const_sort _) (.prodMk (.const_sort _) (hF.definable.comp
        (g := fun x => (i, j, a, x)) (.prodMk (.const_sort _) (.prodMk (.const_sort _)
          (.prodMk (.const_sort _) .id)))))))
  obtain ⟨t, ht, h₁, h₂⟩ := exists_eq_and_forall_lt (hdef a c) (hdef a' c') hpq
    ((hG.continuousOn_line hj' hk hc).comp ((hF.continuousOn_line hi hj ha).mono hX) hY)
    ((hG.continuousOn_line hj' hk hc').comp ((hF.continuousOn_line hi hj ha').mono hX) hY') hp hq
  have ht' := Ioo_subset_Icc_self ht
  have h₃ := hF.eventually_lt_of_apply_eq hG hdom hi (hX ht') hj hj' hk (hZ t ht') ha ha' haa' hc
    hc' (hY t ht') (hY' t ht') rfl h₁.symm (hle t ht' a' ha' haa' (hY' t ht') _ (hZ t ht'))
  obtain ⟨x, h₄, h₅⟩ := (h₃.and (Ioc_mem_nhdsGT ht.2)).exists
  exact (h₂ x h₅).not_gt h₄

omit [OrderTopology S] [DenselyOrdered S] [NoMinOrder S] [NoMaxOrder S]
  [OrderTopology T] [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T] in
/-- After shrinking the intervals, the slope of a composition of two lines with fixed slopes `a` and
`c` is a monotone function of the middle point. -/
theorem exists_monotone_middle (hF : IsNiceFamily L X Y A F) (hG : IsNiceFamily L Y Z C G)
    (a : S) (c : T) :
    ∃ X' Y' Z' : Set M, IsInterval X' ∧ X' ⊆ X ∧ IsInterval Y' ∧ Y' ⊆ Y ∧ IsInterval Z' ∧
      Z' ⊆ Z ∧ ((∀ i ∈ X', ∀ k ∈ Z', ∀ s ∈ Y', ∀ t ∈ Y', s < t →
          ∀ᶠ x in 𝓝[>] i, G s k c (F i s a x) ≤ G t k c (F i t a x)) ∨
        ∀ i ∈ X', ∀ k ∈ Z', ∀ s ∈ Y', ∀ t ∈ Y', s < t →
          ∀ᶠ x in 𝓝[>] i, G t k c (F i t a x) ≤ G s k c (F i s a x)) := by
  obtain ⟨p₀, q₀, h₀, hX⟩ := hF.isInterval_source
  obtain ⟨p₁, q₁, h₁, hY⟩ := hF.isInterval_target
  obtain ⟨p₂, q₂, h₂, hZ⟩ := hG.isInterval_target
  have hdef : ∀ {V : Type w} [PlotSpace L M V] {i s k x : V → M},
      L.DefinableOver (univ : Set M) i → L.DefinableOver (univ : Set M) s →
      L.DefinableOver (univ : Set M) k → L.DefinableOver (univ : Set M) x →
      L.DefinableOver (univ : Set M) fun v => G (s v) (k v) c (F (i v) (s v) a (x v)) :=
    fun hi hs hk hx => hG.definable.comp (hs.prodMk (hk.prodMk (.prodMk (.const_sort _)
      (hF.definable.comp (hi.prodMk (hs.prodMk (.prodMk (.const_sort _) hx)))))))
  let R : (Fin 3 → M) → M → M → Prop := fun x s t =>
    ∀ᶠ u in 𝓝[>] (x 0), G s (x 2) c (F (x 0) s a u) ≤ G t (x 2) c (F (x 0) t a u)
  have hR : L.DefinableOver (univ : Set M) fun p : (Fin 3 → M) × M × M => R p.1 p.2.1 p.2.2 := by
    have h : ∀ i : Fin 3, L.DefinableOver (univ : Set M)
        fun p : ((Fin 3 → M) × M × M) × M => p.1.1 i := fun i =>
      (DefinableOver.apply i).comp (.comp .fst .fst)
    exact definableOver_eventually_nhdsGT (c := fun p : (Fin 3 → M) × M × M => p.1 0)
      ((DefinableOver.apply 0).comp .fst)
      (.le (hdef (h 0) (.comp .fst (.comp .snd .fst)) (h 2) .snd)
        (hdef (h 0) (.comp .snd (.comp .snd .fst)) (h 2) .snd))
  obtain ⟨a', b', hsub, hbox⟩ := exists_box_of_total hR 1 (a := ![p₀, p₁, p₂])
    (b := ![q₀, q₁, q₂]) (by simp [Fin.forall_fin_succ, h₀, h₁, h₂]) (fun x s t t' => by simp [R])
    fun x _ s _ t _ => (eventually_le_or_lt (hdef (.const_sort _) (.const_sort _) (.const_sort _)
      .id) (hdef (.const_sort _) (.const_sort _) (.const_sort _) .id) (x 0)).imp_right
        fun h => h.mono fun _ h => h.le
  refine ⟨_, _, _, ⟨_, _, hsub.lt 0, rfl⟩, hX ▸ Ioo_subset_Ioo (hsub.left 0) (hsub.right 0),
    ⟨_, _, hsub.lt 1, rfl⟩, hY ▸ Ioo_subset_Ioo (hsub.left 1) (hsub.right 1),
    ⟨_, _, hsub.lt 2, rfl⟩, hZ ▸ Ioo_subset_Ioo (hsub.left 2) (hsub.right 2), ?_⟩
  obtain h | h | h := hbox
  · exact .inl fun i hi k hk s hs t ht _ => h _ (vec_mem_box hi hs hk) s hs t ht
  · exact .inl fun i hi k hk s hs t ht hst => (h _ (vec_mem_box hi hs hk) s hs t ht hst).1
  · exact .inr fun i hi k hk s hs t ht hst => (h _ (vec_mem_box hi hs hk) s hs t ht hst).1

omit [NoMinOrder S] [OrderTopology T] [NoMinOrder T] [NoMaxOrder T] in
/-- The slope of the first line does not always dominate the slope of the second line. -/
theorem exists_not_lt_left (hF : IsNiceFamily L X Y A F) (hG : IsNiceFamily L Y Z C G) :
    ¬ ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ c ∈ C, ∀ c' ∈ C,
      ∀ᶠ x in 𝓝[>] i, G j k c (F i j a x) < G j k c' (F i j a' x) := by
  intro hdom
  obtain ⟨a, ha⟩ := hF.isInterval_slopes.nonempty
  obtain ⟨c, hc⟩ := hG.isInterval_slopes.nonempty
  obtain ⟨c', hc', hcc'⟩ : ∃ c' ∈ C, c' < c := by
    obtain ⟨p, q, -, rfl⟩ := hG.isInterval_slopes
    obtain ⟨c', h₁, h₂⟩ := exists_between hc.1
    exact ⟨c', ⟨h₁, h₂.trans hc.2⟩, h₂⟩
  obtain ⟨X', Y', Z', hX', hXX', hY', hYY', hZ', hZZ', hmono⟩ := hF.exists_monotone_middle hG a c
  replace hdom : ∀ i ∈ X', ∀ j ∈ Y', ∀ k ∈ Z', ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ c ∈ C, ∀ c' ∈ C,
      ∀ᶠ x in 𝓝[>] i, G j k c (F i j a x) < G j k c' (F i j a' x) :=
    fun i hi j hj k hk => hdom i (hXX' hi) j (hYY' hj) k (hZZ' hk)
  replace hF := hF.mono hX' hXX' hY' hYY' hF.isInterval_slopes subset_rfl
  replace hG := hG.mono hY' hYY' hZ' hZZ' hG.isInterval_slopes subset_rfl
  clear hXX' hYY' hZZ'
  -- the composition with the slopes `a` and `c` near a point `i`
  obtain ⟨i, hi⟩ := hX'.nonempty
  obtain ⟨j, hj⟩ := hY'.nonempty
  obtain ⟨k, hk⟩ := hZ'.nonempty
  have hFc := hF.continuousAt_line hi hj ha hi
  have hnear : ∀ᶠ x in 𝓝 i, x ∈ X' ∧ F i j a x ∈ Y' ∧ G j k c (F i j a x) ∈ Z' := by
    have hj' := hF.apply_self i hi j hj a ha
    have hGc := hG.continuousAt_line hj hk hc hj
    refine .and (hX'.mem_nhds hi) (.and ?_ ?_)
    · exact hFc.eventually (hj'.symm ▸ hY'.mem_nhds hj)
    · refine (ContinuousAt.comp (g := G j k c) (hj'.symm ▸ hGc) hFc).eventually ?_
      change Z' ∈ 𝓝 (G j k c (F i j a i))
      rw [hj', hG.apply_self j hj k hk c hc]
      exact hZ'.mem_nhds hk
  -- the second line can be described with the help of any of its points
  have hsame : ∀ {x}, F i j a x ∈ Y' → G j k c (F i j a x) ∈ Z' → ∀ y ∈ Y',
      G (F i j a x) (G j k c (F i j a x)) c y = G j k c y := fun h₁ h₂ y hy =>
    hG.apply_apply j hj k hk c hc _ h₁ h₂ y hy
  -- small changes of `a`
  have hY : ∀ {x}, x ∈ X' → F i j a x ∈ Y' → ∀ᶠ a' in 𝓝[>] a, F i j a' x ∈ Y' := fun hx h =>
    ((hF.continuousAt_slope hi hj ha hx).eventually (hY'.mem_nhds h)).filter_mono
      nhdsWithin_le_nhds
  have hcont : ∀ {x j₀ k₀}, x ∈ X' → F i j a x ∈ Y' → j₀ ∈ Y' → k₀ ∈ Z' →
      Tendsto (fun a' => G j₀ k₀ c' (F i j a' x)) (𝓝[>] a) (𝓝 (G j₀ k₀ c' (F i j a x))) :=
    fun {x j₀ k₀} hx h hj₀ hk₀ => (ContinuousAt.comp (g := G j₀ k₀ c') (f := fun a' => F i j a' x)
      (hG.continuousAt_line hj₀ hk₀ hc' h) (hF.continuousAt_slope hi hj ha hx)).tendsto.mono_left
        nhdsWithin_le_nhds
  obtain hmono | hmono := hmono
  · -- if the slope increases with the middle point, then we look at the right side of `i`
    obtain ⟨q, hiq, hq⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
      (hnear.filter_mono nhdsWithin_le_nhds)
    obtain ⟨p, hip, hpq⟩ := exists_between hiq
    have hsub : ∀ x ∈ Icc p q, x ∈ X' ∧ F i j a x ∈ Y' ∧ G j k c (F i j a x) ∈ Z' :=
      fun x hx => hq ⟨hip.trans_le hx.1, hx.2⟩
    obtain ⟨hpX, hpY, hpZ⟩ := hsub p (left_mem_Icc.2 hpq.le)
    obtain ⟨hqX, hqY, hqZ⟩ := hsub q (right_mem_Icc.2 hpq.le)
    refine hF.false_of_crossing hG hdom hi hj hpY hpZ ha hc hc' hpq.le (fun x hx => (hsub x hx).1)
      (fun x hx => (hsub x hx).2.1) (fun x hx => ?_) ?_ ?_ fun i' hi' a' ha' haa' hY₁ k' hk' => ?_
    · rw [hsame hpY hpZ _ (hsub x hx).2.1]
      exact (hsub x hx).2.2
    · filter_upwards [hY hpX hpY, eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hF.isInterval_slopes.mem_nhds ha)] with a' h₁ haa' ha'
      exact ⟨h₁, ((hG.apply_self _ hpY _ hpZ c hc).trans (hG.apply_self _ hpY _ hpZ c' hc').symm
        ).trans_lt (hG.strictMonoOn _ hpY _ hpZ c' hc' hpY h₁
          (hF.lt_of_lt i hi j hj a ha a' ha' haa' p hpX hip))⟩
    · exact (hY hqX hqY).and ((hcont hqX hqY hpY hpZ).eventually_lt_const
        (hG.lt_of_lt _ hpY _ hpZ c' hc' c hc hcc' _ hqY
          (hF.strictMonoOn i hi j hj a ha hpX hqX hpq)))
    · exact hmono i' (hsub i' hi').1 k' hk' _ (hsub i' hi').2.1 _ hY₁
        (hF.lt_of_lt i hi j hj a ha a' ha' haa' i' (hsub i' hi').1 (hip.trans_le hi'.1))
  · -- otherwise we look at the left side of `i`
    obtain ⟨p, hpi, hp⟩ := mem_nhdsLT_iff_exists_Ico_subset.1
      (hnear.filter_mono nhdsWithin_le_nhds)
    obtain ⟨q, hpq, hqi⟩ := exists_between hpi
    have hsub : ∀ x ∈ Icc p q, x ∈ X' ∧ F i j a x ∈ Y' ∧ G j k c (F i j a x) ∈ Z' :=
      fun x hx => hp ⟨hx.1, hx.2.trans_lt hqi⟩
    obtain ⟨hpX, hpY, hpZ⟩ := hsub p (left_mem_Icc.2 hpq.le)
    obtain ⟨hqX, hqY, hqZ⟩ := hsub q (right_mem_Icc.2 hpq.le)
    refine hF.false_of_crossing hG hdom hi hj hqY hqZ ha hc hc' hpq.le (fun x hx => (hsub x hx).1)
      (fun x hx => (hsub x hx).2.1) (fun x hx => ?_) ?_ ?_ fun i' hi' a' ha' haa' hY₁ k' hk' => ?_
    · rw [hsame hqY hqZ _ (hsub x hx).2.1]
      exact (hsub x hx).2.2
    · exact (hY hpX hpY).and ((hcont hpX hpY hqY hqZ).eventually_const_lt
        (hG.gt_of_lt _ hqY _ hqZ c' hc' c hc hcc' _ hpY
          (hF.strictMonoOn i hi j hj a ha hpX hqX hpq)))
    · filter_upwards [hY hqX hqY, eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hF.isInterval_slopes.mem_nhds ha)] with a' h₁ haa' ha'
      exact ⟨h₁, (hG.strictMonoOn _ hqY _ hqZ c' hc' h₁ hqY
        (hF.gt_of_lt i hi j hj a ha a' ha' haa' q hqX hqi)).trans_eq
          ((hG.apply_self _ hqY _ hqZ c' hc').trans (hG.apply_self _ hqY _ hqZ c hc).symm)⟩
    · exact hmono i' (hsub i' hi').1 k' hk' _ hY₁ _ (hsub i' hi').2.1
        (hF.gt_of_lt i hi j hj a ha a' ha' haa' i' (hsub i' hi').1 (hi'.2.trans_lt hqi))

/-- The slope of the second line does not always dominate the slope of the first line. -/
theorem exists_not_lt_right (hF : IsNiceFamily L X Y A F) (hG : IsNiceFamily L Y Z C G) :
    ¬ ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, ∀ a ∈ A, ∀ a' ∈ A, ∀ c ∈ C, ∀ c' ∈ C, c < c' →
      ∀ᶠ x in 𝓝[>] i, G j k c (F i j a x) < G j k c' (F i j a' x) := by
  -- we apply the first statement to the inverse families
  intro hdom
  obtain ⟨X₁, Y₁, A₁, F', hX₁, hY₁, hA₁, hF', hFF'⟩ := hF.exists_inverse
  obtain ⟨Y₂, Z₂, C₂, G', hY₂, hZ₂, hC₂, hG', hGG'⟩ := (hG.mono hF'.isInterval_source hY₁
    hG.isInterval_target subset_rfl hG.isInterval_slopes subset_rfl).exists_inverse
  have hF'' := hF'.mono hG'.isInterval_target hY₂ hF'.isInterval_target subset_rfl
    hF'.isInterval_slopes subset_rfl
  refine hG'.exists_not_lt_left hF'' fun k hk j hj i hi c hc c' hc' hcc' a ha a' ha' => ?_
  have hj₁ := hY₂ hj
  have hiX := hX₁ hi
  have hjY := hY₁ hj₁
  have h₁ := hG'.tendsto_line hk hj hc
  have h₂ := (hF''.tendsto_line hj hi ha).comp h₁
  have h₃ := h₂.eventually (hdom i hiX j hjY k (hZ₂ hk) _ (hA₁ ha') _ (hA₁ ha) _ (hC₂ hc') _
    (hC₂ hc) hcc')
  have h₄ := ((hF.tendsto_line hiX hjY (hA₁ ha')).comp h₂).eventually
    (mem_nhdsWithin_of_mem_nhds (hF.isInterval_target.mem_nhds hjY))
  have hY₂' := mem_nhdsWithin_of_mem_nhds (t := Ioi j) (hG'.isInterval_target.mem_nhds hj)
  filter_upwards [h₃, h₄, h₁.eventually hY₂', (hG'.tendsto_line hk hj hc').eventually hY₂',
    h₂.eventually (mem_nhdsWithin_of_mem_nhds (hF.isInterval_source.mem_nhds hiX)),
    mem_nhdsWithin_of_mem_nhds (hG'.isInterval_source.mem_nhds hk)] with z h₅ h₆ h₇ h₈ h₉ hz
  obtain ⟨-, h₁₀⟩ := hGG' j hj k hk _ hc z hz
  obtain ⟨-, h₁₁⟩ := hGG' j hj k hk _ hc' z hz
  obtain ⟨-, h₁₂⟩ := hFF' i hi j hj₁ _ ha _ (hY₂ h₇)
  obtain ⟨h₁₃, h₁₄⟩ := hFF' i hi j hj₁ _ ha' _ (hY₂ h₈)
  refine ((hF.strictMonoOn i hiX j hjY _ (hA₁ ha')).lt_iff_lt h₉ h₁₃).1 ?_
  refine ((hG.strictMonoOn j hjY k (hZ₂ hk) _ (hC₂ hc')).lt_iff_lt h₆
    (mem_of_eq_of_mem h₁₄ (hY₁ (hY₂ h₈)))).1 ?_
  exact h₅.trans_eq (((congrArg _ h₁₂).trans h₁₀).trans ((congrArg _ h₁₄).trans h₁₁).symm)

end IsNiceFamily

end P0109.General
