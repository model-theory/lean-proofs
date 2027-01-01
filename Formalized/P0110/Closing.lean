module

public import Formalized.P0110.Basic

/-!
# P0110: closing up a set

Every subset `W` of a finite sparse structure `V` can be enlarged to a closed set by adding lines
through two points that are not adjacent and common points of two lines, one at a time. If `W` is
*thin*, which means that a line of `V` outside `W` contains at most two points of `W` of each kind,
then the predimension does not grow. It stays the same only if every new element is a line through
exactly two points, and these are not adjacent.

* `P0110.PLS.Sparse.sum_thru_le`: in a `c`-sparse structure there are at most `|N| + c * |F|`
  incidences between a set `N` of elements and a set `F` of lines.
* `P0110.PLS.exists_closed`: closing up a thin set.
* `P0110.PLS.thin_union`, `P0110.PLS.thin_insert`: the union of two closed sets is thin, and so is a
  closed set together with one more element.
-/

@[expose] public section

namespace P0110

open Finset

namespace PLS

variable {Ω : Type*} {S : PLS Ω} {c : ℕ} {V W X Y N F : Finset Ω} {u v l : Ω}

theorem Sparse.mono (h : S.Sparse c V) (hW : W ⊆ V) : S.Sparse c W := fun F hF hl =>
  (sum_le_sum_of_subset hW).trans (h F (hF.trans hW) hl)

/-- The number of incidences between a set of elements and a set of lines. -/
theorem Sparse.sum_thru_le (h : S.Sparse c V) (hN : N ⊆ V) (hF : F ⊆ V)
    (hl : ∀ l ∈ F, S.kind l = .line) : ∑ u ∈ N, #(S.thru F u) ≤ #N + c * #F := by
  calc ∑ u ∈ N, #(S.thru F u) ≤ ∑ u ∈ N, (1 + (#(S.thru F u) - 1)) :=
        sum_le_sum fun u _ => by omega
    _ = #N + ∑ u ∈ N, (#(S.thru F u) - 1) := by simp [sum_add_distrib]
    _ ≤ #N + ∑ u ∈ V, (#(S.thru F u) - 1) := Nat.add_le_add_left (sum_le_sum_of_subset hN) _
    _ ≤ #N + c * #F := Nat.add_le_add_left (h F hF hl) _

/-- The set `W` is **thin** in `V`: every line of `V` outside `W` contains at most two points of `W`
of each kind. -/
def Thin (S : PLS Ω) (V W : Finset Ω) : Prop :=
  ∀ l ∈ V, l ∉ W → ∀ s ⊆ S.ptsOn W l, (∀ u ∈ s, ∀ v ∈ s, S.kind u = S.kind v) → #s ≤ 2

theorem thin_of_eq [DecidableEq Ω] (h : ∀ l ∈ V, l ∉ W → ∀ s ⊆ S.ptsOn W l,
    (∀ u ∈ s, ∀ v ∈ s, S.kind u = S.kind v) → ∃ s₁ s₂, s = s₁ ∪ s₂ ∧
      (∀ u ∈ s₁, ∀ v ∈ s₁, u = v) ∧ ∀ u ∈ s₂, ∀ v ∈ s₂, u = v) : S.Thin V W := by
  intro l hl hl' s hs hk
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := h l hl hl' s hs hk
  have h₁ := card_le_one.2 h₁
  have h₂ := card_le_one.2 h₂
  have := card_union_le s₁ s₂
  omega

/-- The union of two closed sets is thin. -/
theorem thin_union [DecidableEq Ω] (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y) :
    S.Thin V (X ∪ Y) := by
  refine thin_of_eq fun l hl hl' s hs hk => ⟨s ∩ X, s ∩ Y, ?_, ?_, ?_⟩
  · rw [← inter_union_distrib_left, inter_eq_left.2]
    exact fun x hx => (mem_ptsOn.1 (hs hx)).1
  · intro u hu v hv
    rw [mem_inter] at hu hv
    exact hX.eq_of_line hl (fun h => hl' (mem_union_left _ h)) hu.2 hv.2 (mem_ptsOn.1 (hs hu.1)).2
      (mem_ptsOn.1 (hs hv.1)).2 (hk u hu.1 v hv.1)
  · intro u hu v hv
    rw [mem_inter] at hu hv
    exact hY.eq_of_line hl (fun h => hl' (mem_union_right _ h)) hu.2 hv.2 (mem_ptsOn.1 (hs hu.1)).2
      (mem_ptsOn.1 (hs hv.1)).2 (hk u hu.1 v hv.1)

/-- If a line outside `W` contains at most one point of `W` of each kind, then `W` together with one
more element is thin. -/
theorem thin_insert_of_eq [DecidableEq Ω] (h : ∀ l ∈ V, l ∉ W → ∀ u ∈ W, ∀ v ∈ W, S.I u l →
    S.I v l → S.kind u = S.kind v → u = v) (u : Ω) : S.Thin V (insert u W) := by
  refine thin_of_eq fun l hl hl' s hs hk => ⟨s ∩ W, s ∩ {u}, ?_, ?_, ?_⟩
  · rw [← inter_union_distrib_left, union_singleton, inter_eq_left.2]
    exact fun x hx => (mem_ptsOn.1 (hs hx)).1
  · intro x hx y hy
    rw [mem_inter] at hx hy
    exact h l hl (fun h => hl' (mem_insert_of_mem h)) x hx.2 y hy.2 (mem_ptsOn.1 (hs hx.1)).2
      (mem_ptsOn.1 (hs hy.1)).2 (hk x hx.1 y hy.1)
  · intro x hx y hy
    rw [mem_inter, mem_singleton] at hx hy
    exact hx.2.trans hy.2.symm

/-- A closed set together with one more element is thin. -/
theorem thin_insert [DecidableEq Ω] (hX : S.ClosedIn V X) (u : Ω) : S.Thin V (insert u X) :=
  thin_insert_of_eq (fun _ hl hl' _ hu _ hv hul hvl hk => hX.eq_of_line hl hl' hu hv hul hvl hk) u

variable [DecidableEq Ω]

/-- The effect of adding a line through two distinct points of a thin set that are not adjacent. -/
theorem δ_insert_line_le (ht : S.Thin V W) (hl : l ∈ V) (hl' : l ∉ W) (hu : u ∈ W) (hv : v ∈ W)
    (huv : u ≠ v) (ha : ¬ S.Adj u v) (hul : S.I u l) (hvl : S.I v l) :
    S.δ (insert l W) ≤ S.δ W ∧ (S.δ (insert l W) = S.δ W → S.ptsOn W l = {u, v}) := by
  classical
  have hk := S.I_right hul
  have key := δ_insert_line hl' hk
  set A := S.ptsOn W l with hA
  have hsub : {u, v} ⊆ A := by simp [insert_subset_iff, *]
  have h2 : 2 ≤ #A := (card_pair huv).symm.le.trans (card_le_card hsub)
  -- the points of the two kinds
  set P := A.filter fun x => S.kind x = .p with hP
  set Q := A.filter fun x => S.kind x = .q with hQ
  have hPc : #P ≤ 2 := ht l hl hl' P (filter_subset _ _) fun x hx y hy =>
    (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
  have hQc : #Q ≤ 2 := ht l hl hl' Q (filter_subset _ _) fun x hx y hy =>
    (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
  have hPQ : #A ≤ #P + #Q := by
    refine (card_le_card fun x hx => ?_).trans (card_union_le P Q)
    have := S.I_left (mem_ptsOn.1 hx).2
    rw [hP, hQ, mem_union, mem_filter, mem_filter]
    cases h : S.kind x <;> simp_all
  have hPQ' : #P + #Q ≤ #A := by
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · rw [disjoint_left]
      intro x hx hx'
      have := (mem_filter.1 hx).2.symm.trans (mem_filter.1 hx').2
      cases this
  have hE : #(pairs S.R A) ≤ #P * #Q := by
    rw [← card_product]
    refine card_le_card ?_
    rintro ⟨x, y⟩ h
    rw [mem_pairs] at h
    simp only [mem_product, hP, hQ, mem_filter]
    exact ⟨⟨h.1.1, S.R_left h.2⟩, h.1.2, S.R_right h.2⟩
  have hE' : #A = 2 → A = {u, v} ∧ #(pairs S.R A) = 0 := by
    intro h
    have hAe : A = {u, v} := (eq_of_subset_of_card_le hsub (by rw [h, card_pair huv])).symm
    refine ⟨hAe, ?_⟩
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ h
    rw [mem_pairs, hAe] at h
    simp only [mem_insert, mem_singleton] at h
    obtain ⟨⟨rfl | rfl, rfl | rfl⟩, h⟩ := h
    exacts [R_asymm h h, ha (.inl h), ha (.inr h), R_asymm h h]
  have hcard : #A = #P + #Q := le_antisymm hPQ hPQ'
  rcases Nat.lt_or_ge 2 #A with h3 | h3
  · have : (#(pairs S.R A) : ℤ) < 100 * #A - 200 := by
      have h4 : #P * #Q ≤ 4 := Nat.mul_le_mul hPc hQc
      omega
    constructor
    · linarith
    · intro h; linarith
  · obtain ⟨hAe, h0⟩ := hE' (le_antisymm h3 h2)
    have hA2 : #A = 2 := le_antisymm h3 h2
    rw [h0, hA2] at key
    exact ⟨by rw [key]; norm_num, fun _ => hAe⟩

/-- The effect of adding a common point of two lines. -/
theorem δ_insert_point_lt (hV : S.Sparse 9 V) (hW : W ⊆ V) (hu' : u ∉ W) {l l' : Ω}
    (hl : l ∈ W) (hl' : l' ∈ W) (hll : l ≠ l') (hul : S.I u l) (hul' : S.I u l') :
    S.δ (insert u W) < S.δ W := by
  have key := δ_insert_point hu' (S.I_left hul)
  have h2 : 2 ≤ #(S.thru W u) := by
    rw [← card_pair hll]
    exact card_le_card (by simp [insert_subset_iff, *])
  have h := hV.sum_thru_le (N := S.nbrs W u) (F := S.thru W u)
    (fun x hx => hW (mem_nbrs.1 hx).1) (fun x hx => hW (mem_thru.1 hx).1)
    fun x hx => S.I_right (mem_thru.1 hx).2
  have hc : ∀ v, S.common W u v = S.thru (S.thru W u) v := by
    intro v
    ext x
    simp [and_assoc]
  simp only [← hc] at h
  zify at h
  linarith

/-- **Closing up.** A thin subset `W` of a `9`-sparse structure `V` is contained in a closed set `Z`
with `δ Z ≤ δ W`. In the case of equality every element of `Z \ W` is a line on which exactly two
points of `Z` lie, and these are not adjacent. -/
theorem exists_closed (hV : S.Sparse 9 V) (hW : W ⊆ V) (ht : S.Thin V W) :
    ∃ Z, W ⊆ Z ∧ S.ClosedIn V Z ∧ S.δ Z ≤ S.δ W ∧
      (S.δ Z = S.δ W → ∀ z ∈ Z \ W, S.Neutral Z z) := by
  induction h : #(V \ W) using Nat.strong_induction_on generalizing W with
  | _ n ih =>
  have hcard {x : Ω} (hx : x ∈ V) (hx' : x ∉ W) : #(V \ insert x W) < n := by
    rw [← h]
    refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset_sdiff subset_rfl
      (subset_insert _ _), fun he => ?_⟩)
    have : x ∈ V \ insert x W := he ▸ mem_sdiff.2 ⟨hx, hx'⟩
    exact (mem_sdiff.1 this).2 (mem_insert_self _ _)
  by_cases h₁ : ∃ l ∈ V, l ∉ W ∧ ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ ¬ S.Adj u v ∧ S.I u l ∧ S.I v l
  · obtain ⟨l, hl, hl', u, hu, v, hv, huv, ha, hul, hvl⟩ := h₁
    obtain ⟨hle, heq⟩ := δ_insert_line_le ht hl hl' hu hv huv ha hul hvl
    have hk := S.I_right hul
    have hpts : ∀ x, S.ptsOn (insert l W) x = S.ptsOn W x := by
      intro x
      ext y
      simp only [mem_ptsOn, mem_insert]
      refine ⟨?_, fun h => ⟨.inr h.1, h.2⟩⟩
      rintro ⟨rfl | h, h'⟩
      · exact absurd hk (S.I_left h')
      · exact ⟨h, h'⟩
    obtain ⟨Z, hWZ, hZ, hδ, hn⟩ := ih _ (hcard hl hl') (insert_subset hl hW)
      (fun x hx hx' s hs => ht x hx (fun h => hx' (mem_insert_of_mem h)) s (hpts x ▸ hs)) rfl
    refine ⟨Z, (subset_insert _ _).trans hWZ, hZ, hδ.trans hle, fun he => ?_⟩
    have h₁ : S.δ (insert l W) = S.δ W := le_antisymm hle (he ▸ hδ)
    have hn := hn (he.trans h₁.symm)
    have hline : ∀ z ∈ Z, z ∉ W → S.kind z = .line := by
      intro z hz hz'
      rcases eq_or_ne z l with rfl | hzl
      · exact hk
      · obtain ⟨h2, -⟩ := hn z (mem_sdiff.2 ⟨hz, by simp [hzl, hz']⟩)
        obtain ⟨x, hx⟩ := card_pos.1 (h2 ▸ Nat.two_pos)
        exact S.I_right (mem_ptsOn.1 hx).2
    intro z hz
    rw [mem_sdiff] at hz
    rcases eq_or_ne z l with rfl | hzl
    · have hZz : S.ptsOn Z z = {u, v} := by
        rw [← heq h₁]
        ext x
        simp only [mem_ptsOn]
        refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨hWZ (mem_insert_of_mem h.1), h.2⟩⟩
        by_contra hx
        exact S.I_left h.2 (hline x h.1 hx)
      refine ⟨hZz ▸ card_pair huv, ?_⟩
      rw [hZz]
      simp only [mem_insert, mem_singleton]
      rintro x (rfl | rfl) y (rfl | rfl) hxy
      exacts [hxy.kind_ne rfl, ha hxy, ha hxy.symm, hxy.kind_ne rfl]
    · exact hn z (mem_sdiff.2 ⟨hz.1, by simp [hzl, hz.2]⟩)
  by_cases h₂ : ∃ u ∈ V, u ∉ W ∧ ∃ l ∈ W, ∃ l' ∈ W, l ≠ l' ∧ S.I u l ∧ S.I u l'
  · obtain ⟨u, hu, hu', l, hl, l', hl', hll, hul, hul'⟩ := h₂
    have hlt := δ_insert_point_lt hV hW hu' hl hl' hll hul hul'
    obtain ⟨Z, hWZ, hZ, hδ, -⟩ := ih _ (hcard hu hu') (insert_subset hu hW)
      (thin_insert_of_eq (fun l hl hl' x hx y hy hxl hyl hk => by
        by_contra hxy
        exact h₁ ⟨l, hl, hl', x, hx, y, hy, hxy, fun ha => ha.kind_ne hk, hxl, hyl⟩) u) rfl
    exact ⟨Z, (subset_insert _ _).trans hWZ, hZ, (hδ.trans_lt hlt).le,
      fun he => absurd he (hδ.trans_lt hlt).ne⟩
  · refine ⟨W, subset_rfl, ⟨coe_subset.2 hW, ?_, ?_⟩, le_rfl, by simp⟩
    · intro l hl u hu v hv huv ha hul hvl
      by_contra hl'
      exact h₁ ⟨l, hl, hl', u, hu, v, hv, huv, ha, hul, hvl⟩
    · intro u hu l hl l' hl' hll hul hul'
      by_contra hu'
      exact h₂ ⟨u, hu, hu', l, hl, l', hl', hll, hul, hul'⟩

end PLS

end P0110
