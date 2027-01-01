module

public import Formalized.P0110.Closing
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# P0110: submodularity on closed sets

The predimension is submodular on the closed subsets of a `9`-sparse structure, and the case of
equality is described. This is the main property of the predimension. It fails for sets that are not
closed, because the triangles are counted with a positive sign.

* `P0110.PLS.crossing_le`: the inequality for the union of two closed sets, which is not closed in
  general, with a surplus for every crossing incidence and for some crossing edges.
* `P0110.PLS.submodular`: for closed sets `X` and `Y` there is a closed set `Z` that contains
  `X ∪ Y` such that `δ Z + δ (X ∩ Y) ≤ δ X + δ Y`. In the case of equality there are no incidences
  between `X \ Y` and `Y \ X`, two adjacent points `x ∈ X \ Y` and `y ∈ Y \ X` lie on a line in
  `X ∩ Y`, and every new element of `Z` is a line on which exactly two points of `Z` lie, and these
  are not adjacent.
-/

@[expose] public section

namespace P0110

open Finset

namespace PLS

variable {Ω : Type*} [DecidableEq Ω] {S : PLS Ω} {V X Y : Finset Ω}

/-- The crossing triangles whose edge is contained in `X` or in `Y`: there are at most as many of
them as crossing incidences. -/
theorem card_crossing_tris_of_edge (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y) :
    #((S.tris (X ∪ Y) \ (S.tris X ∪ S.tris Y)).filter
      fun t => (t.1 ∈ X ∧ t.2.1 ∈ X) ∨ (t.1 ∈ Y ∧ t.2.1 ∈ Y)) ≤ #(cross S.I X Y) := by
  classical
  refine le_trans (card_le_card_of_injOn (fun t => t.2.2)
    (t := (cross S.I X Y).image fun e => if S.kind e.1 = .line then e.1 else e.2) ?_ ?_)
    card_image_le
  · rintro ⟨p, q, l⟩ h
    simp only [coe_filter, mem_sdiff, mem_union, mem_tris, Set.mem_ofPred_eq] at h
    simp only [coe_image, Set.mem_image, mem_coe, mem_cross, Prod.exists]
    have hp := S.I_left h.1.1.2.2.1
    have hq := S.I_left h.1.1.2.2.2
    have hl := S.I_right h.1.1.2.2.1
    grind
  · rintro ⟨p, q, l⟩ h ⟨p', q', l'⟩ h' (rfl : l = l')
    simp only [coe_filter, mem_sdiff, mem_union, mem_tris, Set.mem_ofPred_eq] at h h'
    have hlV : l ∈ V := h.1.1.1.2.2.elim (fun h => hX.subset h) fun h => hY.subset h
    have hp := (S.R_left h.1.1.2.1).trans (S.R_left h'.1.1.2.1).symm
    have hq := (S.R_right h.1.1.2.1).trans (S.R_right h'.1.1.2.1).symm
    have key : p = p' ∧ q = q' := by
      by_cases hlX : l ∈ X
      · have hlY : l ∉ Y := by grind
        exact ⟨hY.eq_of_line hlV hlY (by grind) (by grind) h.1.1.2.2.1 h'.1.1.2.2.1 hp,
          hY.eq_of_line hlV hlY (by grind) (by grind) h.1.1.2.2.2 h'.1.1.2.2.2 hq⟩
      · exact ⟨hX.eq_of_line hlV hlX (by grind) (by grind) h.1.1.2.2.1 h'.1.1.2.2.1 hp,
          hX.eq_of_line hlV hlX (by grind) (by grind) h.1.1.2.2.2 h'.1.1.2.2.2 hq⟩
    rw [key.1, key.2]

/-- The other crossing triangles are counted with the crossing edges. -/
theorem card_crossing_tris_of_not_edge (X Y : Finset Ω) :
    #((S.tris (X ∪ Y) \ (S.tris X ∪ S.tris Y)).filter
      fun t => ¬ ((t.1 ∈ X ∧ t.2.1 ∈ X) ∨ (t.1 ∈ Y ∧ t.2.1 ∈ Y))) ≤
        ∑ e ∈ cross S.R X Y, #(S.common (X ∪ Y) e.1 e.2) := by
  classical
  rw [← card_sigma]
  refine card_le_card_of_injOn
    (fun t => if t.1 ∈ X then ⟨(t.1, t.2.1), t.2.2⟩ else ⟨(t.2.1, t.1), t.2.2⟩) ?_ ?_
  · rintro ⟨p, q, l⟩ h
    simp only [coe_filter, mem_sdiff, mem_union, mem_tris, Set.mem_ofPred_eq] at h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_cross, mem_common, mem_union]
    grind
  · rintro ⟨p, q, l⟩ h ⟨p', q', l'⟩ h' he
    simp only [coe_filter, mem_sdiff, mem_union, mem_tris, Set.mem_ofPred_eq] at h h'
    have h₁ := S.R_left h.1.1.2.1
    have h₂ := S.R_right h.1.1.2.1
    have h₃ := S.R_left h'.1.1.2.1
    have h₄ := S.R_right h'.1.1.2.1
    dsimp only at he
    grind

/-- The crossing edges that lie in two triangles, one with a line in `X` and one with a line in `Y`:
there are at most nine times as many of them as crossing incidences. -/
theorem card_double_edges (hV : S.Sparse 9 V) (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y)
    {E : Finset (Ω × Ω)} (hE : E ⊆ cross S.R X Y)
    (h : ∀ e ∈ E, ∃ l ∈ X, ∃ l' ∈ Y, l ≠ l' ∧ (S.I e.1 l ∧ S.I e.2 l) ∧ S.I e.1 l' ∧ S.I e.2 l') :
    #E ≤ 9 * #(cross S.I X Y) := by
  classical
  -- the elements of `X \ Y` that occur in crossing incidences, divided into points and lines
  set K := (cross S.I X Y).image Prod.fst with hK
  set A := K.filter fun x => S.kind x ≠ .line with hA
  set F := K.filter fun x => S.kind x = .line with hF
  have hKc : #K ≤ #(cross S.I X Y) := card_image_le
  have hAF : #F + #A = #K := card_filter_add_card_filter_not _
  have hKV : K ⊆ V := by
    intro x hx
    simp only [hK, mem_image, mem_cross] at hx
    obtain ⟨e, he, rfl⟩ := hx
    exact hX.subset he.1.1.1
  have hsum := hV.sum_thru_le (N := A) (F := F) ((filter_subset _ _).trans hKV)
    ((filter_subset _ _).trans hKV) fun x hx => (mem_filter.1 hx).2
  have hcount : #E ≤ ∑ x ∈ A, #(S.thru F x) := by
    rw [← card_sigma]
    refine card_le_card_of_forall_subsingleton
      (fun e s => s.1 = e.1 ∧ s.2 ∉ Y ∧ S.I e.1 s.2 ∧ S.I e.2 s.2) ?_ ?_
    · rintro ⟨x, y⟩ he
      obtain ⟨l, hl, l', hl', hll, ⟨hxl, hyl⟩, hxl', hyl'⟩ := h _ he
      have hxy := mem_cross.1 (hE he)
      dsimp only at hxl hyl hxl' hyl' hxy
      have hlY : l ∉ Y := fun h =>
        hll (hY.eq_of_point (hX.subset hxy.1.1.1) hxy.1.1.2 h hl' hxl hxl')
      have hlX : l' ∉ X := fun h =>
        hll (hX.eq_of_point (hY.subset hxy.1.2.1) hxy.1.2.2 hl h hyl hyl')
      refine ⟨⟨x, l⟩, mem_sigma.2 ⟨?_, ?_⟩, rfl, hlY, hxl, hyl⟩
      · refine mem_filter.2 ⟨mem_image.2 ⟨(x, l'), ?_, rfl⟩, S.I_left hxl⟩
        exact mem_cross.2 ⟨⟨hxy.1.1, hl', hlX⟩, .inl hxl'⟩
      · refine mem_thru.2 ⟨mem_filter.2 ⟨mem_image.2 ⟨(l, y), ?_, rfl⟩, S.I_right hxl⟩, hxl⟩
        exact mem_cross.2 ⟨⟨⟨hl, hlY⟩, hxy.1.2⟩, .inr hyl⟩
    · rintro ⟨x, l⟩ hs ⟨x₁, y₁⟩ ⟨h₁, h₁x, hlY, h₁l, h₁y⟩ ⟨x₂, y₂⟩ ⟨h₂, h₂x, -, h₂l, h₂y⟩
      dsimp only at h₁x h₂x h₁y h₂y
      subst h₁x h₂x
      have e₁ := mem_cross.1 (hE h₁)
      have e₂ := mem_cross.1 (hE h₂)
      have hlV : l ∈ V := hKV (mem_filter.1 (mem_thru.1 (mem_sigma.1 hs).2).1).1
      exact Prod.ext rfl
        (hY.eq_of_line hlV hlY e₁.1.2.1 e₂.1.2.1 h₁y h₂y (Adj.kind_eq e₁.2 e₂.2))
  omega

/-- Two points `x ∈ X \ Y` and `y ∈ Y \ X` have at most two common lines in `X ∪ Y`. If they have
two, then one of them lies in `X` and the other one in `Y`. -/
theorem card_common_le (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y) {x y : Ω} (hx : x ∈ X)
    (hx' : x ∉ Y) (hy : y ∈ Y) (hy' : y ∉ X) [Decidable (∃ l ∈ X, ∃ l' ∈ Y, l ≠ l' ∧
      (S.I x l ∧ S.I y l) ∧ S.I x l' ∧ S.I y l')] :
    #(S.common (X ∪ Y) x y) ≤ (if S.common (X ∪ Y) x y = ∅ then 0 else 1) +
      if ∃ l ∈ X, ∃ l' ∈ Y, l ≠ l' ∧ (S.I x l ∧ S.I y l) ∧ S.I x l' ∧ S.I y l' then 1 else 0 := by
  have h₁ : ∀ l ∈ X, ∀ l' ∈ X, S.I y l → S.I y l' → l = l' := fun l hl l' hl' h h' =>
    hX.eq_of_point (hY.subset hy) hy' hl hl' h h'
  have h₂ : ∀ l ∈ Y, ∀ l' ∈ Y, S.I x l → S.I x l' → l = l' := fun l hl l' hl' h h' =>
    hY.eq_of_point (hX.subset hx) hx' hl hl' h h'
  by_cases h0 : S.common (X ∪ Y) x y = ∅
  · simp [h0]
  rw [ite_eq_right h0]
  split_ifs with h
  · have hsub : S.common (X ∪ Y) x y ⊆ S.common X x y ∪ S.common Y x y := by
      intro l hl
      simp only [mem_common, mem_union] at hl ⊢
      tauto
    have c₁ : #(S.common X x y) ≤ 1 := card_le_one.2 fun l hl l' hl' =>
      h₁ l (mem_common.1 hl).1 l' (mem_common.1 hl').1 (mem_common.1 hl).2.2 (mem_common.1 hl').2.2
    have c₂ : #(S.common Y x y) ≤ 1 := card_le_one.2 fun l hl l' hl' =>
      h₂ l (mem_common.1 hl).1 l' (mem_common.1 hl').1 (mem_common.1 hl).2.1 (mem_common.1 hl').2.1
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  · refine card_le_one.2 fun l hl l' hl' => ?_
    simp only [mem_common, mem_union] at hl hl'
    push Not at h
    grind

/-- The crossing edges without a common line in `X ∪ Y`. -/
noncomputable def freeEdges (S : PLS Ω) (X Y : Finset Ω) : Finset (Ω × Ω) :=
  (cross S.R X Y).filter fun e => S.common (X ∪ Y) e.1 e.2 = ∅

/-- The inequality for the union of two closed sets. -/
theorem crossing_le (hV : S.Sparse 9 V) (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y) :
    S.δ (X ∪ Y) + S.δ (X ∩ Y) + 90 * #(cross S.I X Y) + #(S.freeEdges X Y) ≤ S.δ X + S.δ Y := by
  classical
  have key := crossing (S := S) X Y
  have h₁ := card_crossing_tris_of_edge hX hY
  have h₂ := card_crossing_tris_of_not_edge (S := S) X Y
  have h₃ := card_filter_add_card_filter_not (s := S.tris (X ∪ Y) \ (S.tris X ∪ S.tris Y))
    fun t => (t.1 ∈ X ∧ t.2.1 ∈ X) ∨ (t.1 ∈ Y ∧ t.2.1 ∈ Y)
  set E := (cross S.R X Y).filter fun e => ∃ l ∈ X, ∃ l' ∈ Y, l ≠ l' ∧
    (S.I e.1 l ∧ S.I e.2 l) ∧ S.I e.1 l' ∧ S.I e.2 l' with hE
  have h₄ : #E ≤ 9 * #(cross S.I X Y) :=
    card_double_edges hV hX hY (filter_subset _ _) fun e he => (mem_filter.1 he).2
  have h₅ : ∑ e ∈ cross S.R X Y, #(S.common (X ∪ Y) e.1 e.2) + #(S.freeEdges X Y) ≤
      #(cross S.R X Y) + #E := by
    have h₆ := sum_le_sum (s := cross S.R X Y) fun e he =>
      have h := (mem_cross.1 he).1
      card_common_le hX hY h.1.1 h.1.2 h.2.1 h.2.2
    have h₇ := card_filter_add_card_filter_not (s := cross S.R X Y)
      fun e => S.common (X ∪ Y) e.1 e.2 = ∅
    rw [sum_add_distrib, ← card_filter, ← hE, sum_ite, sum_const_zero, zero_add, sum_const,
      smul_eq_mul, mul_one] at h₆
    rw [freeEdges]
    omega
  zify at h₁ h₂ h₃ h₄ h₅
  linarith

/-- **Submodularity on closed sets.** Two closed subsets `X` and `Y` of a `9`-sparse structure are
contained in a closed subset `Z` with `δ Z + δ (X ∩ Y) ≤ δ X + δ Y`. Moreover the case of equality
is described. -/
theorem submodular (hV : S.Sparse 9 V) (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y) :
    ∃ Z, X ∪ Y ⊆ Z ∧ S.ClosedIn V Z ∧
      S.δ Z + S.δ (X ∩ Y) + #(cross S.I X Y) ≤ S.δ X + S.δ Y ∧
      (S.δ Z + S.δ (X ∩ Y) = S.δ X + S.δ Y → cross S.I X Y = ∅ ∧
        (∀ x ∈ X \ Y, ∀ y ∈ Y \ X, S.Adj x y → ∃ l ∈ X ∩ Y, S.I x l ∧ S.I y l) ∧
        ∀ z ∈ Z \ (X ∪ Y), S.Neutral Z z) := by
  obtain ⟨Z, hWZ, hZ, hδ, hn⟩ := exists_closed hV
    (union_subset (coe_subset.1 hX.subset) (coe_subset.1 hY.subset)) (thin_union hX hY)
  have key := crossing_le hV hX hY
  refine ⟨Z, hWZ, hZ, by linarith, fun he => ?_⟩
  have hj : cross S.I X Y = ∅ := card_eq_zero.1 (by omega)
  have hs : S.freeEdges X Y = ∅ := card_eq_zero.1 (by omega)
  refine ⟨hj, fun x hx y hy hxy => ?_, hn (by omega)⟩
  rw [mem_sdiff] at hx hy
  have h : S.common (X ∪ Y) x y ≠ ∅ := fun h => by
    have : (x, y) ∈ S.freeEdges X Y := mem_filter.2 ⟨mem_cross.2 ⟨⟨hx, hy⟩, hxy⟩, h⟩
    simp [hs] at this
  obtain ⟨l, hl⟩ := ne_empty_iff_nonempty.1 h
  simp only [mem_common, mem_union] at hl
  have hc (e : Ω × Ω) : e ∉ cross S.I X Y := by simp [hj]
  have hlX : l ∈ X := by
    by_contra hlX
    exact hc (x, l) (mem_cross.2 ⟨⟨hx, hl.1.resolve_left hlX, hlX⟩, .inl hl.2.1⟩)
  have hlY : l ∈ Y := by
    by_contra hlY
    exact hc (l, y) (mem_cross.2 ⟨⟨⟨hlX, hlY⟩, hy⟩, .inr hl.2.2⟩)
  exact ⟨l, mem_inter.2 ⟨hlX, hlY⟩, hl.2⟩

end PLS

end P0110
