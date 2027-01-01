module

public import Formalized.P0111.Span
public import Formalized.P0111.Supported

/-!
# P0111: gluing two sets

Let `A₁` and `A₂` be good subsets of a structure whose intersection `C` is strong in both of them.
If there are no incidences between `A₁ \ C` and `A₂ \ C`, and if every edge between `A₁ \ C` and
`A₂ \ C` is fully supported by `C`, then `A₁ ∪ A₂` is good, and `A₁ ∪ D` is strong in it for every
strong subset `D` of `A₂` that contains `C`: this is `P0111.Str.Glued.good` and
`P0111.Str.Glued.strongIn_union`. The sets may be infinite, and the main application is one where
`C` is infinite. A finite set `C` does not fully support any edge. In this case, `A₁ ∪ A₂` is the
free amalgam of `A₁` and `A₂` over `C`.

The proof has the following steps.

* The union of closed subsets of `A₁` and `A₂` that contain `C` is closed
  (`P0111.Str.Glued.closedIn_union`).
* An edge between `A₁ \ C` and `A₂ \ C` can cost something in a finite set `X`, because lines of
  `C` are missing in `X`. The points of `A₂ \ D` pay much more for lying on these lines. So
  `A₁ ∪ D` is strong.
* A closed set in `A₁ ∪ A₂` has at least half of its points in one of the two sets. This gives the
  lower bound for the predimension (`P0111.Str.f_le_δ_of_part`).
* Every finite set `X` lies in a finite closed set. This is easy if `C` is finite. In general, a set
  that is spanned by `X` is mapped into a structure in which `A₁` and a copy of `A₂` are glued over
  a finite strong subset of `C`, and there the hull of the image of `X` has a bounded number of
  elements (`P0111.Str.Glued.exists_closed`).

The other result of this file is `P0111.Str.good_insert`: a finite good set remains good if one adds
a point and the old set is strong in the new one.
-/

@[expose] public section

namespace P0111

open Finset

namespace Str

variable {Ω : Type*}

/-- The hypotheses of the gluing lemma for two subsets `A₁` and `A₂` of a structure. -/
structure Glued (S : Str Ω) (A₁ A₂ : Set Ω) : Prop where
  /-- The first set is good. -/
  good₁ : S.Good A₁
  /-- The second set is good. -/
  good₂ : S.Good A₂
  /-- The intersection is strong in the first set. -/
  strong₁ : S.StrongIn A₁ (A₁ ∩ A₂)
  /-- The intersection is strong in the second set. -/
  strong₂ : S.StrongIn A₂ (A₁ ∩ A₂)
  /-- Every incidence lies in one of the two sets. -/
  inc : ∀ x ∈ A₁ ∪ A₂, ∀ l ∈ A₁ ∪ A₂, S.I x l → (x ∈ A₁ ∧ l ∈ A₁) ∨ (x ∈ A₂ ∧ l ∈ A₂)
  /-- Every edge that lies in none of the two sets is fully supported by the intersection. -/
  adj : ∀ x ∈ A₁, x ∉ A₂ → ∀ y ∈ A₂, y ∉ A₁ → S.R x y → S.FullySupported (A₁ ∩ A₂) x y

variable {S : Str Ω} {A₁ A₂ D : Set Ω}

theorem Glued.symm (h : S.Glued A₁ A₂) : S.Glued A₂ A₁ := by
  refine ⟨h.good₂, h.good₁, Set.inter_comm A₁ A₂ ▸ h.strong₂, Set.inter_comm A₁ A₂ ▸ h.strong₁,
    fun x hx l hl hi => (h.inc x hx.symm l hl.symm hi).symm, fun x hx hx' y hy hy' hR i hi => ?_⟩
  obtain ⟨l, hl, h₁, h₂, h₃⟩ := h.adj y hy hy' x hx hx' (S.R_symm hR) i hi
  exact ⟨l, hl.symm, h₁, h₃, h₂⟩

/-! ### Closed sets in the glued structure -/

/-- Elements that are not lines through `x` do not contribute to the load of `x`. -/
private theorem load_cut {F : Finset Ω} {A : Set Ω} {x : Ω} (h : ∀ l ∈ F, S.I x l → l ∈ A) :
    S.load (cut F A) x = S.load F x :=
  sum_subset (cut_subset F A) fun l hl hl' =>
    inc_eq_zero fun hi => hl' (mem_cut.2 ⟨hl, h l hl hi⟩)

/-- The two conditions for the closed set `B₁ ∪ B₂`, for an element of the first set. -/
private theorem Glued.not_forced (h : S.Glued A₁ A₂) {B₁ B₂ : Set Ω} (h₁ : S.ClosedIn A₁ B₁)
    (h₂ : B₂ ⊆ A₂) (hC : A₁ ∩ A₂ ⊆ B₁) {z : Ω} (hz : z ∈ A₁) (hz' : z ∉ B₁) :
    (∀ T : Finset Ω, (T : Set Ω) ⊆ B₁ ∪ B₂ → (∀ x ∈ T, S.I x z) → #T < N (S.lev z)) ∧
      ∀ F : Finset Ω, (F : Set Ω) ⊆ B₁ ∪ B₂ → S.load F z ≤ a := by
  have hz₂ : z ∉ A₂ := fun hz₂ => hz' (hC ⟨hz, hz₂⟩)
  -- all relations of `z` lie in the first set
  have key : ∀ x ∈ B₁ ∪ B₂, S.I x z ∨ S.I z x → x ∈ B₁ := by
    rintro x (hx | hx) hi
    · exact hx
    · refine hC ⟨?_, h₂ hx⟩
      rcases hi with hi | hi
      · exact ((h.inc x (.inr (h₂ hx)) z (.inl hz) hi).resolve_right fun h' => hz₂ h'.2).1
      · exact ((h.inc z (.inl hz) x (.inr (h₂ hx)) hi).resolve_right fun h' => hz₂ h'.1).2
  refine ⟨fun T hT hi => h₁.line z hz hz' T (fun x hx => key x (hT hx) (.inl (hi x hx))) hi,
    fun F hF => ?_⟩
  rw [← load_cut fun l hl hi => key l (hF hl) (.inr hi)]
  exact h₁.point z hz hz' _ (coe_cut_subset F B₁)

/-- The union of closed subsets of the two sets is closed if both contain the intersection. -/
theorem Glued.closedIn_union (h : S.Glued A₁ A₂) {B₁ B₂ : Set Ω} (h₁ : S.ClosedIn A₁ B₁)
    (h₂ : S.ClosedIn A₂ B₂) (hC₁ : A₁ ∩ A₂ ⊆ B₁) (hC₂ : A₁ ∩ A₂ ⊆ B₂) :
    S.ClosedIn (A₁ ∪ A₂) (B₁ ∪ B₂) := by
  have key : ∀ z ∈ A₁ ∪ A₂, z ∉ B₁ ∪ B₂ →
      (∀ T : Finset Ω, (T : Set Ω) ⊆ B₁ ∪ B₂ → (∀ x ∈ T, S.I x z) → #T < N (S.lev z)) ∧
        ∀ F : Finset Ω, (F : Set Ω) ⊆ B₁ ∪ B₂ → S.load F z ≤ a := by
    rintro z (hz | hz) hz'
    · exact h.not_forced h₁ h₂.subset hC₁ hz fun h' => hz' (.inl h')
    · rw [Set.union_comm B₁ B₂]
      exact h.symm.not_forced h₂ h₁.subset (Set.inter_comm A₁ A₂ ▸ hC₂) hz fun h' => hz' (.inr h')
  exact ⟨Set.union_subset_union h₁.subset h₂.subset, fun l hl hl' => (key l hl hl').1,
    fun x hx hx' => (key x hx hx').2⟩

/-! ### Strong sets in the glued structure -/

/-- If no line in `F` passes through a point of `U`, then the points of `U` pay nothing for `F`, and
the lines in `F` give no discount for edges at these points. -/
private theorem incs_discs_eq_zero {U F : Finset Ω} (h : ∀ x ∈ U, ∀ l ∈ F, ¬ S.I x l)
    (W : Finset Ω) : S.incs U F = 0 ∧ S.discs U W F = 0 := by
  refine ⟨sum_eq_zero fun x hx => sum_eq_zero fun l hl => inc_eq_zero (h x hx l hl),
    sum_eq_zero fun x hx => sum_eq_zero fun y _ => ?_⟩
  have : S.support F x y = 0 := sum_eq_zero fun l hl => ite_eq_right fun hi => h x hx l hl hi.1
  rw [this, ite_self]

/-- Let `C ⊆ D ⊆ A₂`. If a finite set `X` is compared with its part in `A₁ ∪ D`, then the difference
of the predimensions is the same as for the traces of these two sets on `A₂`, except for the prices
of the edges between `X \ (A₁ ∪ D)` and `X \ A₂`. -/
private theorem Glued.δ_add_δ [DecidableEq Ω] (h : S.Glued A₁ A₂) (hD : D ⊆ A₂) (hC : A₁ ∩ A₂ ⊆ D)
    {X : Finset Ω} (hX : (X : Set Ω) ⊆ A₁ ∪ A₂) :
    S.δ X + S.δ (cut (cut X A₂) D) = S.δ (cut X A₂) + S.δ (cut X (A₁ ∪ D)) -
      ∑ x ∈ cut X A₂ \ cut X (A₁ ∪ D), ∑ y ∈ cut X (A₁ ∪ D) \ cut X A₂, S.price X x y := by
  have hU : cut X A₂ ∪ cut X (A₁ ∪ D) = X := by
    ext x
    simp only [mem_union, mem_cut, Set.mem_union]
    refine ⟨fun h' => h'.elim (fun h => h.1) fun h => h.1, fun hx => ?_⟩
    rcases hX hx with h' | h'
    exacts [.inr ⟨hx, .inl h'⟩, .inl ⟨hx, h'⟩]
  have hI : cut X A₂ ∩ cut X (A₁ ∪ D) = cut (cut X A₂) D := by
    ext x
    simp only [mem_inter, mem_cut, Set.mem_union]
    exact ⟨fun h' => ⟨h'.1, h'.2.2.elim (fun h₁ => hC ⟨h₁, h'.1.2⟩) id⟩,
      fun h' => ⟨h'.1, h'.1.1, .inr h'.2⟩⟩
  -- there are no incidences between the two differences
  have hP : ∀ x ∈ cut X A₂ \ cut X (A₁ ∪ D), x ∈ A₂ ∧ x ∉ A₁ := by
    intro x hx
    simp only [mem_sdiff, mem_cut, Set.mem_union, not_and, not_or] at hx
    exact ⟨hx.1.2, (hx.2 hx.1.1).1⟩
  have hQ : ∀ y ∈ cut X (A₁ ∪ D) \ cut X A₂, y ∈ A₁ ∧ y ∉ A₂ := by
    intro y hy
    simp only [mem_sdiff, mem_cut, Set.mem_union, not_and] at hy
    exact ⟨hy.1.2.elim id fun h' => absurd (hD h') (hy.2 hy.1.1), hy.2 hy.1.1⟩
  have h₁ : ∀ x ∈ cut X A₂ \ cut X (A₁ ∪ D), ∀ l ∈ cut X (A₁ ∪ D) \ cut X A₂, ¬ S.I x l :=
    fun x hx l hl hi => (h.inc x (.inr (hP x hx).1) l (.inl (hQ l hl).1) hi).elim
      (fun h' => (hP x hx).2 h'.1) fun h' => (hQ l hl).2 h'.2
  have h₂ : ∀ x ∈ cut X (A₁ ∪ D) \ cut X A₂, ∀ l ∈ cut X A₂ \ cut X (A₁ ∪ D), ¬ S.I x l :=
    fun x hx l hl hi => (h.inc x (.inl (hQ x hx).1) l (.inr (hP l hl).1) hi).elim
      (fun h' => (hP l hl).2 h'.2) fun h' => (hQ x hx).2 h'.1
  have key := S.δ_union_add_δ_inter (cut X A₂) (cut X (A₁ ∪ D))
  rw [hU, hI, (incs_discs_eq_zero h₁ ∅).1, (incs_discs_eq_zero h₂ ∅).1, (incs_discs_eq_zero h₁ _).2,
    (incs_discs_eq_zero h₂ _).2, (incs_discs_eq_zero h₁ _).2, (incs_discs_eq_zero h₂ _).2] at key
  linarith

/-- **Strong sets in the glued structure.** -/
theorem Glued.strongIn_union (h : S.Glued A₁ A₂) (hD : S.StrongIn A₂ D) (hC : A₁ ∩ A₂ ⊆ D) :
    S.StrongIn (A₁ ∪ A₂) (A₁ ∪ D) := by
  classical
  refine ⟨h.closedIn_union (closedIn_self A₁) hD.closed Set.inter_subset_left hC,
    fun X hX hXJ => ?_⟩
  -- the edges between the two sets cost little
  obtain ⟨F, hF, hFX, hprice⟩ := exists_sum_price_le (P := cut X A₂ \ cut X (A₁ ∪ D))
    (Q := cut X (A₁ ∪ D) \ cut X A₂) hX (sdiff_subset.trans (cut_subset X _))
    (Set.inter_subset_left.trans Set.subset_union_left : A₁ ∩ A₂ ⊆ A₁ ∪ A₂) (by
      intro x hx y hy hR i hi
      simp only [mem_sdiff, mem_cut, Set.mem_union, not_and, not_or] at hx hy
      have hy₁ : y ∈ A₁ := hy.1.2.elim id fun h' => absurd (hD.subset h') (hy.2 hy.1.1)
      obtain ⟨l, hl, h₁, h₂, h₃⟩ := h.adj y hy₁ (hy.2 hy.1.1) x hx.1.2 (hx.2 hx.1.1).1
        (S.R_symm hR) i hi
      exact ⟨l, hl, h₁, h₃, h₂⟩)
  -- the elements of the second set outside `D` increase the predimension
  have hX₂ : S.ClosedIn A₂ (cut X A₂ : Finset Ω) := by
    rw [coe_cut]
    exact hX.inter_right Set.subset_union_right
  have hgain := h.good₂.gain_load hD hX₂ (hF.trans hC) (hFX.mono_right (cut_subset X A₂))
  have hsd : cut X A₂ \ cut (cut X A₂) D = cut X A₂ \ cut X (A₁ ∪ D) := by
    ext x
    simp only [mem_sdiff, mem_cut, Set.mem_union]
    refine and_congr_right fun hx => not_congr ⟨fun h' => ⟨hx.1, .inr h'.2⟩, fun h' => ⟨hx, ?_⟩⟩
    exact h'.2.elim (fun h₁ => hC ⟨h₁, hx.2⟩) id
  have hlt : S.δ (cut (cut X A₂) D) < S.δ (cut X A₂) := by
    refine hD.gain _ hX₂ fun hsub => hXJ fun x hx => ?_
    rcases hX.subset hx with h' | h'
    · exact .inl h'
    · exact .inr (hsub (mem_coe.2 (mem_cut.2 ⟨hx, h'⟩)))
  have key := h.δ_add_δ hD.subset hC hX.subset
  rw [hsd] at hgain
  linarith

theorem Glued.strongIn_left (h : S.Glued A₁ A₂) : S.StrongIn (A₁ ∪ A₂) A₁ := by
  have := h.strongIn_union h.strong₂ subset_rfl
  rwa [Set.union_eq_self_of_subset_right Set.inter_subset_left] at this

theorem Glued.strongIn_right (h : S.Glued A₁ A₂) : S.StrongIn (A₁ ∪ A₂) A₂ :=
  Set.union_comm A₁ A₂ ▸ h.symm.strongIn_left

/-! ### Unions of sparse sets -/

/-- In a closed `2`-sparse subset `B` of `V`, the bound for the loads that exceed `a` also holds for
finite sets of lines that are not contained in `B`. -/
private theorem Sparse.sum_excess_le_of_closedIn {V B : Set Ω} (h : S.Sparse 2 B)
    (hB : S.ClosedIn V B) {F A : Finset Ω} (hF : (F : Set Ω) ⊆ V) (hA : (A : Set Ω) ⊆ B) :
    ∑ x ∈ A, max (S.load F x - a) 0 ≤ 2 * ∑ l ∈ F, S.cap l := by
  classical
  have h₁ := h (cut F B) A (coe_cut_subset F B) hA
  -- a line outside `B` passes through few points of `A`
  have h₂ : ∀ l ∈ F \ cut F B, #(S.ptsOn A l) * c (S.lev l) ≤ S.cap l := by
    intro l hl
    rw [cap]
    split_ifs with h0
    · rw [ptsOn_of_lev h0, card_empty, Nat.cast_zero, zero_mul]
    · have hlB : l ∉ B := fun h' => (mem_sdiff.1 hl).2 (mem_cut.2 ⟨(mem_sdiff.1 hl).1, h'⟩)
      have := hB.line l (hF (mem_sdiff.1 hl).1) hlB (S.ptsOn A l)
        (fun x hx => hA (mem_ptsOn.1 hx).1) fun x hx => (mem_ptsOn.1 hx).2
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this.le) (c_pos _).le
  have h₃ : S.incs A (F \ cut F B) ≤ ∑ l ∈ F \ cut F B, S.cap l := by
    rw [incs_eq_sum]
    exact sum_le_sum h₂
  have h₄ : ∑ x ∈ A, max (S.load F x - a) 0 ≤
      ∑ x ∈ A, max (S.load (cut F B) x - a) 0 + S.incs A (F \ cut F B) := by
    rw [incs, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have e : S.load (F \ cut F B) x + S.load (cut F B) x = S.load F x := sum_sdiff (cut_subset F B)
    have := S.load_nonneg (F \ cut F B) x
    refine max_le ?_ ?_
    · linarith [le_max_left (S.load (cut F B) x - a) 0]
    · linarith [le_max_right (S.load (cut F B) x - a) 0]
  have h₅ : ∑ l ∈ F \ cut F B, S.cap l + ∑ l ∈ cut F B, S.cap l = ∑ l ∈ F, S.cap l :=
    sum_sdiff (cut_subset F B)
  linarith [S.incs_nonneg A (F \ cut F B)]

/-- The union of two closed `2`-sparse sets is `4`-sparse. -/
theorem Sparse.union {B₁ B₂ : Set Ω} (h₁ : S.Sparse 2 B₁) (h₂ : S.Sparse 2 B₂)
    (hB₁ : S.ClosedIn (B₁ ∪ B₂) B₁) (hB₂ : S.ClosedIn (B₁ ∪ B₂) B₂) : S.Sparse 4 (B₁ ∪ B₂) := by
  classical
  intro F A hF hA
  have k₁ := h₁.sum_excess_le_of_closedIn hB₁ hF (coe_cut_subset A B₁)
  have k₂ := h₂.sum_excess_le_of_closedIn hB₂ (A := A \ cut A B₁) hF fun x hx => by
    have hx := mem_sdiff.1 (mem_coe.1 hx)
    exact (hA hx.1).resolve_left fun h' => hx.2 (mem_cut.2 ⟨hx.1, h'⟩)
  have k₃ : ∑ x ∈ A \ cut A B₁, max (S.load F x - a) 0 + ∑ x ∈ cut A B₁, max (S.load F x - a) 0 =
    ∑ x ∈ A, max (S.load F x - a) 0 := sum_sdiff (cut_subset A B₁)
  linarith

/-! ### The lower bound for the predimension -/

/-- **The lower bound.** Suppose that every closed set `X` has a part `Y` with at least half of the
points of `X` that satisfies the lower bound, and that `Y = X` or `δ Y < δ X`. Then every closed set
satisfies the lower bound. If `X` has fewer than `N 1` points, then the condition on the number of
points of `Y` is not needed. This is the place where it matters that the function `f` grows
slowly. -/
theorem f_le_δ_of_part {V : Set Ω} (hV : S.Sparse 4 V)
    (h : ∀ X : Finset Ω, S.ClosedIn V X → ∃ Y ⊆ X, (Y = X ∨ S.δ Y < S.δ X) ∧
      f #(S.pts Y) ≤ S.δ Y ∧ (N 1 ≤ #(S.pts X) → #(S.pts X) ≤ 2 * #(S.pts Y)))
    {X : Finset Ω} (hX : S.ClosedIn V X) : f #(S.pts X) ≤ S.δ X := by
  -- we may assume that every line of `X` passes through many points of `X`
  obtain ⟨X', -, -, hX', hpts, hδ, hl⟩ := exists_reduced hX (empty_subset X)
  have hle : S.δ X' ≤ S.δ X := by
    by_cases e : X' = X
    · rw [e]
    · exact (hδ e).le
  rw [← hpts]
  refine le_trans ?_ hle
  obtain ⟨Y, hY, hYX, hfY, hcard⟩ := h X' hX'
  rcases hYX with rfl | hlt
  · exact hfY
  have h0 : 0 ≤ S.δ Y := (f_nonneg _).trans hfY
  by_cases ht : #(S.pts X') < N 1
  · rw [f_eq_zero ht]
    exact h0.trans hlt.le
  rw [not_lt] at ht
  -- the number `m` with `N m ≤ #(S.pts X') < N (m + 1)`
  have ht1 : 1 ≤ #(S.pts X') := (N_pos 1).trans_le ht
  set m := Nat.findGreatest (fun m => N m ≤ #(S.pts X')) #(S.pts X')
  have h₁ : N m ≤ #(S.pts X') := Nat.findGreatest_spec (P := fun m => N m ≤ #(S.pts X')) ht1 ht
  have hm0 : m ≠ 0 := by
    have : 1 ≤ m := Nat.le_findGreatest ht1 ht
    omega
  have h₂ : #(S.pts X') < N (m + 1) := by
    by_contra hcon
    rw [not_lt] at hcon
    have : m + 1 ≤ m := Nat.le_findGreatest ((lt_N (m + 1)).le.trans hcon) hcon
    omega
  have h₃ := gap (hV.mono le_rfl hX'.subset) (h0.trans hlt.le)
    (fun l hl' h0 => hl l hl' (notMem_empty l) h0) hm0 h₂ hY hlt
  linarith [f_le hm0 h₁ h₂ (hcard ht)]

/-- The trace `Y` of a closed set `X` on a good strong set satisfies the lower bound, and `Y = X` or
`δ Y < δ X`. -/
private theorem StrongIn.cut_spec {V B : Set Ω} (hB : S.StrongIn V B) (hB' : S.Good B)
    {X : Finset Ω} (hX : S.ClosedIn V X) :
    (cut X B = X ∨ S.δ (cut X B) < S.δ X) ∧ f #(S.pts (cut X B)) ≤ S.δ (cut X B) := by
  refine ⟨?_, hB'.low _ ?_⟩
  · by_cases hsub : (X : Set Ω) ⊆ B
    · exact .inl (cut_eq_self hsub)
    · exact .inr (hB.gain X hX hsub)
  · rw [coe_cut]
    exact hX.inter_right hB.subset

/-- The glued structure is good if every finite subset lies in a finite closed set. -/
theorem Glued.good_of_exists_closed (h : S.Glued A₁ A₂)
    (hZ : ∀ X : Finset Ω, (X : Set Ω) ⊆ A₁ ∪ A₂ → ∃ Z : Finset Ω, X ⊆ Z ∧ S.ClosedIn (A₁ ∪ A₂) Z) :
    S.Good (A₁ ∪ A₂) := by
  classical
  have h₄ : S.Sparse 4 (A₁ ∪ A₂) :=
    h.good₁.sparse.union h.good₂.sparse h.strongIn_left.closed h.strongIn_right.closed
  have hlow : ∀ X : Finset Ω, S.ClosedIn (A₁ ∪ A₂) X → f #(S.pts X) ≤ S.δ X := by
    refine fun X hX => f_le_δ_of_part h₄ (fun X hX => ?_) hX
    -- one of the two sets contains at least half of the points
    have hc : #(S.pts X) ≤ #(S.pts (cut X A₁)) + #(S.pts (cut X A₂)) := by
      refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      simp only [mem_union, mem_pts, mem_cut] at hx ⊢
      exact (hX.subset hx.1).imp (fun h' => ⟨⟨hx.1, h'⟩, hx.2⟩) fun h' => ⟨⟨hx.1, h'⟩, hx.2⟩
    rcases le_total #(S.pts (cut X A₁)) #(S.pts (cut X A₂)) with h' | h'
    · obtain ⟨h₁, h₂⟩ := h.strongIn_right.cut_spec h.good₂ hX
      exact ⟨cut X A₂, cut_subset X A₂, h₁, h₂, fun _ => by omega⟩
    · obtain ⟨h₁, h₂⟩ := h.strongIn_left.cut_spec h.good₁ hX
      exact ⟨cut X A₁, cut_subset X A₁, h₁, h₂, fun _ => by omega⟩
  exact ⟨h₄.improve hZ fun X hX => (f_nonneg _).trans (hlow X hX), hlow, hZ⟩

/-! ### Finite closed supersets -/

/-- If the intersection is finite, then every finite subset lies in a finite closed set. -/
theorem Glued.exists_closed_of_finite (h : S.Glued A₁ A₂) (hC : (A₁ ∩ A₂).Finite) (X : Finset Ω)
    (hX : (X : Set Ω) ⊆ A₁ ∪ A₂) : ∃ Z : Finset Ω, X ⊆ Z ∧ S.ClosedIn (A₁ ∪ A₂) Z := by
  classical
  obtain ⟨X₁, h₁, h₁'⟩ := h.good₁.exists_closed (cut X A₁ ∪ hC.toFinset) (by
    rw [coe_union, hC.coe_toFinset]
    exact Set.union_subset (coe_cut_subset X A₁) Set.inter_subset_left)
  obtain ⟨X₂, h₂, h₂'⟩ := h.good₂.exists_closed (cut X A₂ ∪ hC.toFinset) (by
    rw [coe_union, hC.coe_toFinset]
    exact Set.union_subset (coe_cut_subset X A₂) Set.inter_subset_right)
  refine ⟨X₁ ∪ X₂, fun x hx => ?_, ?_⟩
  · rcases hX hx with h' | h'
    · exact mem_union_left _ (h₁ (mem_union_left _ (mem_cut.2 ⟨hx, h'⟩)))
    · exact mem_union_right _ (h₂ (mem_union_left _ (mem_cut.2 ⟨hx, h'⟩)))
  · rw [coe_union]
    exact h.closedIn_union h₁' h₂' (fun x hx => h₁ (mem_union_right _ (hC.mem_toFinset.2 hx)))
      fun x hx => h₂ (mem_union_right _ (hC.mem_toFinset.2 hx))

/-- **Finite closed supersets.** Every finite subset of the glued structure lies in a finite closed
set, also if the intersection of the two sets is infinite. -/
theorem Glued.exists_closed (h : S.Glued A₁ A₂) (X : Finset Ω) (hX : (X : Set Ω) ⊆ A₁ ∪ A₂) :
    ∃ Z : Finset Ω, X ⊆ Z ∧ S.ClosedIn (A₁ ∪ A₂) Z := by
  classical
  obtain ⟨K, hK⟩ := exists_bound (#X + X.sup S.lev)
  refine exists_closed_of_spans hX K fun X' hX' hs => ?_
  -- a finite strong subset `C₀` of the intersection that contains all common elements of `X'`
  have hC : S.Good (A₁ ∩ A₂) := h.good₁.mono h.strong₁.closed
  obtain ⟨C₀, hC₀, hC₀'⟩ : ∃ C₀ : Finset Ω, S.StrongIn (A₁ ∩ A₂) C₀ ∧ cut X' (A₁ ∩ A₂) ⊆ C₀ :=
    ⟨_, hC.strongIn_hull (coe_cut_subset X' _), hC.subset_hull (coe_cut_subset X' _)⟩
  have hC₁ : (C₀ : Set Ω) ⊆ A₁ := hC₀.subset.trans Set.inter_subset_left
  have hC₂ : (C₀ : Set Ω) ⊆ A₂ := hC₀.subset.trans Set.inter_subset_right
  -- we glue `A₁` and a copy of `A₂` over `C₀`
  obtain ⟨S', i₁, i₂, hI, hR⟩ := exists_copies S A₁ A₂ C₀
  have e := inl_image_inter_copyMap_image hC₁ hC₂
  have e' : copyMap (C₀ : Set Ω) '' C₀ = Sum.inl '' (C₀ : Set Ω) :=
    Set.image_congr fun z hz => copyMap_of_mem hz
  have hg : S'.Glued (Sum.inl '' A₁) (copyMap (C₀ : Set Ω) '' A₂) :=
    { good₁ := (i₁.good_image subset_rfl).2 h.good₁
      good₂ := (i₂.good_image subset_rfl).2 h.good₂
      strong₁ := by
        rw [e]
        exact (i₁.strongIn_image subset_rfl hC₁).2 (h.strong₁.trans hC₀)
      strong₂ := by
        rw [e, ← e']
        exact (i₂.strongIn_image subset_rfl hC₂).2 (h.strong₂.trans hC₀)
      inc := fun x _ l _ hi => hI x l hi
      adj := fun x _ hx y _ hy hxy =>
        ((hR x y hxy).elim (fun h' => hy h'.2) fun h' => hx h'.1).elim }
  have hV := hg.good_of_exists_closed
    (hg.exists_closed_of_finite (by rw [e]; exact C₀.finite_toSet.image _))
  -- the map from `X'` into the new structure; it preserves incidences by the choice of `C₀`
  let j : Ω → Ω ⊕ Ω := fun z => if z ∈ A₁ then .inl z else .inr z
  have hj₁ : ∀ z ∈ A₁, j z = .inl z := fun z hz => ite_eq_left hz
  have hj₂ : ∀ z ∈ X', z ∈ A₂ → j z = copyMap (C₀ : Set Ω) z := by
    intro z hz hz₂
    by_cases hz₁ : z ∈ A₁
    · rw [hj₁ z hz₁, copyMap_of_mem (mem_coe.2 (hC₀' (mem_cut.2 ⟨hz, hz₁, hz₂⟩)))]
    · rw [copyMap_of_notMem fun hz' => hz₁ (hC₁ hz')]
      exact ite_eq_right hz₁
  have hjinj : Function.Injective j := by
    refine Function.LeftInverse.injective (g := Sum.elim id id) fun z => ?_
    by_cases hz : z ∈ A₁
    · rw [hj₁ z hz, Sum.elim_inl, id]
    · rw [show j z = .inr z from ite_eq_right hz, Sum.elim_inr, id]
  have hjV : ∀ z ∈ X', j z ∈ Sum.inl '' A₁ ∪ copyMap (C₀ : Set Ω) '' A₂ := by
    intro z hz
    rcases hX' hz with h' | h'
    · exact .inl ⟨z, h', (hj₁ z h').symm⟩
    · exact .inr ⟨z, h', (hj₂ z hz h').symm⟩
  have hjlev : ∀ z ∈ X', S'.lev (j z) = S.lev z := by
    intro z hz
    rcases hX' hz with h' | h'
    · rw [hj₁ z h', i₁.lev z h']
    · rw [hj₂ z hz h', i₂.lev z h']
  have hjI : ∀ x ∈ X', ∀ l ∈ X', S.I x l → S'.I (j x) (j l) := by
    intro x hx l hl hi
    rcases h.inc x (hX' hx) l (hX' hl) hi with h' | h'
    · rw [hj₁ x h'.1, hj₁ l h'.2]
      exact (i₁.inc x h'.1 l h'.2).2 hi
    · rw [hj₂ x hx h'.1, hj₂ l hl h'.2]
      exact (i₂.inc x h'.1 l h'.2).2 hi
  -- the hull of the image of `X` contains the image of `X'`, and its size is bounded
  have hXV : ((X.image j : Finset (Ω ⊕ Ω)) : Set (Ω ⊕ Ω)) ⊆
      Sum.inl '' A₁ ∪ copyMap (C₀ : Set Ω) '' A₂ := by
    rw [coe_image]
    rintro _ ⟨x, hx, rfl⟩
    exact hjV x (hs.1 hx)
  refine (hs.card_le hjinj.injOn hjV hjlev hjI (hV.strongIn_hull hXV).closed fun x hx =>
    hV.subset_hull hXV (mem_image_of_mem j hx)).trans (hK S' _ (X.image j) hV hXV ?_ ?_).1
  · exact card_image_le.trans (Nat.le_add_right _ _)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [hjlev x (hs.1 hx)]
    exact (le_sup (f := S.lev) hx).trans (Nat.le_add_left _ _)

/-- **Gluing.** The glued structure is good. -/
theorem Glued.good (h : S.Glued A₁ A₂) : S.Good (A₁ ∪ A₂) :=
  h.good_of_exists_closed h.exists_closed

/-! ### Adding a point -/

/-- Let `V` be a finite good set and `x` a point. If `V` is strong in `insert x V`, then this larger
set is good, too. -/
theorem good_insert [DecidableEq Ω] {V : Finset Ω} {x : Ω} (hV : S.Good (V : Set Ω))
    (hx : S.lev x = 0) (h : S.StrongIn (insert x V : Finset Ω) (V : Set Ω)) :
    S.Good (insert x V : Finset Ω) := by
  by_cases hxV : x ∈ V
  · rwa [insert_eq_of_mem hxV]
  have hmem : ∀ y ∈ ((insert x V : Finset Ω) : Set Ω), y ≠ x → y ∈ (V : Set Ω) :=
    fun y hy hyx => (mem_insert.1 (mem_coe.1 hy)).resolve_left hyx
  -- the new point is not a line, and its load is at most `a`
  have hsum : ∀ (F : Finset Ω) (g : Ω → ℝ), g x = 0 → ∑ l ∈ F.erase x, g l = ∑ l ∈ F, g l := by
    refine fun F g hg => sum_subset (erase_subset x F) fun l hl hl' => ?_
    have : l = x := by
      by_contra hne
      exact hl' (mem_erase.2 ⟨hne, hl⟩)
    rw [this, hg]
  have h₂ : S.Sparse 2 (insert x V : Finset Ω) := by
    intro F A hF hA
    have hF' : ((F.erase x : Finset Ω) : Set Ω) ⊆ V := fun l hl =>
      hmem l (hF (mem_of_mem_erase (mem_coe.1 hl))) (ne_of_mem_erase (mem_coe.1 hl))
    have e : ∀ y, S.load (F.erase x) y = S.load F y := fun y => hsum F _ (inc_of_lev hx y)
    have k := hV.sparse (F.erase x) (A.erase x) hF' fun y hy =>
      hmem y (hA (mem_of_mem_erase (mem_coe.1 hy))) (ne_of_mem_erase (mem_coe.1 hy))
    simp only [e] at k
    rwa [hsum F _ (ite_eq_left hx), hsum A] at k
    rw [← e x]
    exact max_eq_right (sub_nonpos.2 (h.closed.point x (mem_coe.2 (mem_insert_self x V))
      (fun h' => hxV (mem_coe.1 h')) _ hF'))
  refine ⟨h₂, fun X hX => f_le_δ_of_part (h₂.mono (by norm_num) subset_rfl) (fun X hX => ?_) hX,
    fun X hX => ⟨insert x V, coe_subset.1 hX, closedIn_self _⟩⟩
  -- the part in `V` contains all points of `X` except for at most one
  obtain ⟨h₃, h₄⟩ := h.cut_spec hV hX
  refine ⟨cut X V, cut_subset X V, h₃, h₄, fun hN => ?_⟩
  have k₁ : S.pts X ⊆ insert x (S.pts (cut X V)) := by
    intro y hy
    by_cases hyx : y = x
    · exact mem_insert.2 (.inl hyx)
    · have hy := mem_pts.1 hy
      exact mem_insert_of_mem (mem_pts.2 ⟨mem_cut.2 ⟨hy.1, hmem y (hX.subset hy.1) hyx⟩, hy.2⟩)
  have k₂ := (card_le_card k₁).trans (card_insert_le _ _)
  have k₃ := two_le_N one_ne_zero
  omega

end Str

end P0111
