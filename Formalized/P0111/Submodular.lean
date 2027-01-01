module

public import Formalized.P0111.Closing
import Mathlib.Algebra.BigOperators.Field

/-!
# P0111: submodularity on closed sets

If `X` and `Y` are finite closed subsets of a sparse set, then `X ∪ Y` is contained in a closed set
`Z` with `δ Z + δ (X ∩ Y) ≤ δ X + δ Y`. For arbitrary finite sets this is false, because the
discounts have a positive sign. The theorem `Str.submodular` also says what is lost: at least

* half the prices of the incidences between `X \ Y` and `Y \ X`,
* the prices of the edges between `X \ Y` and `Y \ X`, with the discounts for the lines in `X ∪ Y`.

By `Str.submodular_forced` an element that is forced by `X ∪ Y` costs a definite amount, too.

The main step is `Str.δ_union_le`, the inequality for `X ∪ Y` itself. By `Str.δ_union_add_δ_inter`
the incidences between `X \ Y` and `Y \ X` contribute their full price. Half of it pays for the
discounts with the wrong sign, which come from two kinds of edges.

* *Edges inside `X` or inside `Y`* get new discounts from the lines on the other side
  (`Str.discs_side_le`). These lines pass through few points, because `X` and `Y` are closed.
* *Edges between `X \ Y` and `Y \ X`* can have a support in `X ∪ Y` that exceeds their price. The
  excess is smaller than the support in `X \ Y` and than the support in `Y \ X`, and one of these
  two is bounded by a sum over pairs of lines (`Str.late`). This sum is estimated level by level;
  here we use that the set is sparse (`Str.sum_load_level_le`, `Str.sum_late_le`).
-/

@[expose] public section

namespace P0111

open Finset

namespace Str

variable {Ω : Type*} [DecidableEq Ω]

/-- What is lost in the inequality of submodularity because of relations between `X \ Y` and
`Y \ X`. -/
noncomputable def loss (S : Str Ω) (X Y : Finset Ω) : ℝ :=
  (S.incs (X \ Y) (Y \ X) + S.incs (Y \ X) (X \ Y)) / 2 +
    ∑ x ∈ X \ Y, ∑ y ∈ Y \ X, max (S.price (X ∪ Y) x y) 0

variable {S : Str Ω} {V : Set Ω} {X Y : Finset Ω}

theorem loss_nonneg (X Y : Finset Ω) : 0 ≤ S.loss X Y :=
  add_nonneg (div_nonneg (add_nonneg (S.incs_nonneg _ _) (S.incs_nonneg _ _)) two_pos.le)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_right _ _)

omit [DecidableEq Ω] in
theorem inc_le_incs {X F : Finset Ω} {x l : Ω} (hx : x ∈ X) (hl : l ∈ F) :
    S.inc x l ≤ S.incs X F :=
  (single_le_sum (f := S.inc x) (fun l _ => S.inc_nonneg x l) hl).trans
    (single_le_sum (f := S.load F) (fun x _ => S.load_nonneg F x) hx)

/-- An incidence between `X \ Y` and `Y \ X` contributes at least half its price. -/
theorem le_loss_of_inc {x l : Ω} (h : S.I x l)
    (hxl : (x ∈ X \ Y ∧ l ∈ Y \ X) ∨ (x ∈ Y \ X ∧ l ∈ X \ Y)) : c (S.lev l) / 2 ≤ S.loss X Y := by
  have h₀ : 0 ≤ ∑ x ∈ X \ Y, ∑ y ∈ Y \ X, max (S.price (X ∪ Y) x y) 0 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_right _ _
  have h₁ := S.incs_nonneg (X \ Y) (Y \ X)
  have h₂ := S.incs_nonneg (Y \ X) (X \ Y)
  rw [← inc_eq h, loss]
  rcases hxl with ⟨hx, hl⟩ | ⟨hx, hl⟩ <;> linarith [inc_le_incs (S := S) hx hl]

/-- An edge between `X \ Y` and `Y \ X` contributes at least its price. -/
theorem le_loss_of_adj {x y : Ω} (hx : x ∈ X \ Y) (hy : y ∈ Y \ X) (h : S.R x y) :
    θ 1 - S.support (X ∪ Y) x y ≤ S.loss X Y := by
  have h₁ := S.incs_nonneg (X \ Y) (Y \ X)
  have h₂ := S.incs_nonneg (Y \ X) (X \ Y)
  have h₃ : max (S.price (X ∪ Y) x y) 0 ≤ ∑ y ∈ Y \ X, max (S.price (X ∪ Y) x y) 0 :=
    single_le_sum (f := fun y => max (S.price (X ∪ Y) x y) 0) (fun _ _ => le_max_right _ _) hy
  have h₄ : ∑ y ∈ Y \ X, max (S.price (X ∪ Y) x y) 0 ≤
      ∑ x ∈ X \ Y, ∑ y ∈ Y \ X, max (S.price (X ∪ Y) x y) 0 :=
    single_le_sum (f := fun x => ∑ y ∈ Y \ X, max (S.price (X ∪ Y) x y) 0)
      (fun _ _ => sum_nonneg fun _ _ => le_max_right _ _) hx
  have h₅ : S.price (X ∪ Y) x y = θ 1 - S.support (X ∪ Y) x y := by simp [price, h]
  rw [loss]
  linarith [le_max_left (S.price (X ∪ Y) x y) 0]

/-- The union of two closed sets is thin. -/
theorem thin_union (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y) : S.Thin V (X ∪ Y) := by
  intro l hl hl'
  rw [mem_union, not_or] at hl'
  have h₁ := (closedIn_coe_iff.1 hX).2.1 l hl hl'.1
  have h₂ := (closedIn_coe_iff.1 hY).2.1 l hl hl'.2
  have h₃ : S.ptsOn (X ∪ Y) l ⊆ S.ptsOn X l ∪ S.ptsOn Y l := by
    intro x
    simp only [mem_union, mem_ptsOn]
    tauto
  have h₄ := (card_le_card h₃).trans (card_union_le _ _)
  omega

/-! ### Edges on one side -/

omit [DecidableEq Ω] in
/-- The discounts that the line `l` through `x` gives to edges between `x` and points of `W`. -/
theorem sum_disc {x l : Ω} (h : S.I x l) (W : Finset Ω) :
    ∑ y ∈ W, S.disc x y l = #(S.ptsOn W l) * ε (S.lev l) := by
  classical
  rw [ptsOn, card_filter, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : S.I y l <;> simp [disc, h, hy]

omit [DecidableEq Ω] in
/-- If the line `l` outside the closed set `X` passes through `x`, then the discounts for `l` that
the points of `X` can get together with `x` are a small part of the price of the incidence. -/
theorem sum_disc_le (hX : S.ClosedIn V X) {l : Ω} (hl : l ∈ V) (hl' : l ∉ X) (x : Ω) :
    ∑ y ∈ X, S.disc x y l ≤ S.inc x l / 100 := by
  by_cases hx : S.I x l
  · have h₂ : (#(S.ptsOn X l) : ℝ) ≤ N (S.lev l) :=
      Nat.cast_le.2 ((closedIn_coe_iff.1 hX).2.1 l hl hl').le
    have h₃ : (1 : ℝ) ≤ N (S.lev l) := Nat.one_le_cast.2 (N_pos _)
    have h₄ := sq_N_mul_ε_le (S.I_right hx)
    have h₅ := ε_pos (S.lev l)
    rw [sum_disc hx, inc_eq hx]
    nlinarith [mul_le_mul_of_nonneg_right h₂ h₅.le,
      mul_le_mul_of_nonneg_right h₃ (mul_nonneg (zero_le_one.trans h₃) h₅.le)]
  · have h₁ : ∑ y ∈ X, S.disc x y l = 0 := sum_eq_zero fun y _ => by simp [disc, hx]
    rw [h₁, inc_eq_zero hx, zero_div]

omit [DecidableEq Ω] in
/-- The discounts for lines outside the closed set `X` that edges inside `X` can get. -/
theorem discs_side_le (hX : S.ClosedIn V X) {F : Finset Ω} (hF : (F : Set Ω) ⊆ V)
    (hF' : Disjoint X F) (A : Finset Ω) : S.discs A X F ≤ S.incs A F / 100 := by
  classical
  rw [discs, incs, sum_div]
  refine sum_le_sum fun x _ => ?_
  calc ∑ y ∈ X, (if S.R x y then S.support F x y else 0) ≤ ∑ y ∈ X, S.support F x y := by
        refine sum_le_sum fun y _ => ?_
        split_ifs
        exacts [le_rfl, S.support_nonneg F x y]
    _ = ∑ l ∈ F, ∑ y ∈ X, S.disc x y l := sum_comm
    _ ≤ ∑ l ∈ F, S.inc x l / 100 := sum_le_sum fun l hl =>
        sum_disc_le hX (hF hl) (disjoint_right.1 hF' hl) x
    _ = S.load F x / 100 := by rw [load, sum_div]

/-! ### Edges between the two sides -/

open scoped Classical in
/-- The discounts that `x` and `y` get from those lines `l` of `F` for which some line of `G`
through both points has at most the level of `l`. -/
noncomputable def late (S : Str Ω) (F G : Finset Ω) (x y : Ω) : ℝ :=
  ∑ l ∈ F with ∃ l' ∈ G, S.I x l' ∧ S.I y l' ∧ S.lev l' ≤ S.lev l, S.disc x y l

omit [DecidableEq Ω] in
theorem late_nonneg (F G : Finset Ω) (x y : Ω) : 0 ≤ S.late F G x y :=
  sum_nonneg fun l _ => S.disc_nonneg x y l

omit [DecidableEq Ω] in
theorem late_comm (F G : Finset Ω) (x y : Ω) : S.late F G x y = S.late F G y x := by
  classical
  rw [late, late]
  refine sum_congr (filter_congr fun l _ => ?_) fun l _ => S.disc_comm x y l
  exact ⟨fun ⟨l', h, h₁, h₂, h₃⟩ => ⟨l', h, h₂, h₁, h₃⟩,
    fun ⟨l', h, h₁, h₂, h₃⟩ => ⟨l', h, h₂, h₁, h₃⟩⟩

omit [DecidableEq Ω] in
theorem support_le_late {F G : Finset Ω} {x y : Ω} (h : ∀ l ∈ F, S.I x l → S.I y l →
    ∃ l' ∈ G, S.I x l' ∧ S.I y l' ∧ S.lev l' ≤ S.lev l) : S.support F x y ≤ S.late F G x y := by
  classical
  rw [late, sum_filter]
  refine sum_le_sum fun l hl => ?_
  split_ifs with h'
  · exact le_rfl
  · refine le_of_eq ?_
    have : ¬ (S.I x l ∧ S.I y l) := fun h'' => h' (h l hl h''.1 h''.2)
    simp [disc, this]

omit [DecidableEq Ω] in
/-- One of the two supports of `x` and `y` in `F` and in `G` is counted completely: if some line of
`F` through both points has a smaller level than all lines of `G` through both points, then it is
the support in `G`, and otherwise it is the support in `F`. -/
theorem min_support_le (F G : Finset Ω) (x y : Ω) :
    min (S.support F x y) (S.support G x y) ≤ S.late F G x y + S.late G F x y := by
  by_cases h : ∀ l ∈ F, S.I x l → S.I y l → ∃ l' ∈ G, S.I x l' ∧ S.I y l' ∧ S.lev l' ≤ S.lev l
  · exact (min_le_left _ _).trans
      ((support_le_late h).trans (le_add_of_nonneg_right (late_nonneg G F x y)))
  · push Not at h
    obtain ⟨l, hl, hx, hy, h⟩ := h
    exact (min_le_right _ _).trans ((support_le_late fun l' hl' hx' hy' =>
      ⟨l, hl, hx, hy, (h l' hl' hx' hy').le⟩).trans (le_add_of_nonneg_left (late_nonneg F G x y)))

open scoped Classical in
omit [DecidableEq Ω] in
/-- The estimate for one level `i`. We count the incidences between those points of `A` that lie on
a line of `G` of level at most `i` and those lines of `F` of level `i` that pass through a point of
`B`. In a sparse set their number is bounded in terms of the numbers of these points and lines, and
these are bounded by the incidences between `A` and `G` and between `B` and `F`. -/
theorem sum_load_level_le (hV : S.Sparse 4 V) {A B F G : Finset Ω} (hA : (A : Set Ω) ⊆ V)
    (hF : (F : Set Ω) ⊆ V) {i : ℕ} (hi : i ≠ 0) :
    c i * ∑ x ∈ A with ∃ l' ∈ G, S.I x l' ∧ S.lev l' ≤ i,
        S.load {l ∈ F | S.lev l = i ∧ (S.ptsOn B l).Nonempty} x ≤
      4 * N i * (S.incs A G + S.incs B F) := by
  set A' := {x ∈ A | ∃ l' ∈ G, S.I x l' ∧ S.lev l' ≤ i} with hA'
  set F' := {l ∈ F | S.lev l = i ∧ (S.ptsOn B l).Nonempty} with hF'
  have hc := c_pos i
  have hc' := c_le_one hi
  have hN : (1 : ℝ) ≤ N i := Nat.one_le_cast.2 (N_pos i)
  have h₁ : #A' * c i ≤ S.incs A G := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum A' (S.load G) (c i) fun x hx => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => S.load_nonneg G x)
    obtain ⟨-, l', hl', hx', hle⟩ := mem_filter.1 hx
    refine (c_anti hle).trans ?_
    rw [← inc_eq hx']
    exact single_le_sum (f := S.inc x) (fun l _ => S.inc_nonneg x l) hl'
  have h₂ : #F' * c i ≤ S.incs B F := by
    rw [← nsmul_eq_mul, incs_eq_sum]
    refine (card_nsmul_le_sum F' (fun l => #(S.ptsOn B l) * c (S.lev l)) (c i) fun l hl => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun l _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (c_pos _).le)
    obtain ⟨-, rfl, hne⟩ := mem_filter.1 hl
    exact le_mul_of_one_le_left hc.le (Nat.one_le_cast.2 (card_pos.2 hne))
  have h₃ := hV F' A' ((coe_subset.2 (filter_subset _ _)).trans hF)
    ((coe_subset.2 (filter_subset _ _)).trans hA)
  have h₄ : ∑ l ∈ F', S.cap l = #F' * (N i * c i) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨-, rfl, -⟩ := mem_filter.1 hl
    simp [cap, hi]
  have h₅ : ∑ x ∈ A', S.load F' x ≤ #A' * a + ∑ x ∈ A', max (S.load F' x - a) 0 := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by linarith [le_max_left (S.load F' x - a) 0]
  have h₆ : (0 : ℝ) ≤ #A' := Nat.cast_nonneg _
  have h₇ : (0 : ℝ) ≤ #F' * c i := mul_nonneg (Nat.cast_nonneg _) hc.le
  have h₈ : ∑ x ∈ A', S.load F' x ≤ #A' + 4 * N i * (#F' * c i) := by
    rw [h₄] at h₃
    nlinarith [a_lt_one]
  calc c i * ∑ x ∈ A', S.load F' x ≤ c i * (#A' + 4 * N i * (#F' * c i)) :=
        mul_le_mul_of_nonneg_left h₈ hc.le
    _ = #A' * c i + c i * (4 * N i * (#F' * c i)) := by ring
    _ ≤ #A' * c i + 1 * (4 * N i * (#F' * c i)) := by gcongr
    _ ≤ 4 * N i * (#A' * c i) + 4 * N i * (#F' * c i) := by
        nlinarith [mul_nonneg h₆ hc.le]
    _ ≤ 4 * N i * (S.incs A G + S.incs B F) := by
        rw [← mul_add]
        gcongr

open scoped Classical in
omit [DecidableEq Ω] in
/-- The discounts that the lines of one level `i` in `F` give to pairs of a point `y ∈ B` and a
point `x ∈ A` on a line of `G` of level at most `i`. The last factor on the right is the one whose
sum over all levels is small (`sum_cross_le`). -/
theorem sum_disc_level_le (hV : S.Sparse 4 V) {A B F G : Finset Ω} (hA : (A : Set Ω) ⊆ V)
    (hF : (F : Set Ω) ⊆ V) (hB : ∀ l ∈ F, #(S.ptsOn B l) ≤ N (S.lev l)) {i : ℕ} (hi : i ≠ 0) :
    ∑ x ∈ A with ∃ l' ∈ G, S.I x l' ∧ S.lev l' ≤ i, ∑ l ∈ F with S.lev l = i,
        ∑ y ∈ B, S.disc x y l ≤
      (S.incs A G + S.incs B F) / 2 * (8 * ((N i : ℝ) ^ 2 * ε i / c i ^ 2)) := by
  have h : ∀ x, ∑ l ∈ F with S.lev l = i, ∑ y ∈ B, S.disc x y l ≤
      N i * ε i / c i * S.load {l ∈ F | S.lev l = i ∧ (S.ptsOn B l).Nonempty} x := by
    intro x
    rw [load, ← filter_filter, sum_filter (p := fun l => (S.ptsOn B l).Nonempty), mul_sum]
    refine sum_le_sum fun l hl => ?_
    obtain ⟨hlF, rfl⟩ := mem_filter.1 hl
    by_cases hx : S.I x l
    · rw [sum_disc hx, inc_eq hx]
      split_ifs with hne
      · rw [div_mul_cancel₀ _ (c_pos _).ne']
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hB l hlF)) (ε_pos _).le
      · simp [not_nonempty_iff_eq_empty.1 hne]
    · rw [sum_eq_zero fun y _ => by simp [disc, hx], inc_eq_zero hx]
      simp
  have hc := c_pos i
  have hε := ε_pos i
  calc ∑ x ∈ A with ∃ l' ∈ G, S.I x l' ∧ S.lev l' ≤ i, ∑ l ∈ F with S.lev l = i,
        ∑ y ∈ B, S.disc x y l
      ≤ ∑ x ∈ A with ∃ l' ∈ G, S.I x l' ∧ S.lev l' ≤ i,
          N i * ε i / c i * S.load {l ∈ F | S.lev l = i ∧ (S.ptsOn B l).Nonempty} x :=
        sum_le_sum fun x _ => h x
    _ = N i * ε i / c i ^ 2 * (c i * ∑ x ∈ A with ∃ l' ∈ G, S.I x l' ∧ S.lev l' ≤ i,
          S.load {l ∈ F | S.lev l = i ∧ (S.ptsOn B l).Nonempty} x) := by
        rw [← mul_sum]
        field_simp
    _ ≤ N i * ε i / c i ^ 2 * (4 * N i * (S.incs A G + S.incs B F)) :=
        mul_le_mul_of_nonneg_left (sum_load_level_le hV hA hF hi) (by positivity)
    _ = (S.incs A G + S.incs B F) / 2 * (8 * ((N i : ℝ) ^ 2 * ε i / c i ^ 2)) := by ring

omit [DecidableEq Ω] in
/-- The sum over all levels. If every line `l ∈ F` passes through at most `N (lev l)` points of
`B`, then the discounts `late F G x y` for `x ∈ A` and `y ∈ B` add up to a small part of the prices
of the incidences between `A` and `G` and between `B` and `F`. -/
theorem sum_late_le (hV : S.Sparse 4 V) {A B F : Finset Ω} (G : Finset Ω) (hA : (A : Set Ω) ⊆ V)
    (hF : (F : Set Ω) ⊆ V) (hB : ∀ l ∈ F, #(S.ptsOn B l) ≤ N (S.lev l)) :
    ∑ x ∈ A, ∑ y ∈ B, S.late F G x y ≤ (S.incs A G + S.incs B F) / 200 := by
  classical
  have h₁ : ∀ x y, S.late F G x y = ∑ i ∈ Icc 1 (F.sup S.lev), ∑ l ∈ F with S.lev l = i,
      if ∃ l' ∈ G, S.I x l' ∧ S.I y l' ∧ S.lev l' ≤ S.lev l then S.disc x y l else 0 := by
    intro x y
    rw [late, sum_filter, sum_fiberwise_eq_sum_filter, sum_filter_of_ne]
    intro l hl hne
    have h0 : S.lev l ≠ 0 := fun h0 => hne (by rw [disc_of_lev h0, ite_self])
    exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 h0, le_sup hl⟩
  have h₂ : ∀ i, (∑ x ∈ A, ∑ y ∈ B, ∑ l ∈ F with S.lev l = i,
      if ∃ l' ∈ G, S.I x l' ∧ S.I y l' ∧ S.lev l' ≤ S.lev l then S.disc x y l else 0) ≤
      ∑ x ∈ A with ∃ l' ∈ G, S.I x l' ∧ S.lev l' ≤ i, ∑ l ∈ F with S.lev l = i,
        ∑ y ∈ B, S.disc x y l := by
    intro i
    rw [sum_filter]
    refine sum_le_sum fun x _ => ?_
    split_ifs with h
    · rw [sum_comm]
      refine sum_le_sum fun l _ => sum_le_sum fun y _ => ?_
      split_ifs
      exacts [le_rfl, S.disc_nonneg x y l]
    · refine le_of_eq (sum_eq_zero fun y _ => sum_eq_zero fun l hl => ite_eq_right ?_)
      rintro ⟨l', hl', hx, -, hle⟩
      exact h ⟨l', hl', hx, hle.trans_eq (mem_filter.1 hl).2⟩
  have h₃ : 0 ≤ (S.incs A G + S.incs B F) / 2 :=
    div_nonneg (add_nonneg (S.incs_nonneg A G) (S.incs_nonneg B F)) two_pos.le
  calc ∑ x ∈ A, ∑ y ∈ B, S.late F G x y
      = ∑ i ∈ Icc 1 (F.sup S.lev), ∑ x ∈ A, ∑ y ∈ B, ∑ l ∈ F with S.lev l = i,
          if ∃ l' ∈ G, S.I x l' ∧ S.I y l' ∧ S.lev l' ≤ S.lev l then S.disc x y l else 0 := by
        simp only [h₁]
        exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
    _ ≤ ∑ i ∈ Icc 1 (F.sup S.lev),
          (S.incs A G + S.incs B F) / 2 * (8 * ((N i : ℝ) ^ 2 * ε i / c i ^ 2)) :=
        sum_le_sum fun i hi => (h₂ i).trans
          (sum_disc_level_le hV hA hF hB (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hi).1))
    _ ≤ (S.incs A G + S.incs B F) / 2 * (1 / 100) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_cross_le _) h₃
    _ = (S.incs A G + S.incs B F) / 200 := by ring

/-- If the support of an edge between `X \ Y` and `Y \ X` exceeds its price, then the excess is
smaller than the support in `X \ Y` and than the support in `Y \ X`, because each of the two points
lies outside one of the two closed sets. So it is bounded by the discounts that `late` counts. -/
theorem max_price_le (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y) {x y : Ω} (hx : x ∈ X \ Y)
    (hy : y ∈ Y \ X) : max (S.price (X ∪ Y) x y) 0 ≤ S.price (X ∪ Y) x y +
      (S.late (X \ Y) (Y \ X) x y + S.late (Y \ X) (X \ Y) x y) := by
  have h₀ := add_nonneg (late_nonneg (S := S) (X \ Y) (Y \ X) x y)
    (late_nonneg (S := S) (Y \ X) (X \ Y) x y)
  rw [mem_sdiff] at hx hy
  by_cases h : S.R x y
  · have h₁ : S.support X x y < θ 1 := by
      rw [support_comm]
      exact support_lt ((closedIn_coe_iff.1 hX).2.2 y (hY.subset hy.1) hy.2)
    have h₂ : S.support Y x y < θ 1 :=
      support_lt ((closedIn_coe_iff.1 hY).2.2 x (hX.subset hx.1) hx.2)
    have h₃ : S.support (X ∪ Y) x y = S.support X x y + S.support (Y \ X) x y := by
      rw [← support_union disjoint_sdiff, union_sdiff_self_eq_union]
    have h₄ : S.support (X ∪ Y) x y = S.support Y x y + S.support (X \ Y) x y := by
      rw [← support_union disjoint_sdiff, union_sdiff_self_eq_union, union_comm]
    have h₅ : S.price (X ∪ Y) x y = θ 1 - S.support (X ∪ Y) x y := by simp [price, h]
    have h₆ : S.support (X ∪ Y) x y - θ 1 ≤ min (S.support (X \ Y) x y) (S.support (Y \ X) x y) :=
      le_min (by linarith) (by linarith)
    have h₇ := min_support_le (S := S) (X \ Y) (Y \ X) x y
    exact max_le (by linarith) (by linarith)
  · have h₁ : S.price (X ∪ Y) x y = 0 := by simp [price, h]
    rw [h₁, max_self, zero_add]
    exact h₀

/-- The inequality for the union itself, which is closed only in special cases. -/
theorem δ_union_le (hV : S.Sparse 4 V) (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y) :
    S.δ (X ∪ Y) + S.δ (X ∩ Y) + S.loss X Y ≤ S.δ X + S.δ Y := by
  have sub : ∀ {X Y : Finset Ω}, S.ClosedIn V X → ((X \ Y : Finset Ω) : Set Ω) ⊆ V := fun hX =>
    (coe_subset.2 sdiff_subset).trans hX.subset
  -- edges on one side
  have side : ∀ {X Y : Finset Ω}, S.ClosedIn V X → S.ClosedIn V Y →
      S.discs (X \ Y) (X \ Y) (Y \ X) / 2 + S.discs (X \ Y) (X ∩ Y) (Y \ X) ≤
        S.incs (X \ Y) (Y \ X) / 100 := by
    intro X Y hX hY
    have h := discs_side_le hX (sub hY) disjoint_sdiff (X \ Y)
    have h' : S.discs (X \ Y) X (Y \ X) =
        S.discs (X \ Y) (X \ Y) (Y \ X) + S.discs (X \ Y) (X ∩ Y) (Y \ X) := by
      rw [← discs_union_middle (disjoint_sdiff_inter X Y), sdiff_union_inter]
    linarith [S.discs_nonneg (X \ Y) (X \ Y) (Y \ X)]
  -- edges between the two sides
  have few : ∀ {X Y : Finset Ω}, S.ClosedIn V X → S.ClosedIn V Y → ∀ l ∈ X \ Y,
      #(S.ptsOn (Y \ X) l) ≤ N (S.lev l) := fun hX hY l hl =>
    (card_le_card (ptsOn_mono sdiff_subset l)).trans
      ((closedIn_coe_iff.1 hY).2.1 l (hX.subset (mem_sdiff.1 hl).1) (mem_sdiff.1 hl).2).le
  have h₁ := sum_late_le (A := X \ Y) hV (Y \ X) (sub hX) (sub hX) (few hX hY)
  have h₂ := sum_late_le (A := Y \ X) hV (X \ Y) (sub hY) (sub hY) (few hY hX)
  have h₃ : ∑ y ∈ Y \ X, ∑ x ∈ X \ Y, S.late (Y \ X) (X \ Y) y x =
      ∑ x ∈ X \ Y, ∑ y ∈ Y \ X, S.late (Y \ X) (X \ Y) x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => late_comm _ _ _ _
  have h₄ := sum_le_sum fun x (hx : x ∈ X \ Y) => sum_le_sum fun y (hy : y ∈ Y \ X) =>
    max_price_le hX hY hx hy
  simp only [sum_add_distrib] at h₄
  have h₅ := side hX hY
  have h₆ := side hY hX
  rw [inter_comm Y X] at h₆
  rw [h₃] at h₂
  rw [loss]
  linarith [δ_union_add_δ_inter (S := S) X Y, S.incs_nonneg (X \ Y) (Y \ X),
    S.incs_nonneg (Y \ X) (X \ Y)]

/-- **Submodularity on closed sets.** The closed set `Z` can be found in every given closed set `Z₁`
that contains `X ∪ Y`. -/
theorem submodular (hV : S.Sparse 4 V) (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y) {Z₁ : Finset Ω}
    (hZ₁ : S.ClosedIn V Z₁) (h : X ∪ Y ⊆ Z₁) :
    ∃ Z : Finset Ω, X ∪ Y ⊆ Z ∧ Z ⊆ Z₁ ∧ S.ClosedIn V Z ∧
      S.δ Z + S.δ (X ∩ Y) + S.loss X Y ≤ S.δ X + S.δ Y := by
  obtain ⟨Z, h₁, h₂, h₃, h₄⟩ := exists_closed_le hV (thin_union hX hY) hZ₁ h
  exact ⟨Z, h₁, h₂, h₃, by linarith [δ_union_le hV hX hY]⟩

/-- An element that is forced by the union costs a definite amount. -/
theorem submodular_forced (hV : S.Sparse 4 V) (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y)
    {Z₁ : Finset Ω} (hZ₁ : S.ClosedIn V Z₁) (h : X ∪ Y ⊆ Z₁) {z : Ω} (hz : z ∈ V)
    (hz' : z ∉ X ∪ Y) (hf : S.Forced (X ∪ Y) z) :
    ∃ Z : Finset Ω, X ∪ Y ⊆ Z ∧ Z ⊆ Z₁ ∧ S.ClosedIn V Z ∧
      S.δ Z + S.δ (X ∩ Y) + S.surplus (X ∪ Y) z ≤ S.δ X + S.δ Y := by
  obtain ⟨Z, h₁, h₂, h₃, h₄⟩ := exists_closed_of_forced hV (thin_union hX hY) hZ₁ h hz hz' hf
  exact ⟨Z, h₁, h₂, h₃, by linarith [δ_union_le hV hX hY, S.loss_nonneg X Y]⟩

end Str

end P0111
