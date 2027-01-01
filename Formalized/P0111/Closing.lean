module

public import Formalized.P0111.Support

/-!
# P0111: closing a set

An element `z` is *forced* by a finite set `W` (`Str.Forced`) if `W` cannot be closed without
containing `z`: a line through too many points of `W`, or a point with too large a load in `W`.
Adding forced elements one at a time lowers the predimension, although the discounts for edges have
the other sign. This is shown for *thin* sets `W`: every line outside `W` of level `i` passes
through at most `2 * N i` points of `W`. Unions of two closed sets are thin. A weaker condition is
sufficient: there are not too many edges between the points of `W` on such a line (`Str.Light`).

The proof uses the potential `Str.pot M W Z`, where `M` is a bound for the levels. It is defined
like the predimension of `Z`, but the edges that are not contained in `W` are replaced by an upper
bound for the discounts that exceed their price (`Str.excess`). So `δ Z ≤ pot M W Z` for `W ⊆ Z`
(`Str.δ_le_pot`), with equality for `Z = W` (`Str.pot_self`), and every step lowers the potential
(`Str.pot_insert_point`, `Str.pot_insert_line`, `Str.pot_insert_forced`). For the last two theorems
below, `W` is a set of lines, to which points and lines are added (`Str.pot_union_points_le`,
`Str.pot_union_lines_le`).

* `Str.exists_closed_le`, `Str.Light.exists_closed_le`: a thin or light set `W` is contained in a
  closed set `Z` with `δ Z ≤ δ W`.
* `Str.exists_closed_of_forced`: the difference is at least `Str.surplus W z` for every element `z`
  that is forced by `W`.
* `Str.δ_le_of_heavy`: a bound for the number of lines through many points.
* `Str.Sparse.improve`: a `4`-sparse set is `2`-sparse if the predimensions of its closed subsets
  are not negative.
-/

@[expose] public section

namespace P0111

open Finset

namespace Str

variable {Ω : Type*}

/-- The element `z` is **forced** by the finite set `W`. -/
def Forced (S : Str Ω) (W : Finset Ω) (z : Ω) : Prop :=
  (S.lev z = 0 ∧ a < S.load W z) ∨ (S.lev z ≠ 0 ∧ N (S.lev z) ≤ #(S.ptsOn W z))

/-- The amount by which a forced element lowers the predimension. -/
noncomputable def surplus (S : Str Ω) (W : Finset Ω) (z : Ω) : ℝ :=
  if S.lev z = 0 then (S.load W z - a) / 2 else c (S.lev z) / 4

/-- The finite set `W` is **thin** in `V`: a line outside `W` of level `i` passes through at most
`2 * N i` points of `W`. -/
def Thin (S : Str Ω) (V : Set Ω) (W : Finset Ω) : Prop :=
  ∀ l ∈ V, l ∉ W → #(S.ptsOn W l) ≤ 2 * N (S.lev l)

open scoped Classical in
/-- The number of pairs of adjacent points of `W` on the line `l`. Every edge is counted twice. -/
noncomputable def pairsOn (S : Str Ω) (W : Finset Ω) (l : Ω) : ℕ :=
  #{p ∈ S.ptsOn W l ×ˢ S.ptsOn W l | S.R p.1 p.2}

/-- The finite set `W` is **light** in `V`: if a line outside `W` of level `i` passes through `p`
points of `W`, then there are at most `N i * p` edges between these points. -/
def Light (S : Str Ω) (V : Set Ω) (W : Finset Ω) : Prop :=
  ∀ l ∈ V, l ∉ W → S.pairsOn W l ≤ 2 * N (S.lev l) * #(S.ptsOn W l)

variable {S : Str Ω} {V : Set Ω}

/-- Thin sets are light. -/
theorem Thin.light {W : Finset Ω} (h : S.Thin V W) : S.Light V W := fun l hl hlW => by
  classical
  refine (card_filter_le _ _).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul_right _ (h l hl hlW)

/-! ### Forced elements -/

theorem Forced.surplus_pos {W : Finset Ω} {z : Ω} (h : S.Forced W z) : 0 < S.surplus W z := by
  unfold surplus
  split_ifs with h0
  · rcases h with h | h
    · linarith [h.2]
    · exact (h.1 h0).elim
  · linarith [c_pos (S.lev z)]

theorem load_of_lev_ne {x : Ω} (h : S.lev x ≠ 0) (F : Finset Ω) : S.load F x = 0 :=
  sum_eq_zero fun _ _ => inc_eq_zero fun h' => h (S.I_left h')

/-- A finite subset of `V` is closed if it forces no other element of `V`. -/
theorem closedIn_iff_not_forced {W : Finset Ω} (hW : (W : Set Ω) ⊆ V) :
    S.ClosedIn V W ↔ ∀ z ∈ V, z ∉ W → ¬ S.Forced W z := by
  rw [closedIn_coe_iff]
  constructor
  · rintro ⟨-, h₁, h₂⟩ z hz hz' (⟨-, h⟩ | ⟨-, h⟩)
    · exact (h₂ z hz hz').not_gt h
    · exact (h₁ z hz hz').not_ge h
  · refine fun h => ⟨hW, fun l hl hl' => ?_, fun x hx hx' => ?_⟩
    · by_cases h0 : S.lev l = 0
      · rw [ptsOn_of_lev h0, card_empty]
        exact N_pos _
      · exact not_le.1 fun h' => h l hl hl' (.inr ⟨h0, h'⟩)
    · by_cases h0 : S.lev x = 0
      · exact not_lt.1 fun h' => h x hx hx' (.inl ⟨h0, h'⟩)
      · rw [load_of_lev_ne h0]
        exact a_pos.le

/-- An element that is forced by a finite subset of a closed set belongs to the closed set. -/
theorem ClosedIn.mem_of_forced {X : Set Ω} (hX : S.ClosedIn V X) {W : Finset Ω}
    (hW : (W : Set Ω) ⊆ X) {z : Ω} (hz : z ∈ V) (h : S.Forced W z) : z ∈ X := by
  by_contra hz'
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact (hX.point z hz hz' W hW).not_gt h
  · exact (hX.line z hz hz' (S.ptsOn W z) (fun x hx => hW (mem_ptsOn.1 hx).1)
      fun x hx => (mem_ptsOn.1 hx).2).not_ge h

/-! ### The potential -/

/-- The bound of `Str.sum_excess_le` for the discounts that exceed the price of an edge, for all
edges that contain `x`; the lines in `Z` have levels up to `M`. -/
noncomputable def excess (S : Str Ω) (M : ℕ) (Z : Finset Ω) (x : Ω) : ℝ :=
  ∑ m ∈ Icc 1 M, η m * max (S.load (Z.filter fun l => S.lev l ≤ m) x - a) 0

open scoped Classical in
/-- The **potential** of `Z` over its subset `W`. In comparison with the predimension of `Z`, the
edges that are not contained in `W` are replaced by an upper bound for the discounts that exceed
their price. The number `M` bounds the levels. -/
noncomputable def pot (S : Str Ω) (M : ℕ) (W Z : Finset Ω) : ℝ :=
  ∑ x ∈ Z, S.weight x - S.incs Z Z - (S.edges W W - S.discs W W Z) / 2 +
    ∑ x ∈ Z \ W, S.excess M Z x

theorem pot_self (M : ℕ) (W : Finset Ω) : S.pot M W W = S.δ W := by
  simp [pot, δ_eq]

theorem neg_price_le (F : Finset Ω) (x y : Ω) :
    -S.price F x y ≤ max (S.support F x y - θ 1) 0 := by
  unfold price
  split_ifs
  · exact (neg_sub _ _).le.trans (le_max_left _ _)
  · simp

/-- The potential is an upper bound for the predimension. -/
theorem δ_le_pot (hV : S.Sparse 4 V) {M : ℕ} {W Z : Finset Ω} (hW : W ⊆ Z) (hZ : (Z : Set Ω) ⊆ V)
    (hM : ∀ l ∈ Z, S.lev l ≤ M) : S.δ Z ≤ S.pot M W Z := by
  classical
  have key {A : Finset Ω} (hA : A ⊆ Z) (x : Ω) : -∑ y ∈ A, S.price Z x y ≤ S.excess M Z x := by
    rw [← sum_neg_distrib]
    exact (sum_le_sum fun y _ => neg_price_le Z x y).trans
      (sum_excess_le hV hZ ((coe_subset.2 hA).trans hZ) hM x)
  have h₁ : -∑ x ∈ Z \ W, ∑ y ∈ Z, S.price Z x y ≤ ∑ x ∈ Z \ W, S.excess M Z x := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun x _ => key subset_rfl x
  have h₂ : -∑ x ∈ W, ∑ y ∈ Z \ W, S.price Z x y ≤ ∑ x ∈ Z \ W, S.excess M Z x := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_le_sum fun x _ => ?_
    simp_rw [S.price_comm Z _ x]
    exact key hW x
  have h₃ : ∑ x ∈ Z, ∑ y ∈ Z, S.price Z x y = ∑ x ∈ Z \ W, ∑ y ∈ Z, S.price Z x y +
      (∑ x ∈ W, ∑ y ∈ Z \ W, S.price Z x y + ∑ x ∈ W, ∑ y ∈ W, S.price Z x y) := by
    rw [← sum_sdiff hW, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun x _ => (sum_sdiff hW).symm
  rw [δ, pot, ← sum_price, incs, h₃]
  linarith

theorem excess_le (M : ℕ) (Z : Finset Ω) (x : Ω) :
    S.excess M Z x ≤ max (S.load Z x - a) 0 / 100 := by
  have h : S.excess M Z x ≤ (∑ m ∈ Icc 1 M, η m) * max (S.load Z x - a) 0 := by
    rw [excess, sum_mul]
    exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (max_le_max_right 0
      (sub_le_sub_right (load_mono (filter_subset _ _) x) a)) (η_nonneg m)
  refine h.trans ?_
  have h1 : (1 : ℝ) / (100 * N 1) ≤ 1 / 100 := by
    have : (1 : ℝ) ≤ N 1 := by exact_mod_cast N_pos 1
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  calc _ ≤ 1 / 100 * max (S.load Z x - a) 0 :=
        mul_le_mul_of_nonneg_right ((sum_η_le one_ne_zero M).trans h1) (le_max_right _ _)
    _ = _ := by ring

open scoped Classical in
theorem load_insert {Z : Finset Ω} {z : Ω} (hz : z ∉ Z) (x : Ω) :
    S.load (insert z Z) x = S.inc x z + S.load Z x := sum_insert hz

open scoped Classical in
/-- **The point step**: the potential after adding a point. -/
theorem pot_insert_point (M : ℕ) {W Z : Finset Ω} (hW : W ⊆ Z) {z : Ω} (hz : z ∉ Z)
    (h : S.lev z = 0) :
    S.pot M W (insert z Z) = S.pot M W Z + a - S.load Z z + S.excess M Z z := by
  have hl {F : Finset Ω} (hF : z ∉ F) (x : Ω) : S.load (insert z F) x = S.load F x := by
    rw [load_insert hF, inc_of_lev h, zero_add]
  have he (x : Ω) : S.excess M (insert z Z) x = S.excess M Z x := by
    refine sum_congr rfl fun m _ => ?_
    rw [filter_insert, ite_eq_left (h.trans_le (Nat.zero_le m)), hl]
    exact fun h' => hz (mem_filter.1 h').1
  have hd : S.discs W W (insert z Z) = S.discs W W Z := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [support, sum_insert hz, disc_of_lev h, zero_add, support]
  have hi : S.incs (insert z Z) (insert z Z) = S.load Z z + S.incs Z Z := by
    rw [incs, sum_insert hz, hl hz]
    exact congrArg _ (sum_congr rfl fun x _ => hl hz x)
  rw [pot, pot, sum_insert hz, hd, hi, insert_sdiff_of_notMem _ (fun h' => hz (hW h')),
    sum_insert (fun h' => hz (mem_sdiff.1 h').1), weight, ite_eq_left h]
  simp_rw [he]
  ring

open scoped Classical in
theorem excess_insert_le (M : ℕ) {Z : Finset Ω} {l : Ω} (hl : l ∉ Z) (h : S.lev l ≠ 0) (x : Ω) :
    S.excess M (insert l Z) x ≤ S.excess M Z x + S.inc x l / (100 * N (S.lev l)) := by
  have h₁ : ∀ m ∈ Icc 1 M,
      η m * max (S.load ((insert l Z).filter fun l => S.lev l ≤ m) x - a) 0 ≤
        η m * max (S.load (Z.filter fun l => S.lev l ≤ m) x - a) 0 +
          if S.lev l ≤ m then η m * S.inc x l else 0 := by
    intro m _
    rw [filter_insert]
    split_ifs with hm
    · rw [load_insert fun h' => hl (mem_filter.1 h').1, ← mul_add]
      refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (η_nonneg m)
      · linarith [le_max_left (S.load (Z.filter fun l => S.lev l ≤ m) x - a) 0]
      · exact add_nonneg (le_max_right _ _) (S.inc_nonneg x l)
    · rw [add_zero]
  have h₂ : ∑ m ∈ Icc 1 M, (if S.lev l ≤ m then η m * S.inc x l else 0) ≤
      S.inc x l / (100 * N (S.lev l)) := by
    have e : {m ∈ Icc 1 M | S.lev l ≤ m} = Icc (S.lev l) M := by
      ext m
      simp only [mem_filter, mem_Icc]
      omega
    rw [← sum_filter, e, ← sum_mul, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (sum_η_le h M) (S.inc_nonneg x l)
  exact ((sum_le_sum h₁).trans_eq sum_add_distrib).trans (add_le_add_right h₂ _)

open scoped Classical in
/-- **The line step**: adding a line of level `i` that passes through at least `N i` points lowers
the potential, if there are not too many edges between the points of `W` on the line. -/
theorem pot_insert_line_of_light (M : ℕ) {W Z : Finset Ω} (hW : W ⊆ Z) {l : Ω} (hl : l ∉ Z)
    (h : S.lev l ≠ 0) (hn : N (S.lev l) ≤ #(S.ptsOn Z l))
    (hn' : S.pairsOn W l ≤ 2 * N (S.lev l) * #(S.ptsOn W l)) :
    S.pot M W (insert l Z) ≤ S.pot M W Z - c (S.lev l) / 4 := by
  have hc := c_pos (S.lev l)
  have hε := ε_pos (S.lev l)
  have hN : (1 : ℝ) ≤ N (S.lev l) := by exact_mod_cast N_pos _
  have hn : (N (S.lev l) : ℝ) ≤ #(S.ptsOn Z l) := by exact_mod_cast hn
  have hn' : (S.pairsOn W l : ℝ) ≤ 2 * N (S.lev l) * #(S.ptsOn Z l) := by
    have h₁ : #(S.ptsOn W l) ≤ #(S.ptsOn Z l) := card_le_card (ptsOn_mono hW l)
    exact_mod_cast hn'.trans (Nat.mul_le_mul_left _ h₁)
  -- the incidences
  have hi : S.incs (insert l Z) (insert l Z) =
      #(S.ptsOn Z l) * c (S.lev l) + S.incs Z Z := by
    rw [incs, sum_insert hl, load_of_lev_ne h, zero_add, sum_congr rfl fun x _ => load_insert hl x,
      sum_add_distrib, sum_inc, incs]
  -- the discounts for the edges in `W`
  have hd : S.discs W W (insert l Z) = S.discs W W Z + S.pairsOn W l * ε (S.lev l) := by
    have h₁ : S.discs W W (insert l Z) = S.discs W W Z +
        ∑ x ∈ W, ∑ y ∈ W, if S.R x y then S.disc x y l else 0 := by
      rw [discs, discs, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      split_ifs
      · rw [support, sum_insert hl, support, add_comm]
      · rw [zero_add]
    rw [h₁, pairsOn, ← nsmul_eq_mul, ← sum_const, sum_filter, sum_product, ptsOn, sum_filter]
    refine congrArg _ (sum_congr rfl fun x _ => ?_)
    by_cases hx : S.I x l
    · rw [ite_eq_left hx, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : S.I y l
      · simp [disc, hx, hy]
      · simp [disc, hy]
    · simp [disc, hx]
  -- the discounts that exceed the price
  have he : ∑ x ∈ insert l Z \ W, S.excess M (insert l Z) x ≤ ∑ x ∈ Z \ W, S.excess M Z x +
      #(S.ptsOn Z l) * c (S.lev l) / (100 * N (S.lev l)) := by
    have h₀ : S.excess M (insert l Z) l ≤ 0 := by
      refine (excess_le M _ l).trans ?_
      rw [load_of_lev_ne h, max_eq_right (by linarith [a_pos]), zero_div]
    have h₁ : ∑ x ∈ Z \ W, S.excess M (insert l Z) x ≤ ∑ x ∈ Z \ W, S.excess M Z x +
        ∑ x ∈ Z \ W, S.inc x l / (100 * N (S.lev l)) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun x _ => excess_insert_le M hl h x
    have h₂ : ∑ x ∈ Z \ W, S.inc x l / (100 * N (S.lev l)) ≤
        #(S.ptsOn Z l) * c (S.lev l) / (100 * N (S.lev l)) := by
      rw [← sum_inc, div_eq_mul_inv, sum_mul]
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun x _ _ =>
        div_nonneg (S.inc_nonneg x l) (by linarith)
    rw [insert_sdiff_of_notMem _ (fun h' => hl (hW h')), sum_insert fun h' => hl (mem_sdiff.1 h').1]
    linarith
  -- the numbers
  have hr : #(S.ptsOn Z l) * c (S.lev l) / (100 * N (S.lev l)) ≤
      ((#(S.ptsOn Z l) - N (S.lev l)) * c (S.lev l) + c (S.lev l)) / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hn) hc.le) (sub_nonneg.2 hN)]
  have hs : S.pairsOn W l * ε (S.lev l) ≤
      2 * (#(S.ptsOn Z l) * c (S.lev l) / (100 * N (S.lev l))) := by
    have h₁ := mul_le_mul_of_nonneg_right hn' hε.le
    have h₂ := sq_N_mul_ε_le h
    refine h₁.trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) #(S.ptsOn Z l))]
  have hq := mul_nonneg (sub_nonneg.2 hn) hc.le
  rw [pot, pot, sum_insert hl, hi, hd, weight, ite_eq_right h, b]
  linarith

open scoped Classical in
/-- The line step for a line that passes through at most `2 * N i` points of `W`. -/
theorem pot_insert_line (M : ℕ) {W Z : Finset Ω} (hW : W ⊆ Z) {l : Ω} (hl : l ∉ Z)
    (h : S.lev l ≠ 0) (hn : N (S.lev l) ≤ #(S.ptsOn Z l))
    (hn' : #(S.ptsOn W l) ≤ 2 * N (S.lev l)) :
    S.pot M W (insert l Z) ≤ S.pot M W Z - c (S.lev l) / 4 := by
  refine pot_insert_line_of_light M hW hl h hn ((card_filter_le _ _).trans ?_)
  rw [card_product]
  exact Nat.mul_le_mul_right _ hn'

open scoped Classical in
/-- Adding an element that is forced lowers the potential. -/
theorem Light.pot_insert_forced (M : ℕ) {W Z : Finset Ω} (ht : S.Light V W) (hW : W ⊆ Z) {z : Ω}
    (hzV : z ∈ V) (hz : z ∉ Z) (hf : S.Forced Z z) :
    S.pot M W (insert z Z) ≤ S.pot M W Z - S.surplus Z z := by
  rcases hf with ⟨h, hf⟩ | ⟨h, hf⟩
  · have he := excess_le M (S := S) Z z
    rw [max_eq_left (by linarith)] at he
    rw [pot_insert_point M hW hz h, surplus, ite_eq_left h]
    linarith
  · rw [surplus, ite_eq_right h]
    exact pot_insert_line_of_light M hW hz h hf (ht z hzV fun h' => hz (hW h'))

open scoped Classical in
/-- Adding a forced element lowers the potential. -/
theorem pot_insert_forced (M : ℕ) {W Z : Finset Ω} (ht : S.Thin V W) (hW : W ⊆ Z) {z : Ω}
    (hzV : z ∈ V) (hz : z ∉ Z) (hf : S.Forced Z z) :
    S.pot M W (insert z Z) ≤ S.pot M W Z - S.surplus Z z :=
  ht.light.pot_insert_forced M hW hzV hz hf

/-! ### Closing a thin set -/

/-- Every set between a light set `W` and a finite closed set `Z₁` can be closed inside `Z₁`, and
the potential does not grow. -/
theorem Light.exists_closed_pot_le (M : ℕ) {W Z₁ : Finset Ω} (ht : S.Light V W)
    (hZ₁ : S.ClosedIn V Z₁)
    {Z : Finset Ω} (hW : W ⊆ Z) (hZ : Z ⊆ Z₁) :
    ∃ Z' : Finset Ω, Z ⊆ Z' ∧ Z' ⊆ Z₁ ∧ S.ClosedIn V Z' ∧ S.pot M W Z' ≤ S.pot M W Z := by
  classical
  induction hn : #(Z₁ \ Z) using Nat.strong_induction_on generalizing Z with
  | _ n ih =>
    by_cases hc : S.ClosedIn V Z
    · exact ⟨Z, subset_rfl, hZ, hc, le_rfl⟩
    rw [closedIn_iff_not_forced ((coe_subset.2 hZ).trans hZ₁.subset)] at hc
    push Not at hc
    obtain ⟨z, hzV, hz, hf⟩ := hc
    have hz₁ : z ∈ Z₁ := hZ₁.mem_of_forced (coe_subset.2 hZ) hzV hf
    obtain ⟨Z', h₁, h₂, h₃, h₄⟩ := ih _ (hn ▸ card_lt_card
      ⟨sdiff_subset_sdiff subset_rfl (subset_insert z Z), fun h =>
        (mem_sdiff.1 (h (mem_sdiff.2 ⟨hz₁, hz⟩))).2 (mem_insert_self z Z)⟩)
      (hW.trans (subset_insert z Z)) (insert_subset hz₁ hZ) rfl
    exact ⟨Z', (subset_insert z Z).trans h₁, h₂, h₃,
      h₄.trans ((ht.pot_insert_forced M hW hzV hz hf).trans (by linarith [hf.surplus_pos]))⟩

/-- Every set between a thin set `W` and a finite closed set `Z₁` can be closed inside `Z₁`, and the
potential does not grow. -/
theorem exists_closed_pot_le (M : ℕ) {W Z₁ : Finset Ω} (ht : S.Thin V W) (hZ₁ : S.ClosedIn V Z₁)
    {Z : Finset Ω} (hW : W ⊆ Z) (hZ : Z ⊆ Z₁) :
    ∃ Z' : Finset Ω, Z ⊆ Z' ∧ Z' ⊆ Z₁ ∧ S.ClosedIn V Z' ∧ S.pot M W Z' ≤ S.pot M W Z :=
  ht.light.exists_closed_pot_le M hZ₁ hW hZ

/-- A light set `W` is contained in a closed set whose predimension is not larger. The closed set
can be found in every given closed set `Z₁` that contains `W`. -/
theorem Light.exists_closed_le (hV : S.Sparse 4 V) {W Z₁ : Finset Ω} (hW : S.Light V W)
    (hZ₁ : S.ClosedIn V Z₁) (h : W ⊆ Z₁) :
    ∃ Z : Finset Ω, W ⊆ Z ∧ Z ⊆ Z₁ ∧ S.ClosedIn V Z ∧ S.δ Z ≤ S.δ W := by
  obtain ⟨Z, h₁, h₂, h₃, h₄⟩ := hW.exists_closed_pot_le (Z₁.sup S.lev) hZ₁ subset_rfl h
  rw [pot_self] at h₄
  exact ⟨Z, h₁, h₂, h₃, (δ_le_pot hV h₁ h₃.subset fun l hl => le_sup (h₂ hl)).trans h₄⟩

/-- A thin set `W` is contained in a closed set whose predimension is not larger. The closed set can
be found in every given closed set `Z₁` that contains `W`. -/
theorem exists_closed_le (hV : S.Sparse 4 V) {W Z₁ : Finset Ω} (hW : S.Thin V W)
    (hZ₁ : S.ClosedIn V Z₁) (h : W ⊆ Z₁) :
    ∃ Z : Finset Ω, W ⊆ Z ∧ Z ⊆ Z₁ ∧ S.ClosedIn V Z ∧ S.δ Z ≤ S.δ W :=
  hW.light.exists_closed_le hV hZ₁ h

/-- If `z` is forced by the thin set `W`, then the predimension decreases by at least
`surplus W z`. -/
theorem exists_closed_of_forced (hV : S.Sparse 4 V) {W Z₁ : Finset Ω} (hW : S.Thin V W)
    (hZ₁ : S.ClosedIn V Z₁) (h : W ⊆ Z₁) {z : Ω} (hz : z ∈ V) (hz' : z ∉ W) (hf : S.Forced W z) :
    ∃ Z : Finset Ω, W ⊆ Z ∧ Z ⊆ Z₁ ∧ S.ClosedIn V Z ∧ S.δ Z + S.surplus W z ≤ S.δ W := by
  classical
  have hz₁ : z ∈ Z₁ := hZ₁.mem_of_forced (coe_subset.2 h) hz hf
  obtain ⟨Z, h₁, h₂, h₃, h₄⟩ := exists_closed_pot_le (Z₁.sup S.lev) hW hZ₁ (subset_insert z W)
    (insert_subset hz₁ h)
  have h₅ := pot_insert_forced (Z₁.sup S.lev) hW subset_rfl hz hz' hf
  rw [pot_self] at h₅
  have h₆ := δ_le_pot hV ((subset_insert z W).trans h₁) h₃.subset fun l hl => le_sup (h₂ hl)
  exact ⟨Z, (subset_insert z W).trans h₁, h₂, h₃, by linarith⟩

theorem Sparse.mono {κ κ' : ℝ} (h : S.Sparse κ V) (hκ : κ ≤ κ') {V' : Set Ω} (hV : V' ⊆ V) :
    S.Sparse κ' V' := by
  intro F A hF hA
  refine (h F A (hF.trans hV) (hA.trans hV)).trans (mul_le_mul_of_nonneg_right hκ
    (sum_nonneg fun l _ => ?_))
  unfold cap
  split_ifs
  exacts [le_rfl, mul_nonneg (Nat.cast_nonneg _) (c_pos _).le]

/-! ### Starting with a set of lines -/

/-- No element of a set of lines lies on a line. -/
theorem ptsOn_of_lines {W : Finset Ω} (h : ∀ l ∈ W, S.lev l ≠ 0) (l : Ω) : S.ptsOn W l = ∅ :=
  eq_empty_of_forall_notMem fun x hx => h x (mem_ptsOn.1 hx).1 (S.I_left (mem_ptsOn.1 hx).2)

/-- The predimension of a set of lines is the sum of their weights. -/
theorem δ_of_lines {W : Finset Ω} (h : ∀ l ∈ W, S.lev l ≠ 0) : S.δ W = ∑ l ∈ W, b (S.lev l) := by
  have h₁ : ∑ x ∈ W, S.load W x = 0 := sum_eq_zero fun x hx => load_of_lev_ne (h x hx) W
  have h₂ : ∑ x ∈ W, ∑ y ∈ W, S.price W x y = 0 :=
    sum_eq_zero fun x _ => sum_eq_zero fun y hy => ite_eq_right (not_R_of_lev (h y hy) x)
  have h₃ : ∑ l ∈ W, S.weight l = ∑ l ∈ W, b (S.lev l) :=
    sum_congr rfl fun l hl => ite_eq_right (h l hl)
  rw [δ, h₁, h₂, h₃]
  ring

open scoped Classical in
/-- The potential after adding points to a set `W`. -/
theorem pot_union_points_le (M : ℕ) {W P : Finset Ω} (hP : ∀ x ∈ P, S.lev x = 0)
    (h : Disjoint W P) : S.pot M W (W ∪ P) ≤
      S.δ W + ∑ x ∈ P, (a - S.load W x + max (S.load W x - a) 0 / 100) := by
  induction P using Finset.induction_on with
  | empty => rw [union_empty, sum_empty, add_zero, pot_self]
  | insert x P hx ih =>
    have hP' : ∀ y ∈ P, S.lev y = 0 := fun y hy => hP y (mem_insert_of_mem hy)
    have hW : Disjoint W P := h.mono_right (subset_insert x P)
    have hx' : x ∉ W ∪ P := fun h' => (mem_union.1 h').elim
      (fun h' => disjoint_left.1 h h' (mem_insert_self x P)) hx
    have hl : S.load (W ∪ P) x = S.load W x := by
      rw [load_union hW, load, load, sum_eq_zero fun y hy => inc_of_lev (hP' y hy) x, add_zero]
    have he := excess_le M (S := S) (W ∪ P) x
    rw [hl] at he
    rw [union_insert, pot_insert_point M subset_union_left hx' (hP x (mem_insert_self x P)), hl,
      sum_insert hx]
    linarith [ih hP' hW]

open scoped Classical in
/-- The potential after adding lines through many points to a set `Z`. -/
theorem pot_union_lines_le (M : ℕ) {W Z L : Finset Ω} (hW : ∀ l ∈ W, S.lev l ≠ 0) (hZ : W ⊆ Z)
    (hL : ∀ l ∈ L, S.lev l ≠ 0 ∧ N (S.lev l) ≤ #(S.ptsOn Z l)) (h : Disjoint Z L) :
    S.pot M W (Z ∪ L) ≤ S.pot M W Z - (∑ l ∈ L, c (S.lev l)) / 4 := by
  induction L using Finset.induction_on with
  | empty => rw [union_empty, sum_empty, zero_div, sub_zero]
  | insert l L hl ih =>
    obtain ⟨h₁, h₂⟩ := hL l (mem_insert_self l L)
    have hl' : l ∉ Z ∪ L := fun h' => (mem_union.1 h').elim
      (fun h' => disjoint_left.1 h h' (mem_insert_self l L)) hl
    have h₃ := pot_insert_line M (hZ.trans subset_union_left) hl' h₁
      (h₂.trans (card_le_card (ptsOn_mono subset_union_left l)))
      (by rw [ptsOn_of_lines hW, card_empty]; exact Nat.zero_le _)
    rw [union_insert, sum_insert hl]
    linarith [ih (fun l hl => hL l (mem_insert_of_mem hl)) (h.mono_right (subset_insert l L))]

open scoped Classical in
/-- **The number of lines.** If every line of `X` outside `F` of level `i` passes through at least
`N i` points of `X`, then the prices `c i` of these lines have a bounded sum. -/
theorem δ_le_of_heavy {X F : Finset Ω} (hX : S.Sparse 4 (X : Set Ω)) (hF : F ⊆ X)
    (h : ∀ l ∈ X, l ∉ F → S.lev l ≠ 0 → N (S.lev l) ≤ #(S.ptsOn X l)) :
    S.δ X ≤ #(S.pts X) + ∑ l ∈ F with S.lev l ≠ 0, b (S.lev l) -
      (∑ l ∈ X with l ∉ F ∧ S.lev l ≠ 0, c (S.lev l)) / 4 := by
  set W : Finset Ω := {l ∈ F | S.lev l ≠ 0} with hWdef
  set L : Finset Ω := {l ∈ X | l ∉ F ∧ S.lev l ≠ 0} with hLdef
  have hW : ∀ l ∈ W, S.lev l ≠ 0 := fun l hl => (mem_filter.1 hl).2
  have hP : ∀ x ∈ S.pts X, S.lev x = 0 := fun x hx => (mem_pts.1 hx).2
  -- The set `X` consists of the lines in `F`, of its points, and of the other lines.
  have hWX : W ⊆ X := (filter_subset _ _).trans hF
  have hWP : Disjoint W (S.pts X) := disjoint_left.2 fun x hx hx' => hW x hx (hP x hx')
  have hWPL : Disjoint (W ∪ S.pts X) L := disjoint_left.2 fun x hx hx' => by
    obtain ⟨-, h₁, h₂⟩ := mem_filter.1 hx'
    exact (mem_union.1 hx).elim (fun h' => h₁ (mem_filter.1 h').1) fun h' => h₂ (hP x h')
  have hXe : W ∪ S.pts X ∪ L = X := by
    ext x
    simp only [hWdef, hLdef, mem_union, mem_filter, mem_pts]
    have := @hF x
    tauto
  -- Add first the points and then the lines.
  have h₁ := pot_union_points_le (X.sup S.lev) hP hWP
  have h₂ := pot_union_lines_le (X.sup S.lev) hW subset_union_left (fun l hl => by
    obtain ⟨hl₁, hl₂, hl₃⟩ := mem_filter.1 hl
    refine ⟨hl₃, (h l hl₁ hl₂ hl₃).trans (card_le_card fun x hx => ?_)⟩
    obtain ⟨hx, hx'⟩ := mem_ptsOn.1 hx
    exact mem_ptsOn.2 ⟨mem_union_right _ (mem_pts.2 ⟨hx, S.I_left hx'⟩), hx'⟩) hWPL
  have h₃ : ∑ x ∈ S.pts X, (a - S.load W x + max (S.load W x - a) 0 / 100) ≤ #(S.pts X) := by
    refine (sum_le_card_nsmul _ _ 1 fun x _ => ?_).trans_eq (by rw [nsmul_one])
    rcases max_cases (S.load W x - a) 0 with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      linarith [a_lt_one, S.load_nonneg W x]
  have h₄ := δ_le_pot hX hWX subset_rfl fun l hl => le_sup (f := S.lev) hl
  rw [hXe] at h₂
  rw [δ_of_lines hW] at h₁
  linarith

/-- A `4`-sparse set is `2`-sparse if the predimensions of its closed subsets are not negative. -/
theorem Sparse.improve (hV : S.Sparse 4 V)
    (hZ : ∀ X : Finset Ω, (X : Set Ω) ⊆ V → ∃ Z : Finset Ω, X ⊆ Z ∧ S.ClosedIn V Z)
    (h0 : ∀ X : Finset Ω, S.ClosedIn V X → 0 ≤ S.δ X) : S.Sparse 2 V := by
  classical
  intro F A hF hA
  -- Close the set of the lines in `F` and of the points in `A` with a large load.
  set W : Finset Ω := {l ∈ F | S.lev l ≠ 0} with hWdef
  set P : Finset Ω := {x ∈ A | a < S.load F x} with hPdef
  have hW : ∀ l ∈ W, S.lev l ≠ 0 := fun l hl => (mem_filter.1 hl).2
  have hP : ∀ x ∈ P, S.lev x = 0 := fun x hx => by
    by_contra h
    have h' := (mem_filter.1 hx).2
    rw [load_of_lev_ne h] at h'
    exact h'.not_gt a_pos
  have hWP : Disjoint W P := disjoint_left.2 fun x hx hx' => hW x hx (hP x hx')
  have hl (x : Ω) : S.load W x = S.load F x :=
    sum_filter_of_ne fun l _ h h' => h (inc_of_lev h' x)
  have hWV : (W : Set Ω) ⊆ V := (coe_subset.2 (filter_subset _ _)).trans hF
  have hPV : (P : Set Ω) ⊆ V := (coe_subset.2 (filter_subset _ _)).trans hA
  obtain ⟨Z₁, hZ₁, hc⟩ := hZ (W ∪ P) (by rw [coe_union]; exact Set.union_subset hWV hPV)
  have ht : S.Thin V W := fun l _ _ => by
    rw [ptsOn_of_lines hW, card_empty]
    exact Nat.zero_le _
  obtain ⟨Z, h₁, h₂, h₃, h₄⟩ := exists_closed_pot_le (Z₁.sup S.lev) ht hc subset_union_left hZ₁
  have h₅ := δ_le_pot hV (subset_union_left.trans h₁) h₃.subset fun l hl => le_sup (h₂ hl)
  have h₆ := pot_union_points_le (Z₁.sup S.lev) hP hWP
  -- Compare the potentials.
  have h₇ : ∑ x ∈ P, (a - S.load W x + max (S.load W x - a) 0 / 100) ≤
      -(1 / 2) * ∑ x ∈ P, (S.load F x - a) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    have h := (mem_filter.1 hx).2
    rw [hl, max_eq_left (by linarith)]
    linarith
  have h₈ : ∑ x ∈ A, max (S.load F x - a) 0 = ∑ x ∈ P, (S.load F x - a) := by
    rw [hPdef, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with h
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  have h₉ : S.δ W ≤ ∑ l ∈ F, S.cap l := by
    rw [δ_of_lines hW, hWdef, sum_filter]
    refine sum_le_sum fun l _ => ?_
    by_cases h : S.lev l = 0
    · rw [cap, ite_eq_left h, ite_eq_right (not_not.2 h)]
    · rw [cap, ite_eq_right h, ite_eq_left h, b]
      exact mul_le_mul_of_nonneg_right (by linarith) (c_pos _).le
  linarith [h0 Z h₃]

end Str

end P0111
