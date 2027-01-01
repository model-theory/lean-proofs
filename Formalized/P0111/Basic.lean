module

public import Formalized.P0111.Defs

/-!
# P0111: elementary properties of closed sets and of the predimension

* Loads and supports are not negative, and they grow with the set of lines.
* Closed sets: intersections, transitivity, unions of increasing sequences.
* The predimension is made of sums over pairs and triples of elements. If `X` and `P` are disjoint,
  then `Str.δ_union` expresses `δ (X ∪ P)` by these sums. All other formulas for the predimension
  follow from it: adding one point (`Str.δ_insert_point`) or one line (`Str.δ_insert_line`), and the
  identity for unions and intersections (`Str.δ_union_add_δ_inter`).
-/

@[expose] public section

namespace P0111

open Finset

/-- The price of one incidence is smaller than the weight of a point. -/
theorem c_lt_a {i : ℕ} (hi : i ≠ 0) : c i < a :=
  (single_le_sum (f := c) (fun j _ => (c_pos j).le)
    (mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hi, le_rfl⟩)).trans_lt (sum_c_lt i)

namespace Str

variable {Ω : Type*} {S : Str Ω} {V V' X Y : Set Ω}

/-! ### Loads, supports and prices -/

theorem inc_nonneg (S : Str Ω) (x l : Ω) : 0 ≤ S.inc x l := by
  unfold inc
  split_ifs
  exacts [(c_pos _).le, le_rfl]

theorem disc_nonneg (S : Str Ω) (x y l : Ω) : 0 ≤ S.disc x y l := by
  unfold disc
  split_ifs
  exacts [(ε_pos _).le, le_rfl]

theorem disc_comm (S : Str Ω) (x y l : Ω) : S.disc x y l = S.disc y x l := by
  by_cases h : S.I x l <;> by_cases h' : S.I y l <;> simp [disc, h, h']

theorem inc_eq {x l : Ω} (h : S.I x l) : S.inc x l = c (S.lev l) := by simp [inc, h]

theorem inc_eq_zero {x l : Ω} (h : ¬ S.I x l) : S.inc x l = 0 := by simp [inc, h]

/-- No element lies on a point. -/
theorem not_I_of_lev {l : Ω} (h : S.lev l = 0) (x : Ω) : ¬ S.I x l := fun h' => S.I_right h' h

theorem inc_of_lev {l : Ω} (h : S.lev l = 0) (x : Ω) : S.inc x l = 0 :=
  inc_eq_zero (not_I_of_lev h x)

theorem disc_of_lev {l : Ω} (h : S.lev l = 0) (x y : Ω) : S.disc x y l = 0 := by
  simp [disc, not_I_of_lev h]

theorem load_nonneg (S : Str Ω) (F : Finset Ω) (x : Ω) : 0 ≤ S.load F x :=
  sum_nonneg fun l _ => S.inc_nonneg x l

theorem support_nonneg (S : Str Ω) (F : Finset Ω) (x y : Ω) : 0 ≤ S.support F x y :=
  sum_nonneg fun l _ => S.disc_nonneg x y l

theorem load_mono {F G : Finset Ω} (h : F ⊆ G) (x : Ω) : S.load F x ≤ S.load G x :=
  sum_le_sum_of_subset_of_nonneg h fun l _ _ => S.inc_nonneg x l

theorem support_mono {F G : Finset Ω} (h : F ⊆ G) (x y : Ω) :
    S.support F x y ≤ S.support G x y :=
  sum_le_sum_of_subset_of_nonneg h fun l _ _ => S.disc_nonneg x y l

theorem ptsOn_mono {W Z : Finset Ω} (h : W ⊆ Z) (l : Ω) : S.ptsOn W l ⊆ S.ptsOn Z l :=
  fun _ hx => mem_ptsOn.2 ⟨h (mem_ptsOn.1 hx).1, (mem_ptsOn.1 hx).2⟩

theorem ptsOn_of_lev {l : Ω} (h : S.lev l = 0) (W : Finset Ω) : S.ptsOn W l = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => S.I_right (mem_ptsOn.1 hx).2 h

/-- The prices for the line `l` that the elements of `W` pay together. -/
theorem sum_inc (S : Str Ω) (W : Finset Ω) (l : Ω) :
    ∑ x ∈ W, S.inc x l = #(S.ptsOn W l) * c (S.lev l) := by
  simp [inc, ptsOn, sum_ite]

/-! ### Closed sets -/

theorem closedIn_coe_iff {X : Finset Ω} : S.ClosedIn V X ↔ (X : Set Ω) ⊆ V ∧
    (∀ l ∈ V, l ∉ X → #(S.ptsOn X l) < N (S.lev l)) ∧ ∀ x ∈ V, x ∉ X → S.load X x ≤ a := by
  refine ⟨fun h => ⟨h.subset, fun l hl hl' => h.line l hl (by simpa using hl') _ (fun x hx =>
    mem_coe.2 (mem_ptsOn.1 hx).1) fun x hx => (mem_ptsOn.1 hx).2, fun x hx hx' =>
    h.point x hx (by simpa using hx') _ subset_rfl⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, ?_, ?_⟩⟩
  · intro l hl hl' T hT hT'
    exact (card_le_card fun x hx => mem_ptsOn.2 ⟨mem_coe.1 (hT hx), hT' x hx⟩).trans_lt
      (h₂ l hl (by simpa using hl'))
  · intro x hx hx' F hF
    exact (load_mono (coe_subset.1 hF) x).trans (h₃ x hx (by simpa using hx'))

theorem closedIn_self (V : Set Ω) : S.ClosedIn V V :=
  ⟨subset_rfl, fun _ h h' => (h' h).elim, fun _ h h' => (h' h).elim⟩

theorem closedIn_empty (V : Set Ω) : S.ClosedIn V ∅ := by
  refine ⟨Set.empty_subset V, fun l _ _ T hT _ => ?_, fun x _ _ F hF => ?_⟩
  · have : T = ∅ := by simpa [Set.subset_empty_iff] using hT
    simpa [this] using N_pos _
  · have : F = ∅ := by simpa [Set.subset_empty_iff] using hF
    simpa [this, load] using a_pos.le

theorem closedIn_singleton {x : Ω} (hx : x ∈ V) : S.ClosedIn V {x} := by
  refine ⟨Set.singleton_subset_iff.2 hx, fun l _ _ T hT hT' => ?_, fun y _ _ F hF => ?_⟩
  · have hT : T ⊆ {x} := by simpa [← coe_subset] using hT
    by_cases h : S.lev l = 0
    · have : T = ∅ := eq_empty_of_forall_notMem fun y hy => S.I_right (hT' y hy) h
      simpa [this] using N_pos _
    · exact (card_le_card hT).trans_lt (two_le_N h)
  · have hF : F ⊆ {x} := by simpa [← coe_subset] using hF
    refine (load_mono hF y).trans ?_
    rw [load, sum_singleton]
    by_cases h : S.I y x
    · rw [inc_eq h]
      exact (c_lt_a (S.I_right h)).le
    · rw [inc_eq_zero h]
      exact a_pos.le

theorem ClosedIn.inter (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y) : S.ClosedIn V (X ∩ Y) := by
  refine ⟨Set.inter_subset_left.trans hX.subset, fun l hl hl' T hT hT' => ?_,
    fun x hx hx' F hF => ?_⟩
  · by_cases h : l ∈ X
    · exact hY.line l hl (fun h' => hl' ⟨h, h'⟩) T (hT.trans Set.inter_subset_right) hT'
    · exact hX.line l hl h T (hT.trans Set.inter_subset_left) hT'
  · by_cases h : x ∈ X
    · exact hY.point x hx (fun h' => hx' ⟨h, h'⟩) F (hF.trans Set.inter_subset_right)
    · exact hX.point x hx h F (hF.trans Set.inter_subset_left)

theorem ClosedIn.trans (hY : S.ClosedIn V Y) (hX : S.ClosedIn Y X) : S.ClosedIn V X := by
  refine ⟨hX.subset.trans hY.subset, fun l hl hl' T hT hT' => ?_, fun x hx hx' F hF => ?_⟩
  · by_cases h : l ∈ Y
    · exact hX.line l h hl' T hT hT'
    · exact hY.line l hl h T (hT.trans hX.subset) hT'
  · by_cases h : x ∈ Y
    · exact hX.point x h hx' F hF
    · exact hY.point x hx h F (hF.trans hX.subset)

/-- A closed subset of `V` is closed in every subset of `V` that contains it. -/
theorem ClosedIn.mono (hX : S.ClosedIn V X) (h : X ⊆ V') (hV : V' ⊆ V) : S.ClosedIn V' X :=
  ⟨h, fun l hl => hX.line l (hV hl), fun x hx => hX.point x (hV hx)⟩

/-- The trace of a closed set on a subset. -/
theorem ClosedIn.inter_right (hX : S.ClosedIn V X) (hV : V' ⊆ V) : S.ClosedIn V' (X ∩ V') :=
  ⟨Set.inter_subset_right,
    fun l hl hl' T hT hT' =>
      hX.line l (hV hl) (fun h => hl' ⟨h, hl⟩) T (hT.trans Set.inter_subset_left) hT',
    fun x hx hx' F hF =>
      hX.point x (hV hx) (fun h => hx' ⟨h, hx⟩) F (hF.trans Set.inter_subset_left)⟩

/-- The union of an increasing sequence of closed sets is closed. -/
theorem closedIn_iUnion {U : ℕ → Set Ω} (hU : Monotone U) (h : ∀ n, S.ClosedIn V (U n)) :
    S.ClosedIn V (⋃ n, U n) := by
  have key : ∀ T : Finset Ω, (T : Set Ω) ⊆ ⋃ n, U n → ∃ n, (T : Set Ω) ⊆ U n := fun T hT =>
    hU.directed_le.exists_mem_subset_of_finset_subset_biUnion hT
  refine ⟨Set.iUnion_subset fun n => (h n).subset, fun l hl hl' T hT hT' => ?_,
    fun x hx hx' F hF => ?_⟩
  · obtain ⟨n, hn⟩ := key T hT
    exact (h n).line l hl (fun h' => hl' (Set.mem_iUnion.2 ⟨n, h'⟩)) T hn hT'
  · obtain ⟨n, hn⟩ := key F hF
    exact (h n).point x hx (fun h' => hx' (Set.mem_iUnion.2 ⟨n, h'⟩)) F hn

/-! ### The predimension as a sum over pairs and triples -/

open scoped Classical in
/-- The sum of the prices of the edges between `X` and `Y` without discounts. -/
noncomputable def edges (S : Str Ω) (X Y : Finset Ω) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, if S.R x y then θ 1 else 0

open scoped Classical in
/-- The sum of the discounts that the lines in `F` give to edges between `X` and `Y`. -/
noncomputable def discs (S : Str Ω) (X Y F : Finset Ω) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, if S.R x y then S.support F x y else 0

/-- The sum of the prices for the incidences between points in `X` and lines in `F`. -/
noncomputable def incs (S : Str Ω) (X F : Finset Ω) : ℝ := ∑ x ∈ X, S.load F x

theorem adj_comm {x y : Ω} : S.R x y ↔ S.R y x := ⟨S.R_symm, S.R_symm⟩

/-- Only points are adjacent. -/
theorem not_R_of_lev {y : Ω} (h : S.lev y ≠ 0) (x : Ω) : ¬ S.R x y := fun h' =>
  h (S.R_left (S.R_symm h'))

theorem price_comm (S : Str Ω) (F : Finset Ω) (x y : Ω) : S.price F x y = S.price F y x := by
  have h : S.support F x y = S.support F y x := sum_congr rfl fun l _ => S.disc_comm x y l
  by_cases h' : S.R x y
  · simp [price, h', adj_comm.1 h', h]
  · simp [price, h', mt adj_comm.1 h']

theorem sum_price (X Y F : Finset Ω) :
    ∑ x ∈ X, ∑ y ∈ Y, S.price F x y = S.edges X Y - S.discs X Y F := by
  simp only [edges, discs, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : S.R x y <;> simp [price, h]

theorem δ_eq (X : Finset Ω) :
    S.δ X = ∑ x ∈ X, S.weight x - S.incs X X - (S.edges X X - S.discs X X X) / 2 := by
  rw [δ, sum_price, incs]

theorem edges_comm (X Y : Finset Ω) : S.edges X Y = S.edges Y X := by
  rw [edges, sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : S.R x y
  · simp [h, adj_comm.1 h]
  · simp [h, mt adj_comm.1 h]

theorem discs_comm (X Y F : Finset Ω) : S.discs X Y F = S.discs Y X F := by
  rw [discs, sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have h : S.support F y x = S.support F x y := sum_congr rfl fun l _ => S.disc_comm y x l
  by_cases h' : S.R x y
  · simp [h', adj_comm.1 h', h]
  · simp [h', mt adj_comm.1 h']

theorem incs_nonneg (S : Str Ω) (X F : Finset Ω) : 0 ≤ S.incs X F :=
  sum_nonneg fun x _ => S.load_nonneg F x

theorem edges_nonneg (S : Str Ω) (X Y : Finset Ω) : 0 ≤ S.edges X Y := by
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  split_ifs
  exacts [(θ_pos 1).le, le_rfl]

theorem discs_nonneg (S : Str Ω) (X Y F : Finset Ω) : 0 ≤ S.discs X Y F := by
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  split_ifs
  exacts [S.support_nonneg F x y, le_rfl]

/-- The prices of the incidences, summed over the lines. -/
theorem incs_eq_sum (S : Str Ω) (X F : Finset Ω) :
    S.incs X F = ∑ l ∈ F, #(S.ptsOn X l) * c (S.lev l) := by
  simp only [incs, load]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => S.sum_inc X l

/-- If `F` consists of points, then there are no incidences with elements of `F` as lines. -/
theorem incs_eq_zero {F : Finset Ω} (h : ∀ l ∈ F, S.lev l = 0) (X : Finset Ω) : S.incs X F = 0 :=
  sum_eq_zero fun x _ => sum_eq_zero fun l hl => inc_of_lev (h l hl) x

/-- If `F` consists of points, then its elements give no discounts. -/
theorem discs_eq_zero {F : Finset Ω} (h : ∀ l ∈ F, S.lev l = 0) (X Y : Finset Ω) :
    S.discs X Y F = 0 := by
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  have : S.support F x y = 0 := sum_eq_zero fun l hl => disc_of_lev (h l hl) x y
  rw [this, ite_self]

variable [DecidableEq Ω]

theorem load_union {F G : Finset Ω} (h : Disjoint F G) (x : Ω) :
    S.load (F ∪ G) x = S.load F x + S.load G x :=
  sum_union h

theorem support_union {F G : Finset Ω} (h : Disjoint F G) (x y : Ω) :
    S.support (F ∪ G) x y = S.support F x y + S.support G x y :=
  sum_union h

theorem incs_union_left {X Y : Finset Ω} (h : Disjoint X Y) (F : Finset Ω) :
    S.incs (X ∪ Y) F = S.incs X F + S.incs Y F :=
  sum_union h

theorem incs_union_right {F G : Finset Ω} (h : Disjoint F G) (X : Finset Ω) :
    S.incs X (F ∪ G) = S.incs X F + S.incs X G := by
  simp only [incs, load_union h, sum_add_distrib]

theorem edges_union_left {X Y : Finset Ω} (h : Disjoint X Y) (Z : Finset Ω) :
    S.edges (X ∪ Y) Z = S.edges X Z + S.edges Y Z :=
  sum_union h

theorem edges_union_right {X Y : Finset Ω} (h : Disjoint X Y) (Z : Finset Ω) :
    S.edges Z (X ∪ Y) = S.edges Z X + S.edges Z Y := by
  simp only [edges_comm Z, edges_union_left h]

theorem discs_union_left {X Y : Finset Ω} (h : Disjoint X Y) (Z F : Finset Ω) :
    S.discs (X ∪ Y) Z F = S.discs X Z F + S.discs Y Z F :=
  sum_union h

theorem discs_union_middle {X Y : Finset Ω} (h : Disjoint X Y) (Z F : Finset Ω) :
    S.discs Z (X ∪ Y) F = S.discs Z X F + S.discs Z Y F := by
  simp only [discs_comm Z, discs_union_left h]

theorem discs_union_right {F G : Finset Ω} (h : Disjoint F G) (X Y : Finset Ω) :
    S.discs X Y (F ∪ G) = S.discs X Y F + S.discs X Y G := by
  simp only [discs, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs
  exacts [support_union h x y, (add_zero 0).symm]

/-- The predimension of a disjoint union. -/
theorem δ_union {X P : Finset Ω} (h : Disjoint X P) :
    S.δ (X ∪ P) = S.δ X + S.δ P - S.incs X P - S.incs P X - S.edges X P +
      (S.discs X X P + S.discs P P X) / 2 + S.discs X P X + S.discs X P P := by
  simp only [δ_eq, sum_union h, incs_union_left h, incs_union_right h, edges_union_left h,
    edges_union_right h, discs_union_left h, discs_union_middle h, discs_union_right h,
    edges_comm P X, discs_comm P X]
  ring

/-- Adding a point. -/
theorem δ_insert_point {X : Finset Ω} {x : Ω} (hx : x ∉ X) (h : S.lev x = 0) :
    S.δ (insert x X) = S.δ X + a - S.load X x - ∑ y ∈ X, S.price X x y := by
  have hP : ∀ l ∈ ({x} : Finset Ω), S.lev l = 0 := by simpa using h
  have hR : S.edges {x} {x} = 0 := by simp [edges, S.R_irrefl x]
  have hD : S.discs {x} {x} X = 0 := by simp [discs, S.R_irrefl x]
  have hδ : S.δ {x} = a := by
    rw [δ_eq, incs_eq_zero hP, discs_eq_zero hP, hR, sum_singleton, weight]
    simp [h]
  have hsum : ∑ y ∈ X, S.price X x y = S.edges X {x} - S.discs X {x} X := by
    rw [← sum_price]
    exact sum_congr rfl fun y _ => by rw [sum_singleton, S.price_comm X x y]
  have hi : S.incs {x} X = S.load X x := sum_singleton _ _
  rw [insert_eq, union_comm, δ_union (disjoint_singleton_right.2 hx), hδ, hsum, hi, hD,
    incs_eq_zero hP, discs_eq_zero hP, discs_eq_zero hP]
  ring

open scoped Classical in
/-- Adding a line. The last sum counts every edge twice. -/
theorem δ_insert_line {X : Finset Ω} {l : Ω} (hl : l ∉ X) (h : S.lev l ≠ 0) :
    S.δ (insert l X) = S.δ X + b (S.lev l) - #(S.ptsOn X l) * c (S.lev l) +
      ε (S.lev l) * (∑ x ∈ S.ptsOn X l, ∑ y ∈ S.ptsOn X l, if S.R x y then 1 else 0) / 2 := by
  have hI : ∀ y, ¬ S.I l y := fun y h' => h (S.I_left h')
  have hR : ∀ x, ¬ S.R x l := not_R_of_lev h
  have hload : ∀ F, S.load F l = 0 := fun F => sum_eq_zero fun y _ => inc_eq_zero (hI y)
  have he : ∀ Y, S.edges Y {l} = 0 := fun Y => by simp [edges, hR]
  have hd : ∀ Y F, S.discs Y {l} F = 0 := fun Y F => by simp [discs, hR]
  have hδ : S.δ {l} = b (S.lev l) := by
    rw [δ_eq, he, hd, incs, sum_singleton, sum_singleton, hload, weight]
    simp [h]
  have hi : S.incs {l} X = 0 := by rw [incs, sum_singleton, hload]
  have hi' : S.incs X {l} = #(S.ptsOn X l) * c (S.lev l) := by rw [incs_eq_sum, sum_singleton]
  have hD : S.discs X X {l} =
      ε (S.lev l) * ∑ x ∈ S.ptsOn X l, ∑ y ∈ S.ptsOn X l, if S.R x y then 1 else 0 := by
    rw [mul_sum, ptsOn, sum_filter, discs]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : S.I x l
    · rw [ite_eq_left hx, mul_sum, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : S.I y l <;> by_cases hxy : S.R x y <;> simp [support, disc, hx, hy, hxy]
    · rw [ite_eq_right hx]
      exact sum_eq_zero fun y _ => by simp [support, disc, hx]
  rw [insert_eq, union_comm, δ_union (disjoint_singleton_right.2 hl), hδ, hi, hi', he, hd, hd, hd,
    hD]
  ring

/-- The predimensions of the union and of the intersection of two sets. -/
theorem δ_union_add_δ_inter (X Y : Finset Ω) :
    S.δ (X ∪ Y) + S.δ (X ∩ Y) = S.δ X + S.δ Y - S.incs (X \ Y) (Y \ X) - S.incs (Y \ X) (X \ Y) -
      ∑ x ∈ X \ Y, ∑ y ∈ Y \ X, S.price (X ∪ Y) x y +
      (S.discs (X \ Y) (X \ Y) (Y \ X) + S.discs (Y \ X) (Y \ X) (X \ Y)) / 2 +
      S.discs (X \ Y) (X ∩ Y) (Y \ X) + S.discs (Y \ X) (X ∩ Y) (X \ Y) := by
  have key : ∀ H A B : Finset Ω, Disjoint H A → Disjoint H B → Disjoint A B →
      S.δ (H ∪ A ∪ B) + S.δ H = S.δ (H ∪ A) + S.δ (H ∪ B) - S.incs A B - S.incs B A -
        ∑ x ∈ A, ∑ y ∈ B, S.price (H ∪ A ∪ B) x y + (S.discs A A B + S.discs B B A) / 2 +
        S.discs A H B + S.discs B H A := by
    intro H A B h₁ h₂ h₃
    have h₄ : Disjoint (H ∪ A) B := disjoint_union_left.2 ⟨h₂, h₃⟩
    rw [sum_price, δ_union h₄, δ_union h₁, δ_union h₂]
    simp only [incs_union_left h₁, incs_union_right h₁, edges_union_left h₁, discs_union_left h₁,
      discs_union_middle h₁, discs_union_right h₁, discs_union_right h₄, discs_comm A H,
      discs_comm B H]
    ring
  have hX : X ∩ Y ∪ X \ Y = X := by rw [union_comm, sdiff_union_inter]
  have hY : X ∩ Y ∪ Y \ X = Y := by rw [union_comm, inter_comm, sdiff_union_inter]
  have h := key (X ∩ Y) (X \ Y) (Y \ X) (disjoint_sdiff_inter X Y).symm
    (by rw [inter_comm]; exact (disjoint_sdiff_inter Y X).symm) disjoint_sdiff_sdiff
  rwa [hX, hY, union_sdiff_self_eq_union] at h

end Str

end P0111
