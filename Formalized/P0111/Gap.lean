module

public import Formalized.P0111.Submodular

/-!
# P0111: the values of the predimension

* `Str.δ_ne`: two closed sets, one of which properly contains the other, have different
  predimensions. This is the reason for the choice of an irrational number `a`.
* `Str.exists_reduced`: lines through few points can be removed from a closed set.
* `Str.δ_sub_mem`: if the levels are at most `m`, and if the discount `ε m` is replaced by the
  slightly larger number `θ m`, then the predimension of a set with `p` points is `p * a` plus a
  multiple of `θ m / 2`.
* `Str.gap`: positive differences of values are not arbitrarily small if there are not too many
  points.
* `Str.finite_values`: if the numbers of points and the levels are bounded, then the predimension
  has only finitely many values in every bounded interval.
-/

@[expose] public section

namespace P0111

open Finset

namespace Str

variable {Ω : Type*} {S : Str Ω} {V : Set Ω}

/-! ### Adding elements one at a time -/

/-- If every step from `X'` to `X` that adds one element increases the predimension, then `δ X'` is
smaller than `δ X`. -/
theorem δ_lt_of_insert [DecidableEq Ω] {X X' : Finset Ω} (h : X' ⊂ X)
    (hstep : ∀ Y : Finset Ω, X' ⊆ Y → Y ⊆ X → ∀ z ∈ X, z ∉ Y → S.δ Y < S.δ (insert z Y)) :
    S.δ X' < S.δ X := by
  have key : ∀ P : Finset Ω, P ⊆ X \ X' → S.δ X' ≤ S.δ (X' ∪ P) ∧
      (P.Nonempty → S.δ X' < S.δ (X' ∪ P)) := by
    intro P
    induction P using Finset.induction_on with
    | empty => simp
    | insert z P hzP ih =>
      intro hP
      have h₁ := mem_sdiff.1 (hP (mem_insert_self z P))
      have h₂ := ih ((subset_insert z P).trans hP)
      have h₃ := hstep (X' ∪ P) subset_union_left
        (union_subset h.1 (((subset_insert z P).trans hP).trans sdiff_subset)) z h₁.1
        (by simp [h₁.2, hzP])
      rw [union_insert]
      exact ⟨h₂.1.trans h₃.le, fun _ => h₂.1.trans_lt h₃⟩
  have h₁ := (key (X \ X') subset_rfl).2 (sdiff_nonempty.2 h.2)
  rwa [union_sdiff_of_subset h.1] at h₁

/-- If only lines are added to a set, then the points on a given line remain the same. -/
theorem ptsOn_eq_of_subset {X X' : Finset Ω} (h : X' ⊆ X) (hl : ∀ l ∈ X, l ∉ X' → S.lev l ≠ 0)
    (l : Ω) : S.ptsOn X l = S.ptsOn X' l := by
  ext x
  simp only [mem_ptsOn]
  refine ⟨fun hx => ⟨?_, hx.2⟩, fun hx => ⟨h hx.1, hx.2⟩⟩
  by_contra hx'
  exact hl x hx.1 hx' (S.I_left hx.2)

/-- Lines through few points increase the predimension. -/
theorem δ_lt_of_lines {X X' : Finset Ω} (h : X' ⊂ X)
    (hl : ∀ l ∈ X, l ∉ X' → S.lev l ≠ 0 ∧ #(S.ptsOn X' l) < N (S.lev l)) : S.δ X' < S.δ X := by
  classical
  refine δ_lt_of_insert h fun Y h₁ h₂ l hlX hlY => ?_
  obtain ⟨h₃, h₄⟩ := hl l hlX fun h => hlY (h₁ h)
  have h₅ : (#(S.ptsOn Y l) : ℝ) + 1 ≤ N (S.lev l) := by
    rw [ptsOn_eq_of_subset h₁ (fun z hz hz' => (hl z (h₂ hz) hz').1) l]
    exact_mod_cast h₄
  rw [δ_insert_line hlY h₃, b]
  have h₆ : 0 ≤ ε (S.lev l) *
      (∑ x ∈ S.ptsOn Y l, ∑ y ∈ S.ptsOn Y l, if S.R x y then (1 : ℝ) else 0) / 2 :=
    div_nonneg (mul_nonneg (ε_pos _).le (sum_nonneg fun x _ => sum_nonneg fun y _ => by
      split_ifs <;> norm_num)) two_pos.le
  nlinarith [c_pos (S.lev l)]

/-- All lines through few points can be removed from the closed set `X`, except for the elements of
a given set `F`. The set remains closed, the points remain the same, and the predimension becomes
smaller if a line is removed. -/
theorem exists_reduced {X F : Finset Ω} (hX : S.ClosedIn V X) (hF : F ⊆ X) :
    ∃ X' ⊆ X, F ⊆ X' ∧ S.ClosedIn V X' ∧ S.pts X' = S.pts X ∧ (X' ≠ X → S.δ X' < S.δ X) ∧
      ∀ l ∈ X', l ∉ F → S.lev l ≠ 0 → N (S.lev l) ≤ #(S.ptsOn X' l) := by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := closedIn_coe_iff.1 hX
  set X' : Finset Ω := X.filter fun l => l ∈ F ∨ S.lev l = 0 ∨ N (S.lev l) ≤ #(S.ptsOn X l)
    with hX'
  have hsub : X' ⊆ X := filter_subset _ _
  have hlines : ∀ l ∈ X, l ∉ X' → S.lev l ≠ 0 ∧ #(S.ptsOn X l) < N (S.lev l) := by
    intro l hl hl'
    simp only [hX', mem_filter, not_and, not_or, not_le] at hl'
    exact (hl' hl).2
  have hon : ∀ l, S.ptsOn X l = S.ptsOn X' l :=
    ptsOn_eq_of_subset hsub fun l hl hl' => (hlines l hl hl').1
  refine ⟨X', hsub, fun x hx => mem_filter.2 ⟨hF hx, .inl hx⟩, ?_, ?_, fun hne => ?_, ?_⟩
  · refine closedIn_coe_iff.2 ⟨(coe_subset.2 hsub).trans h₁, fun l hl hl' => ?_, fun x hx hx' => ?_⟩
    · rw [← hon]
      by_cases hlX : l ∈ X
      · exact (hlines l hlX hl').2
      · exact h₂ l hl hlX
    · by_cases hxX : x ∈ X
      · have : S.load X' x = 0 := sum_eq_zero fun l _ =>
          ite_eq_right fun hI => (hlines x hxX hx').1 (S.I_left hI)
        exact this.trans_le a_pos.le
      · refine (sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => ?_).trans (h₃ x hx hxX)
        unfold inc
        split_ifs
        exacts [(c_pos _).le, le_rfl]
  · ext x
    simp only [mem_pts]
    refine ⟨fun hx => ⟨hsub hx.1, hx.2⟩, fun hx => ⟨mem_filter.2 ⟨hx.1, .inr (.inl hx.2)⟩, hx.2⟩⟩
  · exact δ_lt_of_lines (hsub.ssubset_of_ne hne) fun l hl hl' => hon l ▸ hlines l hl hl'
  · intro l hl hlF h0
    rw [← hon]
    exact ((mem_filter.1 hl).2.resolve_left hlF).resolve_left h0

/-! ### The predimension as a multiple of `a` plus a multiple of `θ m / 2` -/

/-- A symmetric sum over pairs of different elements is twice an element of a given subgroup if all
its terms belong to the subgroup. -/
theorem exists_sum_eq_two_mul (H : AddSubgroup ℝ) {g : Ω → Ω → ℝ} (hs : ∀ x y, g x y = g y x)
    (h0 : ∀ x, g x x = 0) (X : Finset Ω) (h : ∀ x ∈ X, ∀ y ∈ X, g x y ∈ H) :
    ∃ r ∈ H, ∑ x ∈ X, ∑ y ∈ X, g x y = 2 * r := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨0, H.zero_mem, by simp⟩
  | insert x X hx ih =>
    obtain ⟨r, hr, e⟩ := ih fun y hy z hz => h y (mem_insert_of_mem hy) z (mem_insert_of_mem hz)
    refine ⟨r + ∑ y ∈ X, g x y, H.add_mem hr (H.sum_mem fun y hy =>
      h x (mem_insert_self x X) y (mem_insert_of_mem hy)), ?_⟩
    have h₁ : ∑ y ∈ X, g y x = ∑ y ∈ X, g x y := sum_congr rfl fun y _ => hs y x
    simp only [sum_insert hx, h0, sum_add_distrib, e, h₁]
    ring

open scoped Classical in
/-- The lines of level `m` in `X` through the points `x` and `y`. -/
noncomputable def commonLines (S : Str Ω) (m : ℕ) (X : Finset Ω) (x y : Ω) : Finset Ω :=
  X.filter fun l => S.lev l = m ∧ S.I x l ∧ S.I y l

open scoped Classical in
/-- The number of triples that consist of two adjacent points `x`, `y` in `X` and of a line of level
`m` in `X` through both of them. -/
noncomputable def edgeTriples (S : Str Ω) (m : ℕ) (X : Finset Ω) : ℕ :=
  ∑ x ∈ X, ∑ y ∈ X, if S.R x y then #(S.commonLines m X x y) else 0

theorem edgeTriples_mono (m : ℕ) {X Y : Finset Ω} (h : Y ⊆ X) :
    S.edgeTriples m Y ≤ S.edgeTriples m X := by
  classical
  refine (sum_le_sum_of_subset h).trans (sum_le_sum fun x _ => (sum_le_sum_of_subset h).trans
    (sum_le_sum fun y _ => ?_))
  split_ifs
  exacts [card_le_card (filter_subset_filter _ h), le_rfl]

open scoped Classical in
/-- If `ε m` is replaced by `θ m`, then all prices and discounts for lines of level at most `m` are
multiples of `θ m / 2`. -/
theorem price_sub_mem {m : ℕ} (hm : m ≠ 0) {X : Finset Ω} (hX : ∀ l ∈ X, S.lev l ≤ m) (x y : Ω) :
    (S.price X x y - if S.R x y then θ (m + 1) * #(S.commonLines m X x y) else 0) ∈ Mult m := by
  unfold price
  split_ifs
  · have h : θ 1 - S.support X x y - θ (m + 1) * #(S.commonLines m X x y) = θ 1 - ∑ l ∈ X,
        (S.disc x y l + if S.lev l = m ∧ S.I x l ∧ S.I y l then θ (m + 1) else 0) := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, support, commonLines]
      ring
    rw [h]
    refine sub_mem (θ_mem_mult (Nat.one_le_iff_ne_zero.2 hm)) (sum_mem fun l hl => ?_)
    unfold disc
    by_cases hI : S.I x l ∧ S.I y l
    · by_cases hlm : S.lev l = m
      · simp only [hI, hlm, and_self, ite_true, ε, sub_add_cancel]
        exact θ_mem_mult le_rfl
      · have : S.lev l + 1 ≤ m := lt_of_le_of_ne (hX l hl) hlm
        simp only [hI, hlm, and_self, ite_true, false_and, ite_false, ε, add_zero]
        exact sub_mem (θ_mem_mult (by omega)) (θ_mem_mult this)
    · simp only [hI, and_false, ite_false, add_zero]
      exact zero_mem _
  · simp

/-- Let all levels in `X` be at most `m`. If `ε m` is replaced by `θ m`, then the predimension of
`X` becomes a multiple of `a` plus a multiple of `θ m / 2`. -/
theorem δ_sub_mem {m : ℕ} (hm : m ≠ 0) {X : Finset Ω} (hX : ∀ l ∈ X, S.lev l ≤ m) :
    S.δ X - #(S.pts X) * a + θ (m + 1) * S.edgeTriples m X / 2 ∈ Mult m := by
  classical
  obtain ⟨r, hr, e⟩ := exists_sum_eq_two_mul (Mult m)
    (g := fun x y => S.price X x y - if S.R x y then θ (m + 1) * #(S.commonLines m X x y) else 0)
    (fun x y => by
      have h₁ : S.R x y ↔ S.R y x := ⟨S.R_symm, S.R_symm⟩
      have h₂ : S.commonLines m X x y = S.commonLines m X y x :=
        filter_congr fun l _ => and_congr_right fun _ => and_comm
      simp only [price, h₁, h₂, support_comm X x y])
    (fun x => by simp [price, S.R_irrefl x]) X fun x _ y _ => price_sub_mem hm hX x y
  have h₁ : ∑ x ∈ X, S.weight x = #(S.pts X) * a + ∑ x ∈ X with S.lev x ≠ 0, b (S.lev x) := by
    rw [← sum_filter_add_sum_filter_not X fun x => S.lev x = 0]
    congr 1
    · rw [← nsmul_eq_mul, ← sum_const, pts]
      refine sum_congr (by congr!) fun x hx => ?_
      simp [weight, (mem_pts.1 hx).2]
    · exact sum_congr rfl fun x hx => by simp [weight, (mem_filter.1 hx).2]
  have h₂ : ∑ x ∈ X, ∑ y ∈ X, (if S.R x y then θ (m + 1) * (#(S.commonLines m X x y) : ℝ) else 0) =
      θ (m + 1) * S.edgeTriples m X := by
    simp only [edgeTriples, Nat.cast_sum, mul_sum, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
  simp only [sum_sub_distrib, h₂] at e
  have h₃ : S.δ X - #(S.pts X) * a + θ (m + 1) * S.edgeTriples m X / 2 =
      ∑ x ∈ X with S.lev x ≠ 0, b (S.lev x) - ∑ x ∈ X, S.load X x - r := by
    rw [δ, h₁]
    linarith
  rw [h₃]
  refine sub_mem (sub_mem (sum_mem fun x hx => b_mem_mult (hX x (mem_filter.1 hx).1))
    (sum_mem fun x _ => sum_mem fun l hl => ?_)) hr
  unfold inc
  split_ifs
  exacts [c_mem_mult (hX l hl), zero_mem _]

/-- If all levels in `X` are at most `M`, then the predimension of `X` is a multiple of `a` plus a
multiple of `θ (M + 1) / 2`. -/
theorem δ_sub_mem' {M : ℕ} {X : Finset Ω} (hX : ∀ l ∈ X, S.lev l ≤ M) :
    S.δ X - #(S.pts X) * a ∈ Mult (M + 1) := by
  classical
  have h₁ := S.δ_sub_mem M.succ_ne_zero fun l hl => (hX l hl).trans M.le_succ
  have h₂ : S.edgeTriples (M + 1) X = 0 := by
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ite_eq_right_iff.2 fun _ => ?_
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun l hl hl' => ?_)
    have := hX l hl
    omega
  simpa [h₂] using h₁

/-! ### No ties, and finitely many values -/

/-- **No ties.** -/
theorem δ_ne {X X' : Finset Ω} (h : S.ClosedIn (X : Set Ω) X') (hX : X' ⊂ X) : S.δ X' ≠ S.δ X := by
  classical
  by_cases hp : ∃ x ∈ X, x ∉ X' ∧ S.lev x = 0
  · obtain ⟨x, hx, hx', h0⟩ := hp
    intro e
    obtain ⟨M, hM⟩ : ∃ M, ∀ l ∈ X, S.lev l ≤ M := ⟨X.sup S.lev, fun l hl => le_sup hl⟩
    have h₁ : S.pts X' ⊂ S.pts X := by
      refine (ssubset_iff_of_subset fun y hy => ?_).2 ⟨x, mem_pts.2 ⟨hx, h0⟩, fun h => ?_⟩
      · exact mem_pts.2 ⟨hX.1 (mem_pts.1 hy).1, (mem_pts.1 hy).2⟩
      · exact hx' (mem_pts.1 h).1
    have h₂ := card_lt_card h₁
    have h₃ := sub_mem (δ_sub_mem' fun l hl => hM l (hX.1 hl)) (δ_sub_mem' hM)
    refine mul_a_notMem_mult (Nat.sub_ne_zero_of_lt h₂) (M + 1) ?_
    rw [Nat.cast_sub h₂.le]
    convert h₃ using 1
    rw [e]
    ring
  · push Not at hp
    refine (δ_lt_of_lines hX fun l hl hl' => ⟨hp l hl hl', ?_⟩).ne
    exact (closedIn_coe_iff.1 h).2.1 l hl hl'

/-- The predimensions of finite sets with at most `P` points and with levels at most `M` have only
finitely many values between `0` and `Q`. The finite set of values does not depend on the
structure. -/
theorem finite_values (P M : ℕ) (Q : ℝ) : ∃ T : Set ℝ, T.Finite ∧
    ∀ {Ω : Type*} (S : Str Ω) (X : Finset Ω), #(S.pts X) ≤ P → (∀ l ∈ X, S.lev l ≤ M) →
      0 ≤ S.δ X → S.δ X ≤ Q → S.δ X ∈ T := by
  have hθ : 0 < θ (M + 1) / 2 := half_pos (θ_pos _)
  obtain ⟨K, hK⟩ := exists_nat_ge ((|Q| + P) / (θ (M + 1) / 2))
  rw [div_le_iff₀ hθ] at hK
  refine ⟨(fun q : ℕ × ℤ => q.1 * a + q.2 • (θ (M + 1) / 2)) ''
    (range (P + 1) ×ˢ Icc (-K : ℤ) K : Finset (ℕ × ℤ)), (finite_toSet _).image _, ?_⟩
  intro Ω S X hP hM h0 hQ
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 (δ_sub_mem' hM)
  refine ⟨(#(S.pts X), z), mem_coe.2 (mem_product.2 ⟨mem_range.2 (by omega), ?_⟩), ?_⟩
  · have hP' : (#(S.pts X) : ℝ) ≤ P := by exact_mod_cast hP
    have h₁ : (#(S.pts X) : ℝ) * a ≤ P := by
      nlinarith [a_lt_one, a_pos, (Nat.cast_nonneg #(S.pts X) : (0 : ℝ) ≤ _)]
    have h₂ : 0 ≤ (#(S.pts X) : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) a_pos.le
    rw [zsmul_eq_mul] at hz
    have h₃ := le_abs_self Q
    have h₄ := abs_nonneg Q
    refine mem_Icc.2 ⟨?_, ?_⟩
    · have : (-K : ℝ) ≤ z := le_of_mul_le_mul_right (by linarith) hθ
      exact_mod_cast this
    · have : (z : ℝ) ≤ K := le_of_mul_le_mul_right (by linarith) hθ
      exact_mod_cast this
  · simp only [hz]
    ring

/-! ### The gap -/

/-- A bound for the number of triples that consist of an edge and of a line of level `m` through
both endpoints. -/
theorem edgeTriples_le (m : ℕ) (X : Finset Ω) :
    S.edgeTriples m X ≤ #(S.pts X) * (#(S.pts X) * #(X.filter fun l => S.lev l = m)) := by
  classical
  have hR : ∀ {x y : Ω}, (if S.R x y then #(S.commonLines m X x y) else 0) ≠ 0 → S.R x y := by
    intro x y h
    by_contra h'
    exact h (ite_eq_right h')
  refine (sum_le_sum_of_ne_zero (t := S.pts X) fun x hx h => ?_).trans
    (sum_le_card_nsmul _ _ _ fun x _ => (sum_le_sum_of_ne_zero (t := S.pts X)
      fun y hy h => ?_).trans (sum_le_card_nsmul _ _ _ fun y _ => ?_))
  · obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero h
    exact mem_pts.2 ⟨hx, S.R_left (hR hy)⟩
  · exact mem_pts.2 ⟨hy, S.R_left (S.R_symm (hR h))⟩
  · split_ifs
    exacts [card_le_card (monotone_filter_right _ fun l _ hl => hl.1), Nat.zero_le _]

/-- A set with only lines through many points and with a predimension that is not negative has few
lines of a given level. -/
theorem card_lines_mul_le {X : Finset Ω} (hX : S.Sparse 4 (X : Set Ω)) (h0 : 0 ≤ S.δ X)
    (hl : ∀ l ∈ X, S.lev l ≠ 0 → N (S.lev l) ≤ #(S.ptsOn X l)) {m : ℕ} (hm : m ≠ 0) :
    #(X.filter fun l => S.lev l = m) * c m ≤ 4 * #(S.pts X) := by
  classical
  have h₁ := δ_le_of_heavy hX (empty_subset X) fun l hlX _ => hl l hlX
  have h₂ : #(X.filter fun l => S.lev l = m) * c m ≤
      ∑ l ∈ X with l ∉ (∅ : Finset Ω) ∧ S.lev l ≠ 0, c (S.lev l) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_congr rfl fun l hl => ?_).trans_le (sum_le_sum_of_subset_of_nonneg
      (f := fun l => c (S.lev l)) (fun l hl => ?_) fun l _ _ => (c_pos _).le)
    · rw [(mem_filter.1 hl).2]
    · obtain ⟨h₃, h₄⟩ := mem_filter.1 hl
      exact mem_filter.2 ⟨h₃, notMem_empty l, h₄ ▸ hm⟩
  simp only [filter_empty, sum_empty, add_zero] at h₁
  linarith

/-- A positive multiple of `θ m / 2` is at least `θ m / 2`. -/
theorem half_θ_le_of_mem {m : ℕ} {r : ℝ} (h : r ∈ Mult m) (h0 : 0 < r) : θ m / 2 ≤ r := by
  obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  have hθ : 0 < θ m / 2 := half_pos (θ_pos _)
  rw [zsmul_eq_mul] at h0 ⊢
  have h₁ : (0 : ℝ) < z := pos_of_mul_pos_left h0 hθ.le
  have h₂ : (1 : ℝ) ≤ z := by exact_mod_cast h₁
  exact le_mul_of_one_le_left hθ.le h₂

/-- **The gap.** Let `X` have fewer than `N (m + 1)` points and only lines through many points. Then
the predimension of a subset of `X` that is smaller than `δ X` is smaller by at least `θ m / 8`. -/
theorem gap {X Y : Finset Ω} (hX : S.Sparse 4 (X : Set Ω)) (h0 : 0 ≤ S.δ X)
    (hl : ∀ l ∈ X, S.lev l ≠ 0 → N (S.lev l) ≤ #(S.ptsOn X l)) {m : ℕ} (hm : m ≠ 0)
    (hp : #(S.pts X) < N (m + 1)) (hY : Y ⊆ X) (h : S.δ Y < S.δ X) : S.δ Y + θ m / 8 ≤ S.δ X := by
  classical
  -- the levels are at most `m`
  have hlev : ∀ l ∈ X, S.lev l ≤ m := by
    intro l hlX
    by_contra! hlt
    have h₁ := (hl l hlX (by omega)).trans (card_le_card fun x hx =>
      mem_pts.2 ⟨(mem_ptsOn.1 hx).1, S.I_left (mem_ptsOn.1 hx).2⟩)
    exact absurd ((N_mono hlt).trans h₁) (not_le.2 hp)
  -- the difference between `δ` and a predimension whose values are multiples of `θ m / 2`
  obtain ⟨a', ha', h₁, h₂⟩ := exists_near_a m
  set D : Finset Ω → ℝ := fun Z =>
    (a' - a) * #(S.pts Z) + θ (m + 1) * S.edgeTriples m Z / 2 with hD
  have hmem : ∀ Z ⊆ X, S.δ Z + D Z ∈ Mult m := by
    intro Z hZ
    have h₃ := add_mem (δ_sub_mem hm fun l hl => hlev l (hZ hl))
      ((Mult m).nsmul_mem ha' #(S.pts Z))
    convert h₃ using 1
    simp only [hD, nsmul_eq_mul]
    ring
  have hθ := θ_pos (m + 1)
  have hDY : D Y ≤ D X := by
    have h₃ : (#(S.pts Y) : ℝ) ≤ #(S.pts X) := by
      exact_mod_cast card_le_card fun x hx =>
        mem_pts.2 ⟨hY (mem_pts.1 hx).1, (mem_pts.1 hx).2⟩
    have h₄ : (S.edgeTriples m Y : ℝ) ≤ S.edgeTriples m X := by exact_mod_cast edgeTriples_mono m hY
    have h₅ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.2 h₁)
    have h₆ := mul_le_mul_of_nonneg_left h₄ hθ.le
    simp only [hD]
    linarith
  have hDY0 : 0 ≤ D Y := add_nonneg (mul_nonneg (sub_nonneg.2 h₁) (Nat.cast_nonneg _))
    (div_nonneg (mul_nonneg hθ.le (Nat.cast_nonneg _)) two_pos.le)
  -- the difference is small
  have hDX : D X ≤ θ m / 8 := by
    refine le_trans ?_ (error_le hp)
    set t : ℝ := (#(S.pts X) : ℝ) with ht
    have ht0 : 0 ≤ t := Nat.cast_nonneg _
    have hc := c_pos m
    have h₃ : (S.edgeTriples m X : ℝ) ≤ t * (t * #(X.filter fun l => S.lev l = m)) := by
      rw [ht]
      exact_mod_cast S.edgeTriples_le m X
    have h₄ : (#(X.filter fun l => S.lev l = m) : ℝ) ≤ 4 * t / c m :=
      (le_div_iff₀ hc).2 (card_lines_mul_le hX h0 hl hm)
    have h₅ : (S.edgeTriples m X : ℝ) ≤ 4 * t ^ 3 / c m := by
      refine h₃.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ ht0) ht0).trans_eq
        ?_)
      ring
    have h₆ := mul_le_mul_of_nonneg_left h₅ hθ.le
    have h₇ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 h₂) ht0
    have h₈ : 0 ≤ θ (m + 1) * (4 * t ^ 3 / c m) := by positivity
    simp only [hD]
    linarith
  -- the comparison
  have h₃ := half_θ_le_of_mem (m := m) (r := (S.δ X + D X) - (S.δ Y + D Y))
    (sub_mem (hmem X subset_rfl) (hmem Y hY)) (by linarith)
  have h₄ := θ_pos m
  linarith

end Str

end P0111
