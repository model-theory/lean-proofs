module

public import Formalized.P0111.FlagMap

/-!
# P0111: the cost of a path

This file prepares the comparison of two flags that have some lines in common. It contains the
predimension of a path of new points over a finite set, some estimates, and the construction of
points that lie on the lines of given flags and have no other relations.
-/

@[expose] public section

namespace P0111

open Finset Str

/-! ### The predimension of a path -/

namespace Str

variable {Ω : Type*} {S : Str Ω} [DecidableEq Ω]

/-- Adding points to a set of lines does not change the loads. -/
theorem load_union_points {X P : Finset Ω} (hP : ∀ x ∈ P, S.lev x = 0) (x : Ω) :
    S.load (X ∪ P) x = S.load X x := by
  refine (sum_subset subset_union_left fun l hl hlX => ?_).symm
  exact inc_of_lev (hP l ((mem_union.1 hl).resolve_left hlX)) x

theorem support_union_points {X P : Finset Ω} (hP : ∀ x ∈ P, S.lev x = 0) (x y : Ω) :
    S.support (X ∪ P) x y = S.support X x y := by
  refine (sum_subset subset_union_left fun l hl hlX => ?_).symm
  exact disc_of_lev (hP l ((mem_union.1 hl).resolve_left hlX)) x y

/-- **The predimension of a path.** Let `v 0, …, v (n - 1)` be different points outside the finite
set `X`. Let `A k` be the set of the neighbours of `v k` in `X`, and let `v j` and `v k` be adjacent
if and only if `j` and `k` differ by `1`. -/
theorem δ_path {X : Finset Ω} {v : ℕ → Ω} {A : ℕ → Finset Ω} {n : ℕ}
    (hinj : ∀ j < n, ∀ k < n, v j = v k → j = k) (hX : ∀ k < n, v k ∉ X)
    (h0 : ∀ k < n, S.lev (v k) = 0) (hA : ∀ k < n, A k ⊆ X)
    (hadj : ∀ k < n, ∀ y ∈ X, S.R (v k) y ↔ y ∈ A k)
    (hpath : ∀ k < n, ∀ j < n, S.R (v k) (v j) ↔ j + 1 = k ∨ k + 1 = j) :
    S.δ (X ∪ (range n).image v) = S.δ X +
      ∑ k ∈ range n, (a - S.load X (v k) - ∑ y ∈ A k, (θ 1 - S.support X (v k) y)) -
      ∑ k ∈ range (n - 1), (θ 1 - S.support X (v (k + 1)) (v k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (fun j hj k hk => hinj j (by omega) k (by omega)) (fun k hk => hX k (by omega))
      (fun k hk => h0 k (by omega)) (fun k hk => hA k (by omega)) (fun k hk => hadj k (by omega))
      fun k hk j hj => hpath k (by omega) j (by omega)
    have hP : ∀ x ∈ (range n).image v, S.lev x = 0 := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      exact h0 k (by have := mem_range.1 hk; omega)
    have hvn : v n ∉ X ∪ (range n).image v := by
      rw [mem_union, not_or]
      refine ⟨hX n (by omega), fun h => ?_⟩
      obtain ⟨k, hk, e⟩ := mem_image.1 h
      have := hinj k (by have := mem_range.1 hk; omega) n (by omega) e
      have := mem_range.1 hk
      omega
    have hdisj : Disjoint X ((range n).image v) := disjoint_left.2 fun x hx hx' => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hx'
      exact hX k (by have := mem_range.1 hk; omega) hx
    have hset : X ∪ (range (n + 1)).image v = insert (v n) (X ∪ (range n).image v) := by
      rw [range_add_one, image_insert, union_insert]
    have hprice : ∀ y, S.price (X ∪ (range n).image v) (v n) y = S.price X (v n) y := fun y => by
      unfold price
      rw [support_union_points hP]
    have h₁ : ∑ y ∈ X, S.price X (v n) y = ∑ y ∈ A n, (θ 1 - S.support X (v n) y) := by
      have h₀ : ∀ y ∈ X, y ∉ A n → S.price X (v n) y = 0 := fun y hy hyA =>
        ite_eq_right fun h => hyA ((hadj n (by omega) y hy).1 h)
      rw [← sum_subset (hA n (by omega)) h₀]
      exact sum_congr rfl fun y hy =>
        ite_eq_left ((hadj n (by omega) y (hA n (by omega) hy)).2 hy)
    have h₂ : ∑ y ∈ (range n).image v, S.price X (v n) y =
        ∑ k ∈ range (n + 1 - 1), (θ 1 - S.support X (v (k + 1)) (v k)) -
          ∑ k ∈ range (n - 1), (θ 1 - S.support X (v (k + 1)) (v k)) := by
      rw [sum_image fun j hj k hk => hinj j (by have := mem_range.1 (mem_coe.1 hj); omega) k
        (by have := mem_range.1 (mem_coe.1 hk); omega), Nat.add_sub_cancel]
      cases n with
      | zero => simp
      | succ n =>
        rw [sum_range_succ, sum_range_succ (fun k => θ 1 - S.support X (v (k + 1)) (v k)),
          Nat.add_sub_cancel, add_sub_cancel_left]
        have h₃ : ∑ k ∈ range n, S.price X (v (n + 1)) (v k) = 0 := sum_eq_zero fun k hk => by
          have hk := mem_range.1 hk
          refine ite_eq_right fun h => ?_
          have := (hpath (n + 1) (by omega) k (by omega)).1 h
          omega
        rw [h₃, zero_add]
        exact ite_eq_left ((hpath (n + 1) (by omega) n (by omega)).2 (.inl rfl))
    rw [hset, δ_insert_point hvn (h0 n (by omega)), load_union_points hP, sum_union hdisj,
      sum_congr rfl fun y _ => hprice y, sum_congr rfl fun y _ => hprice y, h₁, h₂, ih,
      sum_range_succ]
    ring

end Str

/-! ### Numbers -/

/-- The levels `1, …, q` and `m`. -/
def levels (q m : ℕ) : Finset ℕ := insert m (Icc 1 q)

theorem sum_levels {q m : ℕ} (h : q < m) (f : ℕ → ℝ) :
    ∑ i ∈ levels q m, f i = f m + ∑ i ∈ Icc 1 q, f i :=
  sum_insert fun h' => by have := (mem_Icc.1 h').2; omega

/-- The price of an edge between two points whose common lines have the levels `1, …, q` and `m`. -/
theorem price_levels {q m : ℕ} (h : q < m) :
    θ 1 - ∑ i ∈ levels q m, ε i = θ (q + 1) - ε m := by
  rw [sum_levels h, sum_ε]
  ring

/-- The weight that is left for a point on lines of the levels `1, …, q + 1` and `m`, and the price
of an edge between two points whose common lines have the levels `1, …, q` and `m`. -/
theorem levels_estimate {q m : ℕ} (h : q + 1 < m) :
    0 < θ (q + 1) - ε m ∧
      4 * (θ (q + 1) - ε m) ≤ a - ∑ i ∈ levels (q + 1) m, c i ∧
      a - ∑ i ∈ levels (q + 1) m, c i < c (q + 1) ∧
      a - ∑ i ∈ levels (q + 1) m, c i ≤ (N (q + 2) - 3) * (θ (q + 1) - ε m) := by
  have h₁ : ε m ≤ θ (q + 1) / 2 := by
    have h₁ := ε_anti (show q + 2 ≤ m by omega)
    have h₂ := ε_le_θ (q + 2)
    have h₃ := two_mul_θ_succ_le (q + 1)
    linarith
  have hθ := θ_pos (q + 1)
  have hε := ε_pos m
  -- the weight is at least `c (q + 3)`
  have h₂ : c (q + 3) ≤ a - ∑ i ∈ levels (q + 1) m, c i := by
    obtain ⟨j, hj, hj'⟩ : ∃ j, j ∉ levels (q + 1) m ∧ q + 2 ≤ j ∧ j ≤ q + 3 := by
      simp only [levels, mem_insert, mem_Icc, not_or]
      by_cases e : m = q + 2
      · exact ⟨q + 3, by omega, by omega⟩
      · exact ⟨q + 2, by omega, by omega⟩
    have h₃ : ∑ i ∈ insert j (levels (q + 1) m), c i ≤ ∑ i ∈ Icc 1 (max m (q + 3)), c i := by
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => (c_pos i).le
      simp only [levels, mem_insert, mem_Icc] at hi
      rw [mem_Icc]
      omega
    have h₄ := sum_c_lt (max m (q + 3))
    have h₅ : c (q + 3) ≤ c j := c_anti hj'.2
    rw [sum_insert hj] at h₃
    linarith
  have h₃ : 4 * θ (q + 1) ≤ c (q + 3) := by
    have h₃ : θ (q + 1) * (2 ^ 14 * 64 ^ (q + 1) * (N (q + 1) : ℝ) ^ 3) ≤ 1 :=
      θ_mul_le (Nat.succ_ne_zero q)
    have h₄ := le_c (q + 3)
    have h₅ : (1 : ℝ) ≤ N (q + 1) := by exact_mod_cast N_pos (q + 1)
    have h₆ : (1 : ℝ) ≤ (N (q + 1) : ℝ) ^ 3 := one_le_pow₀ h₅
    have h₇ : (4 : ℝ) ^ (q + 1) ≤ 64 ^ (q + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h₈ : (0 : ℝ) < 4 ^ (q + 1) := by positivity
    have h₉ : θ (q + 1) * (2 ^ 14 * 4 ^ (q + 1)) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hθ.le) h₃
      nlinarith [mul_le_mul h₇ h₆ zero_le_one (by positivity : (0 : ℝ) ≤ 64 ^ (q + 1))]
    refine le_trans ?_ h₄
    rw [show q + 3 = (q + 1) + 2 by rfl, pow_add, le_div_iff₀ (by positivity)]
    nlinarith
  have h₄ : a - ∑ i ∈ levels (q + 1) m, c i < c (q + 1) / 2 := by
    have := lt_sum_c (q + 1)
    rw [sum_levels h]
    linarith [c_pos m]
  have h₅ : c (q + 1) ≤ 1 := c_le_one (Nat.succ_ne_zero q)
  have h₆ := four_le_N_mul_θ (q + 1)
  have h₇ : (4 : ℝ) ≤ N (q + 2) := by
    have h₈ := two_pow_le_N (q + 2)
    have h₉ : 4 ≤ 2 ^ (q + 2) := by
      rw [pow_add]
      have := Nat.one_le_two_pow (n := q)
      omega
    exact_mod_cast h₉.trans h₈
  refine ⟨by linarith, by linarith, by linarith [c_pos (q + 1)], ?_⟩
  rw [show q + 1 + 1 = q + 2 by rfl] at h₆
  have h₈ : (0 : ℝ) ≤ N (q + 2) - 3 := by linarith
  have h₉ : (N (q + 2) - 3) * (θ (q + 1) / 2) ≤ (N (q + 2) - 3) * (θ (q + 1) - ε m) :=
    mul_le_mul_of_nonneg_left (by linarith) h₈
  nlinarith

/-- **A balanced sequence.** Let `1 ≤ r`. The numbers `s k = ⌊(k + 1) * (r - 1)⌋ - ⌊k * (r - 1)⌋`
satisfy `(j - i) + s i + ⋯ + s j < (j - i + 1) * r` for `i ≤ j`, and
`s 0 + ⋯ + s (n - 1) > n * (r - 1) - 1`. -/
theorem exists_balanced {r : ℝ} (hr : 1 ≤ r) : ∃ s : ℕ → ℕ,
    (∀ i j, i ≤ j → ((j - i : ℕ) : ℝ) + ∑ k ∈ Icc i j, (s k : ℝ) < ((j - i : ℕ) + 1) * r) ∧
      (∀ k, (s k : ℝ) < r) ∧ ∀ n : ℕ, n * (r - 1) - 1 < ∑ k ∈ range n, (s k : ℝ) := by
  set α := r - 1 with hα
  have hα0 : 0 ≤ α := sub_nonneg.2 hr
  set F : ℕ → ℕ := fun k => ⌊k * α⌋₊ with hF
  have hmono : Monotone F := fun i j hij =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hα0)
  have hle : ∀ k : ℕ, (F k : ℝ) ≤ k * α := fun k =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) hα0)
  have hlt : ∀ k : ℕ, k * α < F k + 1 := fun k => Nat.lt_floor_add_one _
  have hcast : ∀ k, ((F (k + 1) - F k : ℕ) : ℝ) = F (k + 1) - F k := fun k =>
    Nat.cast_sub (hmono (Nat.le_succ k))
  have hsum : ∀ i j, i ≤ j → ∑ k ∈ Icc i j, ((F (k + 1) - F k : ℕ) : ℝ) = F (j + 1) - F i := by
    intro i j hij
    rw [sum_congr rfl fun k _ => hcast k, ← Ico_add_one_right_eq_Icc,
      sum_Ico_sub (fun k => (F k : ℝ)) (by omega)]
  refine ⟨fun k => F (k + 1) - F k, fun i j hij => ?_, fun k => ?_, fun n => ?_⟩
  · have h₁ := hle (j + 1)
    have h₂ := hlt i
    have h₃ : ((j - i : ℕ) : ℝ) = j - i := Nat.cast_sub hij
    rw [hsum i j hij, h₃]
    push_cast at h₁
    nlinarith
  · have h₁ := hle (k + 1)
    have h₂ := hlt k
    dsimp only
    rw [hcast]
    push_cast at h₁
    nlinarith
  · have h₁ := hlt n
    rw [sum_congr rfl fun k _ => hcast k, sum_range_sub (fun k => (F k : ℝ))]
    have h₂ : F 0 = 0 := by simp [hF]
    rw [h₂]
    push_cast
    linarith

/-! ### Points on the lines of given flags -/

variable {S : Str ℕ}

/-- Every strong set that contains the lines of a flag can be enlarged by `M` points that lie on the
flag and on no other lines. -/
theorem Rich.exists_points_on_flag (hS : Rich S) {I : Finset ℕ} {L : ℕ → ℕ} (hL : S.IsFlag I L)
    (hw : 4 * (θ 1 - ∑ i ∈ I, ε i) ≤ a - ∑ i ∈ I, c i) (h0 : 0 < a - ∑ i ∈ I, c i) {H : Finset ℕ}
    (hH : S.StrongIn Set.univ (H : Set ℕ)) (hLH : ∀ i ∈ I, L i ∈ H) (M : ℕ) :
    ∃ H' K : Finset ℕ, H ⊆ H' ∧ S.StrongIn Set.univ (H' : Set ℕ) ∧ K ⊆ H' ∧ Disjoint K H ∧
      #K = M ∧ (∀ l ∈ H', S.lev l ≠ 0 → l ∈ H) ∧
        ∀ y ∈ K, S.OnFlag I L y ∧ ∀ l ∈ H, S.I y l ↔ l ∈ I.image L := by
  induction M with
  | zero => exact ⟨H, ∅, subset_rfl, hH, empty_subset H, disjoint_empty_left H, card_empty,
      fun l hl _ => hl, by simp⟩
  | succ M ih =>
    obtain ⟨H', K, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := ih
    obtain ⟨v, hv, hvL, hvl, -, hvs⟩ := hS.exists_point_on_flag hL hw h₂
      (fun i hi => h₁ (hLH i hi)) (empty_subset H') (by simp) (by simpa using h0)
    refine ⟨insert v H', insert v K, h₁.trans (subset_insert v H'), hvs, insert_subset_insert v h₃,
      disjoint_insert_left.2 ⟨fun h => hv (h₁ h), h₄⟩, ?_, fun l hl hl0 => ?_, fun y hy => ?_⟩
    · rw [card_insert_of_notMem fun h => hv (h₃ h), h₅]
    · obtain rfl | hl := mem_insert.1 hl
      exacts [absurd hvL.1 hl0, h₆ l hl hl0]
    · obtain rfl | hy := mem_insert.1 hy
      exacts [⟨hvL, fun l hl => hvl l (h₁ hl)⟩, h₇ y hy]

/-- For flags `L 0, L 1, …` with the same levels and with lines in the finite set `B` there are a
finite strong set `H ⊇ B` and disjoint sets `A 0, …, A (n - 1)` of points in `H` with given numbers
of elements such that the lines in `H` through the points of `A k` are those of the flag `L k`. -/
theorem Rich.exists_points_on_flags (hS : Rich S) {I : Finset ℕ} {L : ℕ → ℕ → ℕ}
    (hL : ∀ k, S.IsFlag I (L k)) (hw : 4 * (θ 1 - ∑ i ∈ I, ε i) ≤ a - ∑ i ∈ I, c i)
    (h0 : 0 < a - ∑ i ∈ I, c i) {B : Finset ℕ} (hB : ∀ k, ∀ i ∈ I, L k i ∈ B) (s : ℕ → ℕ) (n : ℕ) :
    ∃ (H : Finset ℕ) (A : ℕ → Finset ℕ), B ⊆ H ∧ S.StrongIn Set.univ (H : Set ℕ) ∧
      (∀ k < n, #(A k) = s k) ∧ (∀ k, n ≤ k → A k = ∅) ∧ (∀ k, A k ⊆ H) ∧
        (∀ k k', k ≠ k' → Disjoint (A k) (A k')) ∧
          ∀ k, ∀ y ∈ A k, S.OnFlag I (L k) y ∧ ∀ l ∈ H, S.I y l ↔ l ∈ I.image (L k) := by
  induction n with
  | zero =>
    exact ⟨S.hull Set.univ B, fun _ => ∅, hS.good.subset_hull (Set.subset_univ _),
      hS.good.strongIn_hull (Set.subset_univ _), by simp, by simp, fun _ => empty_subset _,
      fun _ _ _ => disjoint_empty_left _, by simp⟩
  | succ n ih =>
    obtain ⟨H, A, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := ih
    obtain ⟨H', K, k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := hS.exists_points_on_flag (hL n) hw h0 h₂
      (fun i hi => h₁ (hB n i hi)) (s n)
    have hlines : ∀ k, ∀ y, S.OnFlag I (L k) y → (∀ l ∈ H, S.I y l ↔ l ∈ I.image (L k)) →
        ∀ l ∈ H', S.I y l ↔ l ∈ I.image (L k) := fun k y hy hy' l hl => by
      refine ⟨fun h => (hy' l (k₆ l hl (S.I_right h))).1 h, fun h => ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      exact hy.2 i hi
    have hne : ∀ k, k ≠ n → Function.update A n K k = A k := fun k hk =>
      Function.update_of_ne hk K A
    have hself : Function.update A n K n = K := Function.update_self n K A
    refine ⟨H', Function.update A n K, h₁.trans k₁, k₂, fun k hk => ?_, fun k hk => ?_,
      fun k => ?_, fun k k' hkk' => ?_, fun k y hy => ?_⟩
    · by_cases e : k = n
      · rw [e, hself, k₅]
      · rw [hne k e, h₃ k (by omega)]
    · rw [hne k (by omega), h₄ k (by omega)]
    · by_cases e : k = n
      · rw [e, hself]
        exact k₃
      · rw [hne k e]
        exact (h₅ k).trans k₁
    · by_cases e : k = n
      · rw [e, hself, hne k' fun e' => hkk' (e.trans e'.symm)]
        exact k₄.mono_right (h₅ k')
      · by_cases e' : k' = n
        · rw [e', hself, hne k e]
          exact (k₄.mono_right (h₅ k)).symm
        · rw [hne k e, hne k' e']
          exact h₆ k k' hkk'
    · by_cases e : k = n
      · subst e
        rw [hself] at hy
        exact ⟨(k₇ y hy).1, hlines k y (k₇ y hy).1 (k₇ y hy).2⟩
      · rw [hne k e] at hy
        exact ⟨(h₇ k y hy).1, hlines k y (h₇ k y hy).1 (h₇ k y hy).2⟩

end P0111
