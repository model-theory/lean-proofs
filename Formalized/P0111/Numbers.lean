module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Log

/-!
# P0111: the numbers

The weights and prices of the construction, and the function that controls the number of points. The
sequences `N` and `θ` are powers of two whose exponents are defined by a recursion, so that in
`N 1, 1 / θ 1, N 2, 1 / θ 2, …` every number is much larger than the one before.

* `P0111.a`: the weight of a point.
* `P0111.b i`: the weight of a line of level `i`.
* `P0111.c i`: the price that a point pays for lying on a line of level `i`.
* `P0111.θ 1`: the price of an edge.
* `P0111.ε i`: the discount for an edge between two points on a line of level `i`.
* `P0111.N i`: the number of points that force a line of level `i`.
* `P0111.η i`: a bound for discounts that exceed the price.
* `P0111.f t`: a lower bound for the predimension of a closed set with `t` points.

All prices `c i` together are equal to `a`, and all discounts `ε i` together are equal to `θ 1`. The
levels of lines begin with `1`; the values at `0` have no meaning, except that `N 0 = 1`.
-/

@[expose] public section

namespace P0111

open Finset

/-- The exponents of `N i` and of `1 / θ i`, as powers of two. -/
def expo : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i + 1 =>
    ((expo i).1 + 2 ^ ((expo i).2 + 2),
      (expo i).2 + 14 + 6 * (i + 1) + 3 * ((expo i).1 + 2 ^ ((expo i).2 + 2)))

/-- The number of points that force a line of level `i`. -/
def N (i : ℕ) : ℕ := 2 ^ (expo i).1

/-- The price of an edge between two points that have one common line of each level below `i`. -/
noncomputable def θ (i : ℕ) : ℝ := (1 / 2) ^ (expo i).2

/-- The price that a point pays for lying on a line of level `i`. -/
noncomputable def c (i : ℕ) : ℝ := 3 / 4 ^ i - θ i

/-- The discount for an edge between two points on a line of level `i`. -/
noncomputable def ε (i : ℕ) : ℝ := θ i - θ (i + 1)

/-- The weight of a line of level `i`. -/
noncomputable def b (i : ℕ) : ℝ := (N i - 1 / 2) * c i

/-- The weight of a point. -/
noncomputable def a : ℝ := 1 - ∑' i, θ (i + 1)

/-- A bound for discounts that exceed the price of an edge. -/
noncomputable def η (i : ℕ) : ℝ := 36 * N i * ε i / c i ^ 3

/-- The largest `m` such that `N m ≤ 2 ^ j`. -/
def lvl (j : ℕ) : ℕ := Nat.findGreatest (fun m => (expo m).1 ≤ j) j

/-- The lower bound for the predimension of a closed set with `t` points. It is unbounded, but it
grows so slowly that `f t ≤ f s + θ m / 8` if `t ≤ 2 * s` and `N m ≤ t < N (m + 1)`. -/
noncomputable def f (t : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 (Nat.log 2 t), if lvl j = 0 then 0 else θ (lvl j) / 8

/-! ### The exponents

Let `k i` and `n i` be the two components of `expo i`, so `N i = 2 ^ k i` and `θ i = 1 / 2 ^ n i`.
The recursion says `k (i + 1) = k i + 2 ^ (n i + 2)` and
`n (i + 1) = n i + 14 + 6 * (i + 1) + 3 * k (i + 1)`.
-/

theorem expo_succ_fst (i : ℕ) : (expo (i + 1)).1 = (expo i).1 + 2 ^ ((expo i).2 + 2) := rfl

theorem expo_succ_snd (i : ℕ) :
    (expo (i + 1)).2 = (expo i).2 + 14 + 6 * (i + 1) + 3 * (expo (i + 1)).1 := rfl

theorem expo_fst_mono : Monotone fun i => (expo i).1 :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

theorem expo_snd_mono : Monotone fun i => (expo i).2 :=
  monotone_nat_of_le_succ fun i => by
    simp only [expo_succ_snd]
    omega

theorem four_mul_le_expo_fst (i : ℕ) : 4 * i ≤ (expo i).1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : 2 ^ 2 ≤ 2 ^ ((expo i).2 + 2) := Nat.pow_le_pow_right two_pos (by omega)
    rw [expo_succ_fst]
    omega

theorem two_mul_le_expo_snd (i : ℕ) : 2 * i ≤ (expo i).2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [expo_succ_snd]
    omega

/-! ### Elementary properties -/

theorem N_zero : N 0 = 1 := rfl

theorem N_mono : Monotone N := fun _ _ h => Nat.pow_le_pow_right two_pos (expo_fst_mono h)

theorem N_pos (i : ℕ) : 0 < N i := Nat.two_pow_pos _

theorem two_le_N {i : ℕ} (hi : i ≠ 0) : 2 ≤ N i := by
  have := four_mul_le_expo_fst i
  calc 2 = 2 ^ 1 := rfl
    _ ≤ N i := Nat.pow_le_pow_right two_pos (by omega)

theorem two_pow_le_N (i : ℕ) : 2 ^ i ≤ N i := by
  have := four_mul_le_expo_fst i
  exact Nat.pow_le_pow_right two_pos (by omega)

theorem lt_N (i : ℕ) : i < N i := Nat.lt_two_pow_self.trans_le (two_pow_le_N i)

theorem θ_pos (i : ℕ) : 0 < θ i := pow_pos (by norm_num) _

/-- The recursion for the prices `θ i`. The estimates in this file follow from it. -/
theorem θ_succ_mul (i : ℕ) :
    θ (i + 1) * (2 ^ 14 * 64 ^ (i + 1) * (N (i + 1) : ℝ) ^ 3) = θ i := by
  have h₁ : (64 : ℝ) ^ (i + 1) = 2 ^ (6 * (i + 1)) := by
    rw [pow_mul]
    norm_num
  have h₂ : (N (i + 1) : ℝ) ^ 3 = 2 ^ (3 * (expo (i + 1)).1) := by
    rw [N, Nat.cast_pow, ← pow_mul, mul_comm]
    norm_num
  rw [h₁, h₂, ← pow_add, ← pow_add, θ, θ, expo_succ_snd, add_assoc, add_assoc, pow_add, mul_assoc,
    ← add_assoc, ← mul_pow]
  norm_num

theorem two_mul_θ_succ_le (i : ℕ) : 2 * θ (i + 1) ≤ θ i := by
  have h₁ : (1 : ℝ) ≤ N (i + 1) := by exact_mod_cast N_pos (i + 1)
  have h₂ : (1 : ℝ) ≤ 64 ^ (i + 1) := one_le_pow₀ (by norm_num)
  have h₃ : (1 : ℝ) ≤ (N (i + 1) : ℝ) ^ 3 := one_le_pow₀ h₁
  have h₄ : (2 : ℝ) ≤ 2 ^ 14 * 64 ^ (i + 1) * (N (i + 1) : ℝ) ^ 3 := by nlinarith
  rw [← θ_succ_mul i, mul_comm]
  exact mul_le_mul_of_nonneg_left h₄ (θ_pos _).le

theorem θ_anti : Antitone θ :=
  antitone_nat_of_succ_le fun i => by linarith [two_mul_θ_succ_le i, θ_pos (i + 1)]

theorem θ_le (i : ℕ) : θ i ≤ 1 / 4 ^ i := by
  have h : (1 / 4 ^ i : ℝ) = (1 / 2) ^ (2 * i) := by
    rw [pow_mul, one_div, ← inv_pow]
    norm_num
  rw [h]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (two_mul_le_expo_snd i)

theorem θ_le_one (i : ℕ) : θ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem ε_pos (i : ℕ) : 0 < ε i := by
  rw [ε]
  linarith [two_mul_θ_succ_le i, θ_pos (i + 1)]

theorem ε_anti : Antitone ε :=
  antitone_nat_of_succ_le fun i => by
    rw [ε, ε]
    linarith [two_mul_θ_succ_le i, θ_pos (i + 1 + 1)]

theorem ε_le_θ (i : ℕ) : ε i ≤ θ i := sub_le_self _ (θ_pos _).le

theorem θ_succ_le_ε (i : ℕ) : θ (i + 1) ≤ ε i := by
  rw [ε]
  linarith [two_mul_θ_succ_le i]

theorem θ_le_two_mul_ε (i : ℕ) : θ i ≤ 2 * ε i := by
  rw [ε]
  linarith [two_mul_θ_succ_le i]

theorem le_c (i : ℕ) : 2 / 4 ^ i ≤ c i := by
  have h : (3 / 4 ^ i : ℝ) = 2 / 4 ^ i + 1 / 4 ^ i := by ring
  rw [c, h]
  linarith [θ_le i]

theorem c_le (i : ℕ) : c i ≤ 3 / 4 ^ i := sub_le_self _ (θ_pos _).le

theorem c_pos (i : ℕ) : 0 < c i := lt_of_lt_of_le (by positivity) (le_c i)

theorem c_anti : Antitone c :=
  antitone_nat_of_succ_le fun i => by
    have h : (3 / 4 ^ (i + 1) : ℝ) = 3 / 4 * (1 / 4 ^ i) := by
      rw [pow_succ]
      ring
    have h' : (2 / 4 ^ i : ℝ) = 2 * (1 / 4 ^ i) := by ring
    have : (0 : ℝ) < 1 / 4 ^ i := by positivity
    linarith [c_le (i + 1), le_c i]

theorem c_le_one {i : ℕ} (hi : i ≠ 0) : c i ≤ 1 := by
  have h : c i ≤ c 1 := c_anti (Nat.one_le_iff_ne_zero.2 hi)
  have h' := c_le 1
  norm_num at h'
  linarith

theorem b_pos (i : ℕ) : 0 < b i := by
  have h : (1 : ℝ) ≤ N i := by exact_mod_cast N_pos i
  exact mul_pos (by linarith) (c_pos i)

/-- The prices `θ i` decrease at least as fast as a geometric sequence. -/
theorem θ_add_le (i m : ℕ) : θ (i + m + 1) ≤ (1 / 2) ^ i * θ (m + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := two_mul_θ_succ_le (i + m + 1)
    rw [show i + 1 + m + 1 = i + m + 1 + 1 by ring, pow_succ]
    linarith

/-- The weight `a` of a point is `1 - θ 1 - … - θ m - τ`, where the tail `τ` of the series is
positive and at most `2 * θ (m + 1)`. -/
theorem exists_tail (m : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 2 * θ (m + 1) ∧ a = 1 - ∑ i ∈ Icc 1 m, θ i - τ := by
  have hs (m : ℕ) : Summable fun i => θ (i + m + 1) :=
    Summable.of_nonneg_of_le (fun i => (θ_pos _).le) (fun i => θ_add_le i m)
      (summable_geometric_two.mul_right _)
  refine ⟨∑' i, θ (i + m + 1), (hs m).tsum_pos (fun i => (θ_pos _).le) 0 (θ_pos _), ?_, ?_⟩
  · calc ∑' i, θ (i + m + 1) ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i * θ (m + 1) :=
        (hs m).tsum_le_tsum (fun i => θ_add_le i m) (summable_geometric_two.mul_right _)
      _ = 2 * θ (m + 1) := by rw [tsum_mul_right, tsum_geometric_two]
  · have h₁ : ∑ i ∈ range m, θ (i + 1) = ∑ i ∈ Icc 1 m, θ i := by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]
    have h₂ := (hs 0).sum_add_tsum_nat_add m
    simp only [add_zero] at h₂
    rw [a, ← h₂, h₁]
    ring

theorem a_pos : 0 < a := by
  obtain ⟨τ, -, h, h'⟩ := exists_tail 0
  have := θ_le 1
  norm_num at this h h'
  linarith

theorem a_lt_one : a < 1 := by
  obtain ⟨τ, h, -, h'⟩ := exists_tail 0
  norm_num at h'
  linarith

/-! ### Sums and quotients -/

theorem sum_ε (m : ℕ) : ∑ i ∈ Icc 1 m, ε i = θ 1 - θ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih, ε]
    ring

theorem sum_c (m : ℕ) : ∑ i ∈ Icc 1 m, c i = 1 - 1 / 4 ^ m - ∑ i ∈ Icc 1 m, θ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih, c, pow_succ]
    ring

theorem sum_c_lt (m : ℕ) : ∑ i ∈ Icc 1 m, c i < a := by
  obtain ⟨τ, -, h, h'⟩ := exists_tail m
  have h₁ := θ_le (m + 1)
  have h₂ : (1 / 4 ^ (m + 1) : ℝ) = 1 / 4 ^ m / 4 := by
    rw [pow_succ]
    ring
  have h₃ : (0 : ℝ) < 1 / 4 ^ m := by positivity
  rw [sum_c, h']
  linarith

theorem lt_sum_c (m : ℕ) : a < ∑ i ∈ Icc 1 m, c i + c m / 2 := by
  obtain ⟨τ, h, -, h'⟩ := exists_tail m
  have h₁ := le_c m
  have h₂ : (2 / 4 ^ m : ℝ) = 2 * (1 / 4 ^ m) := by ring
  rw [sum_c, h']
  linarith

/-- The price `θ i` is much smaller than `1 / 64 ^ i` and than `1 / N i ^ 3`. -/
theorem θ_mul_le {i : ℕ} (hi : i ≠ 0) : θ i * (2 ^ 14 * 64 ^ i * (N i : ℝ) ^ 3) ≤ 1 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  exact (θ_succ_mul i).trans_le (θ_le_one i)

theorem ε_mul_c_le {i j : ℕ} (hi : i ≠ 0) (hij : i < j) : 64 * (ε j * c i) ≤ ε i * c j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
  have h₁ : θ (j + 1) * (2 ^ 14 * 64 ^ (j + 1)) ≤ θ i := by
    have h : (1 : ℝ) ≤ (N (j + 1) : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast N_pos (j + 1))
    calc θ (j + 1) * (2 ^ 14 * 64 ^ (j + 1))
        ≤ θ (j + 1) * (2 ^ 14 * 64 ^ (j + 1)) * (N (j + 1) : ℝ) ^ 3 :=
          le_mul_of_one_le_right (mul_nonneg (θ_pos _).le (by positivity)) h
      _ = θ j := by rw [← θ_succ_mul j]; ring
      _ ≤ θ i := θ_anti (Nat.lt_succ_iff.1 hij)
  have h₂ : (4 : ℝ) ^ (j + 1) ≤ 64 ^ (j + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₃ : (0 : ℝ) < 4 ^ (j + 1) := by positivity
  have h₄ : 2 ≤ c (j + 1) * 4 ^ (j + 1) := (div_le_iff₀ h₃).1 (le_c (j + 1))
  have h₅ : θ (j + 1) * (2 ^ 14 * 4 ^ (j + 1)) ≤ θ i :=
    (mul_le_mul_of_nonneg_left (by linarith) (θ_pos _).le).trans h₁
  refine le_of_mul_le_mul_right ?_ h₃
  calc 64 * (ε (j + 1) * c i) * 4 ^ (j + 1) ≤ 64 * (θ (j + 1) * 1) * 4 ^ (j + 1) := by
        have := mul_le_mul (ε_le_θ (j + 1)) (c_le_one hi) (c_pos i).le (θ_pos _).le
        gcongr
    _ ≤ θ i := by nlinarith [θ_pos (j + 1)]
    _ ≤ ε i * 2 := by linarith [θ_le_two_mul_ε i]
    _ ≤ ε i * (c (j + 1) * 4 ^ (j + 1)) := mul_le_mul_of_nonneg_left h₄ (ε_pos i).le
    _ = ε i * c (j + 1) * 4 ^ (j + 1) := by ring

theorem sq_N_mul_ε_le {i : ℕ} (hi : i ≠ 0) : 100 * ((N i : ℝ) ^ 2 * ε i) ≤ c i := by
  have h₁ : (1 : ℝ) ≤ N i := by exact_mod_cast N_pos i
  have h₂ : (4 : ℝ) ^ i ≤ 64 ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₃ : (0 : ℝ) < 4 ^ i := by positivity
  have h₄ : 2 ≤ c i * 4 ^ i := (div_le_iff₀ h₃).1 (le_c i)
  have h₅ : (N i : ℝ) ^ 2 ≤ (N i : ℝ) ^ 3 := pow_le_pow_right₀ h₁ (by norm_num)
  have h₆ : θ i * ((N i : ℝ) ^ 2 * 4 ^ i) ≤ θ i * ((N i : ℝ) ^ 3 * 64 ^ i) := by
    have := θ_pos i
    gcongr
  refine le_of_mul_le_mul_right ?_ h₃
  calc 100 * ((N i : ℝ) ^ 2 * ε i) * 4 ^ i ≤ 100 * ((N i : ℝ) ^ 2 * θ i) * 4 ^ i := by
        have := ε_le_θ i
        gcongr
    _ = 100 * (θ i * ((N i : ℝ) ^ 2 * 4 ^ i)) := by ring
    _ ≤ c i * 4 ^ i := by nlinarith [θ_mul_le hi]

theorem η_nonneg (i : ℕ) : 0 ≤ η i :=
  div_nonneg (mul_nonneg (by positivity) (ε_pos i).le) (pow_nonneg (c_pos i).le 3)

theorem η_le {i : ℕ} (hi : i ≠ 0) : η i ≤ 1 / (3000 * (N i : ℝ) ^ 2) := by
  have h₁ : (1 : ℝ) ≤ N i := by exact_mod_cast N_pos i
  have h₂ : (0 : ℝ) < 4 ^ i := by positivity
  have h₃ : 2 ≤ c i * 4 ^ i := (div_le_iff₀ h₂).1 (le_c i)
  have h₄ : 8 ≤ c i ^ 3 * 64 ^ i := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (c i * 4 ^ i) ^ 3 := pow_le_pow_left₀ (by norm_num) h₃ 3
      _ = c i ^ 3 * 64 ^ i := by
        rw [mul_pow, ← pow_mul, mul_comm i 3, pow_mul]
        norm_num
  rw [η, div_le_div_iff₀ (pow_pos (c_pos i) 3) (by positivity)]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 64 ^ i by positivity)
  calc 36 * N i * ε i * (3000 * (N i : ℝ) ^ 2) * 64 ^ i
      ≤ 36 * N i * θ i * (3000 * (N i : ℝ) ^ 2) * 64 ^ i := by
        have := ε_le_θ i
        gcongr
    _ = 108000 * (θ i * (64 ^ i * (N i : ℝ) ^ 3)) := by ring
    _ ≤ 1 * c i ^ 3 * 64 ^ i := by nlinarith [θ_mul_le hi]

theorem sum_half_pow_le (i M : ℕ) : ∑ j ∈ Icc i M, (1 / 2 : ℝ) ^ j ≤ 2 * (1 / 2) ^ i := by
  rcases lt_or_ge M i with h | h
  · rw [Icc_eq_empty (by omega), sum_empty]
    positivity
  · suffices h' : ∑ j ∈ Icc i M, (1 / 2 : ℝ) ^ j + (1 / 2) ^ M = 2 * (1 / 2) ^ i by
      linarith [show (0 : ℝ) < (1 / 2) ^ M by positivity]
    induction M, h using Nat.le_induction with
    | base => rw [Icc_self, sum_singleton, two_mul]
    | succ M h ih =>
      rw [sum_Icc_succ_top (by omega), ← ih, pow_succ]
      ring

theorem sum_η_le {i : ℕ} (hi : i ≠ 0) (M : ℕ) : ∑ j ∈ Icc i M, η j ≤ 1 / (100 * N i) := by
  have hN : (0 : ℝ) < N i := by exact_mod_cast N_pos i
  have h : ∀ j ∈ Icc i M, η j ≤ 1 / (200 * N i) * (1 / 2) ^ j := by
    intro j hj
    have hij := (mem_Icc.1 hj).1
    have h₁ : (N i : ℝ) ≤ N j := by exact_mod_cast N_mono hij
    have h₂ : (2 : ℝ) ^ j ≤ N j := by exact_mod_cast two_pow_le_N j
    calc η j ≤ 1 / (3000 * (N j : ℝ) ^ 2) := η_le (by omega)
      _ ≤ 1 / (200 * (N i * 2 ^ j)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have := mul_le_mul h₁ h₂ (by positivity) (by positivity)
        nlinarith
      _ = 1 / (200 * N i) * (1 / 2) ^ j := by
        rw [one_div_pow, one_div_mul_one_div, mul_assoc]
  calc ∑ j ∈ Icc i M, η j ≤ ∑ j ∈ Icc i M, 1 / (200 * N i) * (1 / 2 : ℝ) ^ j := sum_le_sum h
    _ = 1 / (200 * N i) * ∑ j ∈ Icc i M, (1 / 2 : ℝ) ^ j := by rw [mul_sum]
    _ ≤ 1 / (200 * N i) * (2 * 1) := by
      have h₁ := sum_half_pow_le i M
      have h₂ : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / (100 * N i) := by
      field_simp
      norm_num

theorem sum_cross_le (M : ℕ) :
    ∑ j ∈ Icc 1 M, 8 * ((N j : ℝ) ^ 2 * ε j / c j ^ 2) ≤ 1 / 100 := by
  have h : ∀ j ∈ Icc 1 M, 8 * ((N j : ℝ) ^ 2 * ε j / c j ^ 2) ≤ 1 / 200 * (1 / 2) ^ j := by
    intro j hj
    have hj' : j ≠ 0 := by
      have := (mem_Icc.1 hj).1
      omega
    have h₁ : (1 : ℝ) ≤ N j := by exact_mod_cast N_pos j
    have h₂ : (N j : ℝ) ^ 2 ≤ (N j : ℝ) ^ 3 := pow_le_pow_right₀ h₁ (by norm_num)
    have h₃ : (0 : ℝ) < 4 ^ j := by positivity
    have h₄ : 2 ≤ c j * 4 ^ j := (div_le_iff₀ h₃).1 (le_c j)
    have h₅ : 4 ≤ c j ^ 2 * 32 ^ j := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (c j * 4 ^ j) ^ 2 := pow_le_pow_left₀ (by norm_num) h₄ 2
        _ = c j ^ 2 * 16 ^ j := by
          rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
          norm_num
        _ ≤ c j ^ 2 * 32 ^ j := by
          have : (16 : ℝ) ^ j ≤ 32 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          gcongr
    have h₆ : θ j * ((N j : ℝ) ^ 2 * 64 ^ j) ≤ θ j * ((N j : ℝ) ^ 3 * 64 ^ j) := by
      have := θ_pos j
      gcongr
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos (c_pos j) 2)]
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 64 ^ j by positivity)
    calc 8 * ((N j : ℝ) ^ 2 * ε j) * 64 ^ j ≤ 8 * ((N j : ℝ) ^ 2 * θ j) * 64 ^ j := by
          have := ε_le_θ j
          gcongr
      _ = 8 * (θ j * ((N j : ℝ) ^ 2 * 64 ^ j)) := by ring
      _ ≤ 1 / 200 * 4 := by nlinarith [θ_mul_le hj']
      _ ≤ 1 / 200 * (c j ^ 2 * 32 ^ j) := by linarith
      _ = 1 / 200 * (1 / 2) ^ j * c j ^ 2 * 64 ^ j := by
        rw [show (64 : ℝ) = 2 * 32 by norm_num, mul_pow, one_div_pow]
        field_simp
  calc ∑ j ∈ Icc 1 M, 8 * ((N j : ℝ) ^ 2 * ε j / c j ^ 2)
      ≤ ∑ j ∈ Icc 1 M, 1 / 200 * (1 / 2 : ℝ) ^ j := sum_le_sum h
    _ = 1 / 200 * ∑ j ∈ Icc 1 M, (1 / 2 : ℝ) ^ j := by rw [mul_sum]
    _ ≤ 1 / 100 := by linarith [sum_half_pow_le 1 M]

/-- The error in the comparison with a predimension whose values are multiples of `θ m / 2`. -/
theorem error_le {m t : ℕ} (ht : t < N (m + 1)) :
    θ (m + 1) * (2 * t + 4 * t ^ 3 / c m) ≤ θ m / 8 := by
  have h₁ : (1 : ℝ) ≤ N (m + 1) := by exact_mod_cast N_pos (m + 1)
  have h₂ : (t : ℝ) ≤ N (m + 1) := by exact_mod_cast ht.le
  have h₃ : (t : ℝ) ≤ (N (m + 1) : ℝ) ^ 3 :=
    h₂.trans (le_self_pow₀ h₁ (by norm_num))
  have h₄ : (t : ℝ) ^ 3 ≤ (N (m + 1) : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h₂ 3
  have h₅ : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
  have h₆ : 2 ≤ c m * 4 ^ m := (div_le_iff₀ (by positivity)).1 (le_c m)
  have h₇ : 4 * (t : ℝ) ^ 3 / c m ≤ 2 * 4 ^ m * (N (m + 1) : ℝ) ^ 3 := by
    rw [div_le_iff₀ (c_pos m)]
    calc 4 * (t : ℝ) ^ 3 ≤ 2 * 2 * (N (m + 1) : ℝ) ^ 3 := by linarith
      _ ≤ 2 * (c m * 4 ^ m) * (N (m + 1) : ℝ) ^ 3 := by gcongr
      _ = 2 * 4 ^ m * (N (m + 1) : ℝ) ^ 3 * c m := by ring
  have h₈ : (4 : ℝ) ^ m ≤ 64 ^ (m + 1) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) m).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
  rw [← θ_succ_mul m, mul_div_assoc (θ (m + 1))]
  refine mul_le_mul_of_nonneg_left ?_ (θ_pos _).le
  calc 2 * t + 4 * (t : ℝ) ^ 3 / c m
      ≤ 2 * 4 ^ m * (N (m + 1) : ℝ) ^ 3 + 2 * 4 ^ m * (N (m + 1) : ℝ) ^ 3 := by
        refine add_le_add ?_ h₇
        nlinarith
    _ = 4 * 4 ^ m * (N (m + 1) : ℝ) ^ 3 := by ring
    _ ≤ 4 * 64 ^ (m + 1) * (N (m + 1) : ℝ) ^ 3 := by gcongr
    _ ≤ 2 ^ 14 * 64 ^ (m + 1) * (N (m + 1) : ℝ) ^ 3 / 8 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [show (0 : ℝ) < 64 ^ (m + 1) * (N (m + 1) : ℝ) ^ 3 by positivity]

/-! ### Multiples of `θ m / 2` -/

/-- The multiples of `θ m / 2`. -/
noncomputable abbrev Mult (m : ℕ) : AddSubgroup ℝ := AddSubgroup.zmultiples (θ m / 2)

/-- All fractions with the denominator `2 ^ k` are multiples of `θ m / 2` if the denominator of
`θ m / 2` is at least `2 ^ k`. -/
theorem mul_half_pow_mem_mult {k m : ℕ} (h : k ≤ (expo m).2 + 1) (z : ℤ) :
    (z : ℝ) * (1 / 2) ^ k ∈ Mult m := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨z * 2 ^ d, ?_⟩
  have h₁ : θ m / 2 = (1 / 2) ^ k * (1 / 2) ^ d := by
    rw [← pow_add, ← hd, pow_succ, θ]
    ring
  have h₂ : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by
    rw [← mul_pow]
    norm_num
  rw [h₁, zsmul_eq_mul]
  push_cast
  calc (z : ℝ) * 2 ^ d * ((1 / 2) ^ k * (1 / 2) ^ d)
      = z * (1 / 2) ^ k * (2 ^ d * (1 / 2) ^ d) := by ring
    _ = z * (1 / 2) ^ k := by rw [h₂, mul_one]

theorem mult_mono {m m' : ℕ} (h : m ≤ m') : Mult m ≤ Mult m' := by
  refine AddSubgroup.zmultiples_le_of_mem ?_
  have h₁ : θ m / 2 = ((1 : ℤ) : ℝ) * (1 / 2) ^ ((expo m).2 + 1) := by
    rw [θ, pow_succ]
    push_cast
    ring
  rw [h₁]
  exact mul_half_pow_mem_mult (Nat.succ_le_succ (expo_snd_mono h)) 1

theorem θ_mem_mult {i m : ℕ} (h : i ≤ m) : θ i ∈ Mult m := by
  have := mul_half_pow_mem_mult ((expo_snd_mono h).trans (Nat.le_succ _)) 1
  rwa [Int.cast_one, one_mul] at this

theorem one_mem_mult (m : ℕ) : (1 : ℝ) ∈ Mult m := by
  have := mul_half_pow_mem_mult (Nat.zero_le ((expo m).2 + 1)) 1
  rwa [Int.cast_one, one_mul, pow_zero] at this

theorem half_c_mem_mult {i m : ℕ} (h : i ≤ m) : c i / 2 ∈ Mult m := by
  have h₁ := two_mul_le_expo_snd i
  have h₂ : (expo i).2 ≤ (expo m).2 := expo_snd_mono h
  have h₃ : c i / 2 = ((3 : ℤ) : ℝ) * (1 / 2) ^ (2 * i + 1) -
      ((1 : ℤ) : ℝ) * (1 / 2) ^ ((expo i).2 + 1) := by
    rw [c, θ, pow_succ, pow_succ, pow_mul, div_eq_mul_inv 3, ← inv_pow]
    norm_num
    ring
  rw [h₃]
  exact sub_mem (mul_half_pow_mem_mult (by omega) 3) (mul_half_pow_mem_mult (by omega) 1)

theorem c_mem_mult {i m : ℕ} (h : i ≤ m) : c i ∈ Mult m := by
  rw [← add_halves (c i)]
  exact add_mem (half_c_mem_mult h) (half_c_mem_mult h)

theorem b_mem_mult {i m : ℕ} (h : i ≤ m) : b i ∈ Mult m := by
  have h₁ : b i = N i • c i - c i / 2 := by
    rw [b, nsmul_eq_mul]
    ring
  rw [h₁]
  exact sub_mem (nsmul_mem (c_mem_mult h) _) (half_c_mem_mult h)

/-- The weight `a` of a point differs from a multiple of `θ m / 2` by at most `2 * θ (m + 1)`. -/
theorem exists_near_a (m : ℕ) : ∃ a' ∈ Mult m, a ≤ a' ∧ a' ≤ a + 2 * θ (m + 1) := by
  obtain ⟨τ, h₁, h₂, h₃⟩ := exists_tail m
  refine ⟨1 - ∑ i ∈ Icc 1 m, θ i, ?_, by linarith, by linarith⟩
  exact sub_mem (one_mem_mult m) (sum_mem fun i hi => θ_mem_mult (mem_Icc.1 hi).2)

/-- No positive multiple of `a` is a multiple of `θ m / 2`. In particular `a` is irrational. -/
theorem mul_a_notMem_mult {p : ℕ} (hp : p ≠ 0) (m : ℕ) : (p : ℝ) * a ∉ Mult m := by
  intro h
  obtain ⟨M, hm, hM⟩ : ∃ M, m ≤ M ∧ p ≤ M := ⟨max m p, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨τ, h₁, h₂, h₃⟩ := exists_tail M
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  -- The number `p * τ` is a multiple of `θ M / 2`, but it is positive and too small.
  have h₄ : (p : ℝ) * τ ∈ Mult M := by
    have h₅ : (1 - ∑ i ∈ Icc 1 M, θ i) ∈ Mult M :=
      sub_mem (one_mem_mult M) (sum_mem fun i hi => θ_mem_mult (mem_Icc.1 hi).2)
    have h₆ : (p : ℝ) * τ = p • (1 - ∑ i ∈ Icc 1 M, θ i) - p * a := by
      rw [h₃, nsmul_eq_mul]
      ring
    rw [h₆]
    exact sub_mem (nsmul_mem h₅ p) (mult_mono hm h)
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 h₄
  rw [zsmul_eq_mul] at hz
  have hθ := θ_pos M
  have h₅ : (0 : ℝ) < z := by
    by_contra h₅
    nlinarith [mul_pos hp' h₁]
  have h₆ : (1 : ℝ) ≤ z := by exact_mod_cast Int.cast_pos.1 h₅
  have h₇ : (p : ℝ) ≤ N (M + 1) := by exact_mod_cast hM.trans ((Nat.le_succ M).trans (lt_N _).le)
  have h₈ : (1 : ℝ) ≤ N (M + 1) := by exact_mod_cast N_pos (M + 1)
  have h₉ : 16 * (p * θ (M + 1)) ≤ θ M := by
    have h₁₀ : (N (M + 1) : ℝ) ≤ (N (M + 1) : ℝ) ^ 3 := le_self_pow₀ h₈ (by norm_num)
    have h₁₁ : (1 : ℝ) ≤ 64 ^ (M + 1) := one_le_pow₀ (by norm_num)
    have h₁₂ : 16 * (p : ℝ) ≤ 2 ^ 14 * 64 ^ (M + 1) * (N (M + 1) : ℝ) ^ 3 := by nlinarith
    calc 16 * (p * θ (M + 1)) = θ (M + 1) * (16 * p) := by ring
      _ ≤ θ (M + 1) * (2 ^ 14 * 64 ^ (M + 1) * (N (M + 1) : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left h₁₂ (θ_pos _).le
      _ = θ M := θ_succ_mul M
  nlinarith [mul_le_mul_of_nonneg_left h₂ hp'.le]

/-! ### The control function -/

/-- If `N m ≤ 2 ^ j < N (m + 1)`, then `lvl j = m`. -/
theorem lvl_eq {m j : ℕ} (h₁ : (expo m).1 ≤ j) (h₂ : j < (expo (m + 1)).1) : lvl j = m := by
  refine Nat.findGreatest_eq_iff.2 ⟨?_, fun _ => h₁, fun n hn _ h => ?_⟩
  · have := four_mul_le_expo_fst m
    omega
  · have : (expo (m + 1)).1 ≤ (expo n).1 := expo_fst_mono hn
    omega

/-- The summands in the definition of `f` are not negative. -/
theorem f_term_nonneg (j : ℕ) : 0 ≤ if lvl j = 0 then (0 : ℝ) else θ (lvl j) / 8 := by
  split_ifs
  · exact le_rfl
  · linarith [θ_pos (lvl j)]

theorem f_nonneg (t : ℕ) : 0 ≤ f t := sum_nonneg fun j _ => f_term_nonneg j

theorem f_mono : Monotone f := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.log_mono_right h)) fun j _ _ =>
    f_term_nonneg j

theorem f_eq_zero {t : ℕ} (ht : t < N 1) : f t = 0 := by
  rcases eq_or_ne t 0 with rfl | h₀
  · simp [f]
  · refine sum_eq_zero fun j hj => ite_eq_left_iff.2 fun h => absurd (lvl_eq (Nat.zero_le j) ?_) h
    exact (mem_Icc.1 hj).2.trans_lt (Nat.log_lt_of_lt_pow h₀ ht)

theorem f_le {m s t : ℕ} (hm : m ≠ 0) (h₁ : N m ≤ t) (h₂ : t < N (m + 1)) (h : t ≤ 2 * s) :
    f t ≤ f s + θ m / 8 := by
  have ht : t ≠ 0 := ((N_pos m).trans_le h₁).ne'
  have h₃ : Nat.log 2 t ≤ Nat.log 2 s + 1 := by
    rw [← Nat.log_mul_base (by norm_num) (by omega : s ≠ 0), mul_comm]
    exact Nat.log_mono_right h
  rcases h₃.lt_or_eq with h₃ | h₃
  · have : f t ≤ f s :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.lt_succ_iff.1 h₃)) fun j _ _ =>
        f_term_nonneg j
    linarith [θ_pos m]
  · have h₄ : lvl (Nat.log 2 s + 1) = m :=
      lvl_eq (h₃ ▸ Nat.le_log_of_pow_le (by norm_num) h₁) (h₃ ▸ Nat.log_lt_of_lt_pow ht h₂)
    rw [f, h₃, sum_Icc_succ_top (by omega), h₄, ite_eq_right hm, f]

theorem exists_lt_f (C : ℝ) : ∃ t, C < f t := by
  -- The summands for the numbers `j` of level `m` add up to `1 / 2`.
  have h (n : ℕ) : (n : ℝ) / 2 ≤
      ∑ j ∈ Ico 1 (expo (n + 1)).1, if lvl j = 0 then 0 else θ (lvl j) / 8 := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_div]
      exact sum_nonneg fun j _ => f_term_nonneg j
    | succ n ih =>
      have h₁ : ∑ j ∈ Ico (expo (n + 1)).1 (expo (n + 2)).1,
          (if lvl j = 0 then 0 else θ (lvl j) / 8) = 1 / 2 := by
        rw [sum_congr rfl (g := fun _ => θ (n + 1) / 8) fun j hj => ?_, sum_const, Nat.card_Ico,
          expo_succ_fst (n + 1), Nat.add_sub_cancel_left, nsmul_eq_mul, θ, pow_add]
        · have h₂ : (2 : ℝ) ^ (expo (n + 1)).2 * (1 / 2) ^ (expo (n + 1)).2 = 1 := by
            rw [← mul_pow]
            norm_num
          push_cast
          linarith
        · rw [lvl_eq (mem_Ico.1 hj).1 (mem_Ico.1 hj).2, ite_eq_right (Nat.succ_ne_zero n)]
      have h₂ : 1 ≤ (expo (n + 1)).1 := by
        have := four_mul_le_expo_fst (n + 1)
        omega
      have h₃ : (expo (n + 1)).1 ≤ (expo (n + 2)).1 := expo_fst_mono (Nat.le_succ (n + 1))
      rw [← sum_Ico_consecutive _ h₂ h₃, h₁]
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C)
  refine ⟨N (n + 1), (by linarith : C < n / 2).trans_le ((h n).trans ?_)⟩
  rw [f, N, Nat.log_pow (by norm_num)]
  exact sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self fun j _ _ => f_term_nonneg j

end P0111
