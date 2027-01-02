module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# P0025: the values of a polynomial in a box as the digits of a number

Let `Q (k, y₁, …, y_r)` be a polynomial with integer coefficients. We express the statement that
`Q (k, y) ≠ 0` holds for all `y` in the box `[0, m] ^ r` by a single number, in the following way
(`P0025.forall_evalAt_ne_zero_iff`).

* The values `Q (k, y) ^ 2 - 1` are the coefficients of a number
  `Y = ∑ y, (Q (k, y) ^ 2 - 1) b ^ ⟨y⟩`, where `⟨y⟩` is the number with the digits `y` in base
  `m + 1`, and `b` is a power of `2` that is large in comparison with the values. All coefficients
  are nonnegative if and only if `Q (k, y) ≠ 0` for all `y`.
* If all coefficients are nonnegative, then they are the digits of `Y` in base `b = 2 ^ (e + 1)`,
  and they are less than `2 ^ e`, so that the leading one of the `e + 1` binary digits of each of
  them is `0`. This property of the binary digits of `Y` means that a certain binomial coefficient
  is odd (Lucas' theorem). Conversely, if `Y ≥ 0` and `Y` has this property, then the digits of `Y`
  are the coefficients, and so they are nonnegative (`P0025.digits_nonneg_iff`).
* The number `Y` is a polynomial in `k` and in the sums `geom M β i = ∑ τ < M, τ ^ i β ^ τ`, for
  `M = m + 1`, `β = b ^ (M ^ j)`, `j < r` (`P0025.sum_evalAt_mul_prod`).
* The sums `geom M β i` for `i ≤ d` are the only solution of a system of linear equations with the
  coefficients `β`, `M` and `β ^ M` (`P0025.geom_eq`, `P0025.eq_geom`).

So the statement about the box is reduced to a few equations and to exponentiation.
-/

@[expose] public section

open Finset

namespace P0025

/-! ### Odd binomial coefficients and digits -/

/-- Lucas' theorem modulo `2`: the binomial coefficient of `n` and `k` is odd if and only if this is
true for the last binary digits, and for the numbers without their last digits. -/
theorem odd_choose_iff (n k : ℕ) :
    Odd (n.choose k) ↔ Odd ((n % 2).choose (k % 2)) ∧ Odd ((n / 2).choose (k / 2)) := by
  rw [← Nat.odd_mul, Nat.odd_iff, Nat.odd_iff]
  have h : n.choose k ≡ (n % 2).choose (k % 2) * (n / 2).choose (k / 2) [MOD 2] :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  rw [h]

/-- Lucas' theorem for the last digits in base `2 ^ s`. -/
theorem odd_choose_mul_add_iff {s c a : ℕ} (hc : c < 2 ^ s) (ha : a < 2 ^ s) (R Y : ℕ) :
    Odd ((2 ^ s * R + c).choose (2 ^ s * Y + a)) ↔ Odd (c.choose a) ∧ Odd (R.choose Y) := by
  induction s generalizing c a with
  | zero =>
    rw [pow_zero, Nat.lt_one_iff] at hc ha
    subst hc ha
    simp
  | succ s ih =>
    have h₁ : ∀ X d, (2 ^ (s + 1) * X + d) % 2 = d % 2 := fun X d => by
      rw [pow_succ', mul_assoc]
      omega
    have h₂ : ∀ X d, (2 ^ (s + 1) * X + d) / 2 = 2 ^ s * X + d / 2 := fun X d => by
      rw [pow_succ', mul_assoc]
      omega
    rw [odd_choose_iff, odd_choose_iff c a, and_assoc, h₁, h₁, h₂, h₂, ih (by omega) (by omega)]

/-- All binary digits of `2 ^ e - 1` are `1`, so its binomial coefficients are odd. -/
theorem odd_choose_two_pow_sub_one_iff (e a : ℕ) : Odd ((2 ^ e - 1).choose a) ↔ a < 2 ^ e := by
  induction e generalizing a with
  | zero => cases a <;> simp
  | succ e ih =>
    have h := Nat.two_pow_pos e
    rw [odd_choose_iff, show (2 ^ (e + 1) - 1) / 2 = 2 ^ e - 1 by omega,
      show (2 ^ (e + 1) - 1) % 2 = 1 by omega, ih]
    have h₁ : Odd (Nat.choose 1 (a % 2)) := by
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
    simp only [h₁, true_and]
    omega

/-- Let `b = 2 ^ (e + 1)`, and let `δ u` be integers with `|δ u| < 2 ^ e`. All the numbers `δ u` are
nonnegative if and only if the sum `Y = ∑ u, δ u * b ^ u` is a natural number and the binomial
coefficient of `(2 ^ e - 1) * ∑ u, b ^ u` and `Y` is odd. -/
theorem digits_nonneg_iff (e N : ℕ) (δ : Fin N → ℤ) (hδ : ∀ u, -2 ^ e < δ u ∧ δ u < 2 ^ e) :
    (∃ Y : ℕ, (Y : ℤ) = ∑ u, δ u * (2 ^ (e + 1)) ^ (u : ℕ) ∧
      Odd (((2 ^ e - 1) * ∑ u : Fin N, (2 ^ (e + 1)) ^ (u : ℕ)).choose Y)) ↔ ∀ u, 0 ≤ δ u := by
  induction N with
  | zero => simp
  | succ N ih =>
    specialize ih (fun u => δ u.succ) fun u => hδ u.succ
    have hb : 0 < 2 ^ e := Nat.two_pow_pos e
    have hb' : 2 ^ (e + 1) = 2 * 2 ^ e := pow_succ' _ _
    have hbz : (2 ^ (e + 1) : ℤ) = 2 * 2 ^ e := pow_succ' _ _
    -- split off the last digit
    have h₁ : ∑ u : Fin (N + 1), δ u * (2 ^ (e + 1)) ^ (u : ℕ) =
        2 ^ (e + 1) * ∑ u : Fin N, δ u.succ * (2 ^ (e + 1)) ^ (u : ℕ) + δ 0 := by
      rw [Fin.sum_univ_succ, mul_sum, add_comm]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      congr 1
      refine sum_congr rfl fun u _ => ?_
      ring
    have h₂ : (2 ^ e - 1) * ∑ u : Fin (N + 1), (2 ^ (e + 1)) ^ (u : ℕ) =
        2 ^ (e + 1) * ((2 ^ e - 1) * ∑ u : Fin N, (2 ^ (e + 1)) ^ (u : ℕ)) + (2 ^ e - 1) := by
      rw [Fin.sum_univ_succ, mul_left_comm, mul_sum (a := 2 ^ (e + 1)), mul_add, add_comm]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ' (2 ^ (e + 1))]
    rw [h₁, h₂, Fin.forall_fin_succ, ← ih]
    constructor
    · rintro ⟨Y, hY, hodd⟩
      obtain ⟨Y', a, ha, rfl⟩ : ∃ Y' a, a < 2 ^ (e + 1) ∧ Y = 2 ^ (e + 1) * Y' + a :=
        ⟨_, _, Nat.mod_lt _ (Nat.two_pow_pos _), (Nat.div_add_mod Y _).symm⟩
      rw [odd_choose_mul_add_iff (by omega) ha, odd_choose_two_pow_sub_one_iff] at hodd
      generalize ∑ u : Fin N, δ u.succ * (2 ^ (e + 1)) ^ (u : ℕ) = T at hY ⊢
      push_cast at hY
      have h₃ : (2 ^ (e + 1) : ℤ) ∣ a - δ 0 := ⟨T - Y', by linear_combination hY⟩
      have h₄ : (a : ℤ) < 2 ^ e := by exact_mod_cast hodd.1
      have h₅ : (a : ℤ) = δ 0 := by
        have h₆ := hδ 0
        refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h₃ ?_)
        rw [abs_lt]
        constructor <;> linarith
      refine ⟨h₅ ▸ Int.natCast_nonneg a, Y', ?_, hodd.2⟩
      refine mul_left_cancel₀ (pow_ne_zero (e + 1) (two_ne_zero (α := ℤ))) ?_
      linear_combination hY - h₅
    · rintro ⟨h₀, Y, hY, hodd⟩
      refine ⟨2 ^ (e + 1) * Y + (δ 0).toNat, ?_, ?_⟩
      · push_cast
        rw [hY, Int.toNat_of_nonneg h₀]
      · have h₃ : (δ 0).toNat < 2 ^ e := by
          have := (hδ 0).2
          zify
          rwa [Int.toNat_of_nonneg h₀]
        rw [odd_choose_mul_add_iff (by omega) (by omega), odd_choose_two_pow_sub_one_iff]
        exact ⟨h₃, hodd⟩

/-! ### The sums `∑ τ < M, τ ^ i * β ^ τ` -/

/-- The sum of the numbers `τ ^ i * β ^ τ` for `τ < M`. -/
def geom (M β i : ℕ) : ℕ := ∑ τ ∈ range M, τ ^ i * β ^ τ

/-- The numbers `geom M β i`, for `i ≤ d`, satisfy a system of linear equations. -/
theorem geom_eq {d : ℕ} (M β : ℕ) (i : Fin (d + 1)) :
    β * ∑ l : Fin (d + 1), (i : ℕ).choose l * geom M β l + 0 ^ (i : ℕ) =
      geom M β i + M ^ (i : ℕ) * β ^ M := by
  have h₁ : ∀ τ : ℕ, ∑ l : Fin (d + 1), (i : ℕ).choose l * (τ ^ (l : ℕ) * β ^ τ) =
      (τ + 1) ^ (i : ℕ) * β ^ τ := fun τ => by
    rw [Fin.sum_univ_eq_sum_range (fun l => (i : ℕ).choose l * (τ ^ l * β ^ τ)) (d + 1),
      add_pow, sum_mul]
    symm
    refine (sum_congr rfl fun l _ => ?_).trans
      (sum_subset (range_subset_range.2 (by omega)) fun l _ hl => ?_)
    · rw [one_pow, Nat.cast_id]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by simpa using hl), zero_mul]
  have h₂ : ∑ l : Fin (d + 1), (i : ℕ).choose l * geom M β l =
      ∑ τ ∈ range M, (τ + 1) ^ (i : ℕ) * β ^ τ := by
    simp only [geom, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun τ _ => h₁ τ
  have h₃ := (sum_range_succ (fun τ => τ ^ (i : ℕ) * β ^ τ) M).symm.trans
    (sum_range_succ' (fun τ => τ ^ (i : ℕ) * β ^ τ) M)
  rw [h₂, geom, h₃, mul_sum, pow_zero, mul_one]
  congr 1
  exact sum_congr rfl fun τ _ => by ring

/-- For `β ≥ 2` the system of linear equations in `P0025.geom_eq` has only one solution. -/
theorem eq_geom {d M β : ℕ} (hβ : 2 ≤ β) {S : Fin (d + 1) → ℕ}
    (hS : ∀ i : Fin (d + 1), β * ∑ l : Fin (d + 1), (i : ℕ).choose l * S l + 0 ^ (i : ℕ) =
      S i + M ^ (i : ℕ) * β ^ M) (i : Fin (d + 1)) : S i = geom M β i := by
  obtain ⟨n, hn⟩ := i
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h₁ := hS ⟨n, hn⟩
    have h₂ := geom_eq M β ⟨n, hn⟩
    zify at h₁ h₂
    have h₃ : (∑ l : Fin (d + 1), (n.choose l : ℤ) * S l) -
        ∑ l : Fin (d + 1), (n.choose l : ℤ) * geom M β l = S ⟨n, hn⟩ - geom M β n := by
      rw [← sum_sub_distrib, sum_eq_single ⟨n, hn⟩]
      · simp
      · intro l _ hl
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hl) with h | h
        · rw [ih l h l.2, sub_self]
        · simp only at h
          rw [Nat.choose_eq_zero_of_lt h]
          simp
      · simp
    have h₄ : ((β : ℤ) - 1) * (S ⟨n, hn⟩ - geom M β n) = 0 := by
      linear_combination h₁ - h₂ - β * h₃
    have h₅ : (β : ℤ) - 1 ≠ 0 := by omega
    exact Int.natCast_inj.1 (sub_eq_zero.1 ((mul_eq_zero.1 h₄).resolve_left h₅))

/-- A bound for `geom M β i` if `i ≤ d` and `β ^ M ≤ B`: the sum has `M` terms, and each of them is
at most `M ^ d * B`. -/
theorem geom_le {M β i d B : ℕ} (hi : i ≤ d) (hβ : 1 ≤ β) (hB : β ^ M ≤ B) :
    geom M β i ≤ M * (M ^ d * B) := by
  refine (sum_le_card_nsmul _ _ (M ^ d * B) fun τ hτ => ?_).trans_eq (by simp)
  have hτ' : τ < M := mem_range.1 hτ
  refine Nat.mul_le_mul ?_ ((Nat.pow_le_pow_right hβ hτ'.le).trans hB)
  exact (Nat.pow_le_pow_left hτ'.le i).trans (Nat.pow_le_pow_right (by omega) hi)

/-! ### Sums over a box -/

/-- The value of the polynomial `Q (k, y₁, …, y_r)`. The variable `none` is the parameter `k`. -/
def evalAt {r : ℕ} (Q : MvPolynomial (Option (Fin r)) ℤ) (k : ℕ) (y : Fin r → ℕ) : ℤ :=
  MvPolynomial.eval (fun o => ((o.elim k y : ℕ) : ℤ)) Q

/-- The numbers below `M ^ r` correspond to the sequences of their `r` digits in base `M`. -/
theorem sum_finFunctionFinEquiv {M r : ℕ} (F : (Fin r → ℕ) → ℤ) (b : ℤ) :
    ∑ u : Fin (M ^ r), F (fun j => finFunctionFinEquiv.symm u j) * b ^ (u : ℕ) =
      ∑ y : Fin r → Fin M, F (fun j => y j) * ∏ j : Fin r, (b ^ M ^ (j : ℕ)) ^ (y j : ℕ) := by
  rw [← finFunctionFinEquiv.sum_comp]
  refine sum_congr rfl fun y _ => ?_
  rw [Equiv.symm_apply_apply, finFunctionFinEquiv_apply, ← prod_pow_eq_pow_sum]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm]

/-- The sum of the numbers `G (k, y) * ∏ j, β j ^ y j` over all `y` in the box `[0, M) ^ r` is a
polynomial in `k` and the sums `geom M (β j) i`. -/
theorem sum_evalAt_mul_prod {r : ℕ} (G : MvPolynomial (Option (Fin r)) ℤ) (M k : ℕ)
    (β : Fin r → ℕ) :
    ∑ y : Fin r → Fin M, evalAt G k (fun j => y j) * ∏ j, (β j : ℤ) ^ (y j : ℕ) =
      ∑ μ ∈ G.support, G.coeff μ * (k : ℤ) ^ μ none *
        ∏ j, (geom M (β j) (μ (some j)) : ℤ) := by
  have h : ∀ y : Fin r → Fin M, evalAt G k (fun j => y j) =
      ∑ μ ∈ G.support, G.coeff μ * (k : ℤ) ^ μ none * ∏ j, ((y j : ℕ) : ℤ) ^ μ (some j) := by
    intro y
    rw [evalAt, MvPolynomial.eval_eq']
    refine sum_congr rfl fun μ _ => ?_
    rw [Fintype.prod_option, mul_assoc]
    rfl
  simp_rw [h, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ => ?_
  simp_rw [mul_assoc, ← mul_sum, ← prod_mul_distrib]
  congr 2
  simp only [geom, sum_range]
  push_cast
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- The special case `G = 1` of `P0025.sum_evalAt_mul_prod`. -/
theorem sum_pow_eq_prod_geom (M r b : ℕ) :
    ∑ u : Fin (M ^ r), b ^ (u : ℕ) = ∏ j : Fin r, geom M (b ^ M ^ (j : ℕ)) 0 := by
  have h := sum_finFunctionFinEquiv (M := M) (r := r) (fun _ => 1) b
  simp only [one_mul] at h
  zify
  rw [h]
  simp only [geom, sum_range, pow_zero, one_mul]
  push_cast
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- Let `Q (k, y) ^ 2 ≤ 2 ^ e` for all `y` in the box `[0, m] ^ r`, and let `b = 2 ^ (e + 1)`. The
polynomial `Q (k, ·)` has no zero in this box if and only if the sum
`Y = ∑ y, (Q (k, y) ^ 2 - 1) * b ^ ⟨y⟩`, where `⟨y⟩` is the number with the digits `y` in base
`m + 1`, is a natural number and the binomial coefficient of `(2 ^ e - 1) * ∑ y, b ^ ⟨y⟩` and `Y` is
odd. Here both sums are expressed by the numbers `geom`. -/
theorem forall_evalAt_ne_zero_iff {r : ℕ} (Q : MvPolynomial (Option (Fin r)) ℤ) {k m e : ℕ}
    (he : 1 ≤ e) (hQ : ∀ y : Fin r → ℕ, (∀ j, y j ≤ m) → evalAt Q k y ^ 2 ≤ 2 ^ e) :
    (∃ Y : ℕ, ∑ μ ∈ (Q ^ 2).support, (Q ^ 2).coeff μ * (k : ℤ) ^ μ none *
        ∏ j : Fin r, (geom (m + 1) ((2 ^ (e + 1)) ^ (m + 1) ^ (j : ℕ)) (μ (some j)) : ℤ) =
          Y + ∏ j : Fin r, (geom (m + 1) ((2 ^ (e + 1)) ^ (m + 1) ^ (j : ℕ)) 0 : ℤ) ∧
      Odd (((2 ^ e - 1) *
        ∏ j : Fin r, geom (m + 1) ((2 ^ (e + 1)) ^ (m + 1) ^ (j : ℕ)) 0).choose Y)) ↔
    ∀ y : Fin r → ℕ, (∀ j, y j ≤ m) → evalAt Q k y ≠ 0 := by
  have hd : ∀ u : Fin ((m + 1) ^ r), ∀ j, (finFunctionFinEquiv.symm u j : ℕ) ≤ m := fun u j =>
    Nat.le_of_lt_succ (finFunctionFinEquiv.symm u j).2
  have h₁ : ∑ μ ∈ (Q ^ 2).support, (Q ^ 2).coeff μ * (k : ℤ) ^ μ none *
        ∏ j : Fin r, (geom (m + 1) ((2 ^ (e + 1)) ^ (m + 1) ^ (j : ℕ)) (μ (some j)) : ℤ) =
      ∑ u : Fin ((m + 1) ^ r), (evalAt Q k fun j => finFunctionFinEquiv.symm u j) ^ 2 *
        (2 ^ (e + 1)) ^ (u : ℕ) := by
    rw [sum_finFunctionFinEquiv (fun y => evalAt Q k y ^ 2), ← sum_evalAt_mul_prod]
    push_cast
    simp only [evalAt, map_pow]
  have h₂ := sum_pow_eq_prod_geom (m + 1) r (2 ^ (e + 1))
  rw [h₁, ← h₂, ← Nat.cast_prod, ← h₂]
  have h₃ := digits_nonneg_iff e _
    (fun u : Fin ((m + 1) ^ r) => (evalAt Q k fun j => finFunctionFinEquiv.symm u j) ^ 2 - 1)
    fun u => by
      have h₄ := hQ _ (hd u)
      have h₅ := sq_nonneg (evalAt Q k fun j => finFunctionFinEquiv.symm u j)
      have h₆ : (2 : ℤ) ^ 1 ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) he
      constructor <;> linarith
  refine Iff.trans (exists_congr fun Y => and_congr_left' ?_) (h₃.trans ?_)
  · simp only [sub_mul, one_mul, sum_sub_distrib]
    push_cast
    constructor <;> intro h <;> linarith
  · constructor
    · intro h y hy h₀
      have h₄ := h (finFunctionFinEquiv fun j => ⟨y j, Nat.lt_succ_of_le (hy j)⟩)
      simp only [Equiv.symm_apply_apply, h₀] at h₄
      norm_num at h₄
    · intro h u
      have h₄ := h _ (hd u)
      have h₅ : 0 < (evalAt Q k fun j => finFunctionFinEquiv.symm u j) ^ 2 := by positivity
      omega

end P0025
