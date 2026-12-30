module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting in the tree of the cuts

This file contains the bookkeeping for `d` successive cuts, as a statement on real numbers. Let
`h i n`, `ρ i n` and `r i n` be nonnegative numbers for `i ≤ d` and `n ≥ 0`: in the application
`h i n` and `ρ i n` are the arithmetic and the usual Hilbert function of the ideal
`J_i = I + (s_1, …, s_i)` in the bidegree `(n, k)` for a fixed `k`, and `r i n` is the Hilbert
function of `J_i` in the bidegree `(n, 0)`. Suppose that for `i < d` and `m₀ + j₁ l ≤ n`

* `∑ j ≤ j₁, h (i + 1) (n - j l) ≤ h i n + c (j₁ + 1) ρ i n`,
* `∑ j ≤ j₁, ρ (i + 1) (n - j l) ≤ ρ i n`,
* `r i n ≤ ∑ j ≤ j₁, r (i + 1) (n - j l) + r i (n - (j₁ + 1) l)`,

and that `r d m ≤ r∞` for `m ≥ m₁` and `v r∞ - C ≤ h d m` for `m₁ ≤ m ≤ n`. Then for `n ≥ m₁`

`h 0 n ≥ v (r 0 n - C' (n + 1) ^ (d - 1)) - C (n + 1) ^ d - c d (n / l + 1) ρ 0 n`,

where `C'` depends only on `r`, `d`, `l`, `m₀`, `m₁`, and not on `h`, `ρ`, `c`, `v`, `C`.

Proof. By induction on `d` one finds a function `E`, which depends only on `r`, `d`, `l`, `m₀`,
`m₁`, with `h 0 n ≥ v (r 0 n - E n) - C (n + 1) ^ d - c d (n / l + 1) ρ 0 n` for all `n ≥ m₀`. It
satisfies two bounds with one constant `C'`: `E n ≤ C' (n + 1) ^ (d - 1)`, and
`∑ j ≤ j₁, E (n - j l) ≤ C' (n + 1) ^ d` for `m₀ + j₁ l ≤ n`.

For `d = 0` let `E n` be a constant for `n < m₁`, and `0` for `n ≥ m₁`. At most `m₁` of the numbers
`n - j l` are smaller than `m₁`. This gives the second bound.

In the step from `d` to `d + 1` take the largest `j₁` with `m₀ + j₁ l ≤ n`, and apply the bound for
`d` to the levels `1, …, d + 1` and to the numbers `n - j l ≥ m₀` for `j ≤ j₁`. The remainder
`r 0 (n - (j₁ + 1) l)` is one of the finitely many numbers `r 0 m` with `m ≤ m₀`, the numbers
`E (n - j l)` have a sum of at most `C' (n + 1) ^ d`, and `j₁ + 1` is at most `n + 1` and at most
`n / l + 1`.

* `P0102.count_step`: the step for the inequality, at one `n`.
* `P0102.exists_count_bound_aux`: the induction.
* `P0102.exists_count_bound`: the statement.
-/

@[expose] public section

namespace P0102

/-- The step from the level `1` (the functions `r'`, `h'`, `ρ'`) to the level `0` (the functions
`r`, `h`, `ρ`) for a fixed number `n ≥ m₀`. The number `M` bounds the remainder, and `D` bounds the
sum of the errors `E` of the level `1`. -/
theorem count_step {d l m₀ n : ℕ} (hl : 0 < l) (hn : m₀ ≤ n) {r r' h h' ρ ρ' E : ℕ → ℝ}
    {c v C M D : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) (hC : 0 ≤ C) (hρ' : ∀ m, 0 ≤ ρ' m)
    (hr : ∀ j₁, m₀ + j₁ * l ≤ n →
      r n ≤ ∑ j ∈ Finset.range (j₁ + 1), r' (n - j * l) + r (n - (j₁ + 1) * l))
    (hh : ∀ j₁ : ℕ, m₀ + j₁ * l ≤ n →
      ∑ j ∈ Finset.range (j₁ + 1), h' (n - j * l) ≤ h n + c * (j₁ + 1) * ρ n)
    (hρ : ∀ j₁, m₀ + j₁ * l ≤ n → ∑ j ∈ Finset.range (j₁ + 1), ρ' (n - j * l) ≤ ρ n)
    (hM : ∀ m, m ≤ m₀ → r m ≤ M)
    (hE : ∀ j₁, m₀ + j₁ * l ≤ n → ∑ j ∈ Finset.range (j₁ + 1), E (n - j * l) ≤ D)
    (ih : ∀ m, m₀ ≤ m → m ≤ n →
      v * (r' m - E m) - C * ((m : ℝ) + 1) ^ d - c * d * ((m : ℝ) / l + 1) * ρ' m ≤ h' m) :
    v * (r n - (M + D)) - C * ((n : ℝ) + 1) ^ (d + 1) -
      c * (d + 1) * ((n : ℝ) / l + 1) * ρ n ≤ h n := by
  -- the largest `j₁`
  obtain ⟨j₁, h1, h2⟩ : ∃ j₁, m₀ + j₁ * l ≤ n ∧ n - (j₁ + 1) * l ≤ m₀ := by
    refine ⟨(n - m₀) / l, ?_, ?_⟩
    · have := Nat.div_mul_le_self (n - m₀) l
      omega
    · have := Nat.lt_mul_div_succ (n - m₀) hl
      rw [mul_comm] at this
      omega
  have h3 : (j₁ : ℝ) ≤ n / l := by
    rw [le_div_iff₀ (Nat.cast_pos.2 hl)]
    exact_mod_cast (Nat.le_add_left _ _).trans h1
  have h4 : (j₁ : ℝ) ≤ n := by
    exact_mod_cast (Nat.le_mul_of_pos_right j₁ hl).trans ((Nat.le_add_left _ _).trans h1)
  have hρn : 0 ≤ ρ n := (Finset.sum_nonneg fun j _ => hρ' _).trans (hρ j₁ h1)
  -- the bound at `n - j * l`, with the errors at `n`
  have key : ∀ j ∈ Finset.range (j₁ + 1),
      v * r' (n - j * l) - v * E (n - j * l) - C * ((n : ℝ) + 1) ^ d -
        c * d * ((n : ℝ) / l + 1) * ρ' (n - j * l) ≤ h' (n - j * l) := by
    intro j hj
    have h5 : j * l ≤ j₁ * l := Nat.mul_le_mul_right l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    have h6 : ((n - j * l : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (Nat.sub_le _ _)
    refine le_trans ?_ (ih (n - j * l) (by omega) (Nat.sub_le _ _))
    rw [mul_sub]
    gcongr
    exact hρ' _
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  -- the five terms
  have a1 : v * (r n - M) ≤ v * ∑ j ∈ Finset.range (j₁ + 1), r' (n - j * l) :=
    mul_le_mul_of_nonneg_left (by linarith [hr j₁ h1, hM _ h2]) hv
  have a2 := mul_le_mul_of_nonneg_left (hE j₁ h1) hv
  have a3 : ((j₁ : ℝ) + 1) * (C * ((n : ℝ) + 1) ^ d) ≤ (n + 1) * (C * ((n : ℝ) + 1) ^ d) := by
    gcongr
  have a4 : c * d * ((n : ℝ) / l + 1) * ∑ j ∈ Finset.range (j₁ + 1), ρ' (n - j * l) ≤
      c * d * ((n : ℝ) / l + 1) * ρ n := by
    gcongr
    exact hρ j₁ h1
  have a5 : c * (j₁ + 1) * ρ n ≤ c * ((n : ℝ) / l + 1) * ρ n := by gcongr
  rw [pow_succ]
  linarith [hh j₁ h1]

/-- At most `m₁` of the numbers `n - j * l` for `j ≤ j₁`, where `j₁ * l ≤ n`, are smaller than
`m₁`, because they are different. -/
theorem card_filter_sub_mul_lt_le {l n j₁ : ℕ} (hl : 0 < l) (hj : j₁ * l ≤ n) (m₁ : ℕ) :
    ((Finset.range (j₁ + 1)).filter fun j => n - j * l < m₁).card ≤ m₁ := by
  have hle : ∀ j ∈ (Finset.range (j₁ + 1)).filter fun j => n - j * l < m₁, j * l ≤ n :=
    fun j h => (Nat.mul_le_mul_right l (Nat.lt_succ_iff.1
      (Finset.mem_range.1 (Finset.mem_filter.1 h).1))).trans hj
  refine (Finset.card_le_card_of_injOn (t := Finset.range m₁) (fun j => n - j * l)
    (fun j h => Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 h).2))
    fun i hi j hj h => ?_).trans_eq (Finset.card_range m₁)
  have h1 := hle i hi
  have h2 := hle j hj
  have h3 : n - i * l = n - j * l := h
  exact Nat.eq_of_mul_eq_mul_right hl (by omega)

/-- The bound for `h 0 n` with an error function `E`, for all `n ≥ m₀`. The two bounds for `E` are
the ones that the induction needs. -/
theorem exists_count_bound_aux {l : ℕ} (hl : 0 < l) (m₀ m₁ : ℕ) {rInf : ℝ} (d : ℕ) :
    ∀ r : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ r i n) →
      (∀ i, i < d → ∀ n j₁, m₀ + j₁ * l ≤ n →
        r i n ≤ ∑ j ∈ Finset.range (j₁ + 1), r (i + 1) (n - j * l) + r i (n - (j₁ + 1) * l)) →
      (∀ m, m₁ ≤ m → r d m ≤ rInf) →
      ∃ (E : ℕ → ℝ) (C' : ℝ), 0 ≤ C' ∧ (∀ n : ℕ, E n ≤ C' * ((n : ℝ) + 1) ^ (d - 1)) ∧
        (∀ n j₁, m₀ + j₁ * l ≤ n →
          ∑ j ∈ Finset.range (j₁ + 1), E (n - j * l) ≤ C' * ((n : ℝ) + 1) ^ d) ∧
        ∀ (h ρ : ℕ → ℕ → ℝ) (c v C : ℝ), 0 ≤ c → 0 ≤ v → 0 ≤ C →
          (∀ i n, 0 ≤ h i n) → (∀ i n, 0 ≤ ρ i n) →
          (∀ i, i < d → ∀ n j₁, m₀ + j₁ * l ≤ n →
            ∑ j ∈ Finset.range (j₁ + 1), h (i + 1) (n - j * l) ≤
              h i n + c * (j₁ + 1) * ρ i n) →
          (∀ i, i < d → ∀ n j₁, m₀ + j₁ * l ≤ n →
            ∑ j ∈ Finset.range (j₁ + 1), ρ (i + 1) (n - j * l) ≤ ρ i n) →
          ∀ n, m₀ ≤ n → (∀ m, m₁ ≤ m → m ≤ n → v * rInf - C ≤ h d m) →
            v * (r 0 n - E n) - C * ((n : ℝ) + 1) ^ d -
              c * d * ((n : ℝ) / l + 1) * ρ 0 n ≤ h 0 n := by
  induction d with
  | zero =>
    intro r r0 _ hInf
    let D := ∑ m ∈ Finset.range m₁, r 0 m
    have hD : 0 ≤ D := Finset.sum_nonneg fun m _ => r0 0 m
    refine ⟨fun n => if n < m₁ then D else 0, (m₁ + 1) * D, by positivity, fun n => ?_,
      fun n j₁ hn => ?_, fun h ρ c v C _ hv hC h0 _ _ _ n _ hleaf => ?_⟩
    · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m₁) hD
      rw [pow_zero, mul_one, add_mul, one_mul]
      dsimp only
      split_ifs <;> linarith
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        pow_zero, mul_one]
      gcongr
      exact (Nat.cast_le.2 (card_filter_sub_mul_lt_le hl ((Nat.le_add_left _ _).trans hn)
        m₁)).trans (le_add_of_nonneg_right zero_le_one)
    · simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, pow_zero, mul_one]
      split_ifs with hn
      · have h1 : r 0 n ≤ D :=
          Finset.single_le_sum (fun m _ => r0 0 m) (Finset.mem_range.2 hn)
        have h2 := mul_le_mul_of_nonneg_left h1 hv
        linarith [h0 0 n]
      · have h2 := mul_le_mul_of_nonneg_left (hInf n (not_lt.1 hn)) hv
        linarith [hleaf n (not_lt.1 hn) le_rfl]
  | succ d ih =>
    intro r r0 hr hInf
    -- the bound for the levels `1, …, d + 1`
    obtain ⟨E, D, hD, -, hE, hbound⟩ := ih (fun i => r (i + 1)) (fun i => r0 (i + 1))
      (fun i hi => hr (i + 1) (Nat.succ_lt_succ hi)) hInf
    let M := ∑ m ∈ Finset.range (m₀ + 1), r 0 m
    have hM : 0 ≤ M := Finset.sum_nonneg fun m _ => r0 0 m
    have hE' : ∀ n : ℕ, M + D * ((n : ℝ) + 1) ^ d ≤ (M + D) * ((n : ℝ) + 1) ^ d := fun n => by
      have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ d := one_le_pow₀ (le_add_of_nonneg_left n.cast_nonneg)
      nlinarith
    refine ⟨fun n => M + D * ((n : ℝ) + 1) ^ d, M + D, by positivity, hE', fun n j₁ hn => ?_,
      fun h ρ c v C hc hv hC h0 hρ0 hh hρ n hn hleaf => ?_⟩
    · have hj₁ : ((j₁ + 1 : ℕ) : ℝ) ≤ n + 1 := by
        exact_mod_cast Nat.succ_le_succ
          ((Nat.le_mul_of_pos_right j₁ hl).trans ((Nat.le_add_left _ _).trans hn))
      refine (Finset.sum_le_card_nsmul _ _ ((M + D) * ((n : ℝ) + 1) ^ d) fun j _ =>
        (hE' (n - j * l)).trans ?_).trans ?_
      · gcongr
        exact Nat.sub_le _ _
      · rw [Finset.card_range, nsmul_eq_mul, pow_succ', mul_left_comm]
        gcongr
    · rw [Nat.cast_succ]
      refine count_step hl hn hc hv hC (hρ0 1) (hr 0 d.succ_pos n) (hh 0 d.succ_pos n)
        (hρ 0 d.succ_pos n) (fun m hm => ?_) (hE n) fun m hm hmn => ?_
      · exact Finset.single_le_sum (f := r 0) (fun m _ => r0 0 m)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
      · exact hbound (fun i => h (i + 1)) (fun i => ρ (i + 1)) c v C hc hv hC
          (fun i => h0 (i + 1)) (fun i => hρ0 (i + 1))
          (fun i hi => hh (i + 1) (Nat.succ_lt_succ hi))
          (fun i hi => hρ (i + 1) (Nat.succ_lt_succ hi)) m hm
          fun k hk hkm => hleaf k hk (hkm.trans hmn)

/-- The bookkeeping for `d` successive cuts: a lower bound for `h 0 n` by `v * r 0 n`, if the
last level satisfies `r d m ≤ r∞` and `v * r∞ - C ≤ h d m`. -/
theorem exists_count_bound {d l m₀ m₁ : ℕ} (hl : 0 < l) (hm : m₀ ≤ m₁) (r : ℕ → ℕ → ℝ)
    (r0 : ∀ i n, 0 ≤ r i n)
    (hr : ∀ i, i < d → ∀ n j₁, m₀ + j₁ * l ≤ n →
      r i n ≤ ∑ j ∈ Finset.range (j₁ + 1), r (i + 1) (n - j * l) + r i (n - (j₁ + 1) * l))
    {rInf : ℝ} (hInf : ∀ m, m₁ ≤ m → r d m ≤ rInf) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (h ρ : ℕ → ℕ → ℝ) (c v C : ℝ), 0 ≤ c → 0 ≤ v → 0 ≤ C →
      (∀ i n, 0 ≤ h i n) → (∀ i n, 0 ≤ ρ i n) →
      (∀ i, i < d → ∀ n j₁, m₀ + j₁ * l ≤ n →
        ∑ j ∈ Finset.range (j₁ + 1), h (i + 1) (n - j * l) ≤ h i n + c * (j₁ + 1) * ρ i n) →
      (∀ i, i < d → ∀ n j₁, m₀ + j₁ * l ≤ n →
        ∑ j ∈ Finset.range (j₁ + 1), ρ (i + 1) (n - j * l) ≤ ρ i n) →
      ∀ n, m₁ ≤ n → (∀ m, m₁ ≤ m → m ≤ n → v * rInf - C ≤ h d m) →
        v * (r 0 n - C' * ((n : ℝ) + 1) ^ (d - 1)) - C * ((n : ℝ) + 1) ^ d -
          c * d * ((n : ℝ) / l + 1) * ρ 0 n ≤ h 0 n := by
  obtain ⟨E, C', hC', hE, -, hbound⟩ := exists_count_bound_aux hl m₀ m₁ d r r0 hr hInf
  refine ⟨C', hC', fun h ρ c v C hc hv hC h0 hρ0 hh hρ n hn hleaf => ?_⟩
  refine le_trans ?_ (hbound h ρ c v C hc hv hC h0 hρ0 hh hρ n (hm.trans hn) hleaf)
  gcongr
  exact hE n

end P0102
