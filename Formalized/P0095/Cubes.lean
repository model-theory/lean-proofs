module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Complex.BigOperators

/-!
# P0095: averages over cubes

Let `A` be a complex function of `r` variables. Its cube is the product of the `2 ^ r` values of `A`
at the points whose coordinates are taken from two given points `h` and `h'`; the values are
conjugated according to the parity of the number of coordinates that are taken from `h'`. The main
result, `P0095.norm_expect_mul_pow_le`, is the inequality of Cauchy, Schwarz and Gowers: if `ψ` is
a product of bounded functions each of which does not depend on one of the variables, then the
average of `A * ψ` over a product of finite sets is bounded by the average of the cube of `A`.

The number `r` of variables is treated by recursion. The type of the points is `P0095.Tup K r`, the
products of `r` nonempty finite sets are described by the predicate `P0095.IsBox`, the cube of `A`
is `P0095.cube r A`, and `P0095.IsLow r ψ` says that `ψ` is a product as above.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate BigOperators

universe u

namespace P0095

/-! ### Powers of averages -/

theorem sq_expect_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (𝔼 i ∈ s, f i) ^ 2 ≤ 𝔼 i ∈ s, f i ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · simpa [expect_const hs] using expect_mul_sq_le_sq_mul_sq s f fun _ => 1

theorem pow_expect_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (m : ℕ) :
    (𝔼 i ∈ s, f i) ^ 2 ^ m ≤ 𝔼 i ∈ s, f i ^ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc (𝔼 i ∈ s, f i) ^ 2 ^ (m + 1) = ((𝔼 i ∈ s, f i) ^ 2 ^ m) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (𝔼 i ∈ s, f i ^ 2 ^ m) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (expect_nonneg hf) _) ih 2
      _ ≤ 𝔼 i ∈ s, (f i ^ 2 ^ m) ^ 2 := sq_expect_le s _
      _ = 𝔼 i ∈ s, f i ^ 2 ^ (m + 1) :=
        expect_congr rfl fun i _ => by rw [← pow_mul, ← pow_succ]

theorem norm_expect_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖𝔼 i ∈ s, a i‖ ≤ 𝔼 i ∈ s, ‖a i‖ :=
  RCLike.norm_expect_le (K := ℂ)

/-- The square of the absolute value of an average is an average over pairs. -/
theorem norm_expect_sq {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ((‖𝔼 i ∈ s, a i‖ ^ 2 : ℝ) : ℂ) = 𝔼 i ∈ s, 𝔼 j ∈ s, a i * conj (a j) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_expect, expect_mul_expect]

/-! ### Tuples and boxes -/

/-- The type of the tuples of length `r`, by recursion on `r`. -/
@[reducible] def Tup (K : Type u) : ℕ → Type u
  | 0 => PUnit
  | r + 1 => K × Tup K r

/-- The finite set `H` of tuples is a product of nonempty finite sets. -/
def IsBox {K : Type u} : (r : ℕ) → Finset (Tup K r) → Prop
  | 0, H => H = {PUnit.unit}
  | r + 1, H => ∃ Φ : Finset K, Φ.Nonempty ∧ ∃ H' : Finset (Tup K r), IsBox r H' ∧ H = Φ ×ˢ H'

theorem IsBox.nonempty {K : Type u} : ∀ {r : ℕ} {H : Finset (Tup K r)}, IsBox r H → H.Nonempty
  | 0, _, h => h ▸ singleton_nonempty _
  | _ + 1, _, ⟨_, hΦ, _, hH', h⟩ => h ▸ hΦ.product hH'.nonempty

/-! ### Cubes -/

section Cube

variable {K : Type u}

/-- The cube of the function `A` at the points `h` and `h'`. -/
noncomputable def cube : (r : ℕ) → (Tup K r → ℂ) → Tup K r → Tup K r → ℂ
  | 0, A, _, _ => A PUnit.unit
  | r + 1, A, h, h' =>
    cube r (fun y => A (h.1, y)) h.2 h'.2 * conj (cube r (fun y => A (h'.1, y)) h.2 h'.2)

/-- The product of the factors of the cube of `A` at `h` and `h'` different from `A h`. -/
noncomputable def rest : (r : ℕ) → (Tup K r → ℂ) → Tup K r → Tup K r → ℂ
  | 0, _, _, _ => 1
  | r + 1, A, h, h' =>
    rest r (fun y => A (h.1, y)) h.2 h'.2 * conj (cube r (fun y => A (h'.1, y)) h.2 h'.2)

theorem cube_zero (A : Tup K 0 → ℂ) (h h' : Tup K 0) : cube 0 A h h' = A PUnit.unit := rfl

theorem cube_succ (r : ℕ) (A : Tup K (r + 1) → ℂ) (k k' : K) (h h' : Tup K r) :
    cube (r + 1) A (k, h) (k', h') =
      cube r (fun y => A (k, y)) h h' * conj (cube r (fun y => A (k', y)) h h') := rfl

theorem cube_eq_mul_rest : ∀ (r : ℕ) (A : Tup K r → ℂ) (h h' : Tup K r),
    cube r A h h' = A h * rest r A h h'
  | 0, _, _, _ => (mul_one _).symm
  | r + 1, A, (k, h), (k', h') => by
    rw [cube_succ, cube_eq_mul_rest r fun y => A (k, y), mul_assoc]
    rfl

theorem cube_mul : ∀ (r : ℕ) (A A' : Tup K r → ℂ) (h h' : Tup K r),
    cube r (fun y => A y * A' y) h h' = cube r A h h' * cube r A' h h'
  | 0, _, _, _, _ => rfl
  | r + 1, A, A', (k, h), (k', h') => by
    simp only [cube_succ, cube_mul r, map_mul]
    ring

theorem cube_conj : ∀ (r : ℕ) (A : Tup K r → ℂ) (h h' : Tup K r),
    cube r (fun y => conj (A y)) h h' = conj (cube r A h h')
  | 0, _, _, _ => rfl
  | r + 1, A, (k, h), (k', h') => by
    simp only [cube_succ, cube_conj r, map_mul]

theorem cube_one : ∀ (r : ℕ) (h h' : Tup K r), cube r (fun _ => 1) h h' = 1
  | 0, _, _ => rfl
  | r + 1, (k, h), (k', h') => by simp [cube_succ, cube_one r]

theorem cube_prod {ι : Type*} (s : Finset ι) (r : ℕ) (A : ι → Tup K r → ℂ) (h h' : Tup K r) :
    cube r (fun y => ∏ i ∈ s, A i y) h h' = ∏ i ∈ s, cube r (A i) h h' := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cube_one]
  | insert i s hi ih => simp only [prod_insert hi, cube_mul, ih]

theorem norm_cube_le : ∀ (r : ℕ) {A : Tup K r → ℂ} (_ : ∀ y, ‖A y‖ ≤ 1) (h h' : Tup K r),
    ‖cube r A h h'‖ ≤ 1
  | 0, _, hA, _, _ => hA _
  | r + 1, A, hA, (k, h), (k', h') => by
    rw [cube_succ, norm_mul, RCLike.norm_conj]
    exact (mul_le_mul (norm_cube_le r (fun y => hA _) h h') (norm_cube_le r (fun y => hA _) h h')
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

theorem norm_rest_le : ∀ (r : ℕ) {A : Tup K r → ℂ} (_ : ∀ y, ‖A y‖ ≤ 1) (h h' : Tup K r),
    ‖rest r A h h'‖ ≤ 1
  | 0, _, _, _, _ => by simp [rest]
  | r + 1, A, hA, (k, h), (k', h') => by
    simp only [rest]
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_mul (norm_rest_le r (fun y => hA _) h h') (norm_cube_le r (fun y => hA _) h h')
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

end Cube

/-! ### Functions of lower complexity -/

section Low

variable {K : Type u}

/-- The function `ψ` of `r` variables is a product of `r` functions of absolute value at most one,
such that the factor number `j` does not depend on the variable number `j`. -/
def IsLow : (r : ℕ) → (Tup K r → ℂ) → Prop
  | 0, ψ => ψ PUnit.unit = 1
  | r + 1, ψ => ∃ (ψ₁ : Tup K r → ℂ) (ψ₂ : K → Tup K r → ℂ), (∀ h, ‖ψ₁ h‖ ≤ 1) ∧
    (∀ k, IsLow r (ψ₂ k)) ∧ ∀ k h, ψ (k, h) = ψ₁ h * ψ₂ k h

theorem IsLow.mul : ∀ {r : ℕ} {ψ ψ' : Tup K r → ℂ}, IsLow r ψ → IsLow r ψ' →
    IsLow r fun h => ψ h * ψ' h
  | 0, ψ, ψ', h, h' => by
    change ψ PUnit.unit * ψ' PUnit.unit = 1
    rw [show ψ PUnit.unit = 1 from h, show ψ' PUnit.unit = 1 from h', mul_one]
  | r + 1, ψ, ψ', ⟨ψ₁, ψ₂, h₁, h₂, h₃⟩, ⟨ψ₁', ψ₂', h₁', h₂', h₃'⟩ =>
    ⟨fun h => ψ₁ h * ψ₁' h, fun k h => ψ₂ k h * ψ₂' k h, fun h => by
      rw [norm_mul]
      exact (mul_le_mul (h₁ h) (h₁' h) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1),
      fun k => (h₂ k).mul (h₂' k), fun k h => by
        change ψ (k, h) * ψ' (k, h) = _
        rw [h₃, h₃']
        ring⟩

theorem IsLow.star : ∀ {r : ℕ} {ψ : Tup K r → ℂ}, IsLow r ψ → IsLow r fun h => conj (ψ h)
  | 0, ψ, h => by
    change conj (ψ PUnit.unit) = 1
    rw [show ψ PUnit.unit = 1 from h, map_one]
  | r + 1, ψ, ⟨ψ₁, ψ₂, h₁, h₂, h₃⟩ =>
    ⟨fun h => conj (ψ₁ h), fun k h => conj (ψ₂ k h), fun h => by simpa using h₁ h,
      fun k => (h₂ k).star, fun k h => by
        change conj (ψ (k, h)) = _
        rw [h₃, map_mul]⟩

/-- For a fixed second point, the product of the other factors of a cube has lower complexity. -/
theorem isLow_rest : ∀ (r : ℕ) {A : Tup K r → ℂ} (_ : ∀ y, ‖A y‖ ≤ 1) (h' : Tup K r),
    IsLow r fun h => rest r A h h'
  | 0, _, _, _ => rfl
  | r + 1, A, hA, (k', h') =>
    ⟨fun h => conj (cube r (fun y => A (k', y)) h h'),
      fun k h => rest r (fun y => A (k, y)) h h',
      fun h => by simpa using norm_cube_le r (fun y => hA (k', y)) h h',
      fun k => isLow_rest r (fun y => hA (k, y)) h', fun k h => mul_comm _ _⟩

/-- One step of the inequality of Cauchy, Schwarz and Gowers. -/
theorem norm_expect_mul_sq_le {r : ℕ} (Φ : Finset K) (H : Finset (Tup K r)) (A : Tup K (r + 1) → ℂ)
    {ψ₁ : Tup K r → ℂ} (h₁ : ∀ h, ‖ψ₁ h‖ ≤ 1) (ψ₂ : K → Tup K r → ℂ) :
    ‖𝔼 k ∈ Φ, 𝔼 h ∈ H, A (k, h) * (ψ₁ h * ψ₂ k h)‖ ^ 2 ≤
      ‖𝔼 k ∈ Φ, 𝔼 k' ∈ Φ, 𝔼 h ∈ H,
        A (k, h) * conj (A (k', h)) * (ψ₂ k h * conj (ψ₂ k' h))‖ := by
  have e₁ : 𝔼 k ∈ Φ, 𝔼 h ∈ H, A (k, h) * (ψ₁ h * ψ₂ k h) =
      𝔼 h ∈ H, ψ₁ h * 𝔼 k ∈ Φ, A (k, h) * ψ₂ k h := by
    rw [expect_comm]
    refine expect_congr rfl fun h _ => ?_
    rw [mul_expect]
    exact expect_congr rfl fun k _ => by ring
  have e₂ : ((𝔼 h ∈ H, ‖𝔼 k ∈ Φ, A (k, h) * ψ₂ k h‖ ^ 2 : ℝ) : ℂ) =
      𝔼 k ∈ Φ, 𝔼 k' ∈ Φ, 𝔼 h ∈ H, A (k, h) * conj (A (k', h)) * (ψ₂ k h * conj (ψ₂ k' h)) := by
    rw [Complex.ofReal_expect, expect_congr rfl fun h _ => norm_expect_sq Φ _, expect_comm]
    refine expect_congr rfl fun k _ => ?_
    rw [expect_comm]
    exact expect_congr rfl fun k' _ => expect_congr rfl fun h _ => by
      rw [map_mul]
      ring
  rw [e₁, ← e₂, Complex.norm_real, Real.norm_of_nonneg (expect_nonneg fun h _ => sq_nonneg _)]
  calc ‖𝔼 h ∈ H, ψ₁ h * 𝔼 k ∈ Φ, A (k, h) * ψ₂ k h‖ ^ 2
      ≤ (𝔼 h ∈ H, ‖𝔼 k ∈ Φ, A (k, h) * ψ₂ k h‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_expect_le _ _).trans ?_) 2
        refine expect_le_expect fun h _ => ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (h₁ h)
    _ ≤ _ := sq_expect_le H _

/-- The inequality of Cauchy, Schwarz and Gowers for `r + 1` variables. -/
theorem norm_expect_mul_pow_succ_le : ∀ (r : ℕ) {H : Finset (Tup K (r + 1))} (_ : IsBox (r + 1) H)
    (A : Tup K (r + 1) → ℂ) {ψ : Tup K (r + 1) → ℂ} (_ : IsLow (r + 1) ψ),
    ‖𝔼 h ∈ H, A h * ψ h‖ ^ 2 ^ (r + 1) ≤ (𝔼 h ∈ H, 𝔼 h' ∈ H, cube (r + 1) A h h').re
  | 0, H, ⟨Φ, hΦ, H', hH', hH⟩, A, ψ, ⟨ψ₁, ψ₂, h₁, h₂, h₃⟩ => by
    obtain rfl : H' = {PUnit.unit} := hH'
    subst hH
    have e : 𝔼 h ∈ Φ ×ˢ {PUnit.unit}, 𝔼 h' ∈ Φ ×ˢ {PUnit.unit}, cube (0 + 1) A h h' =
        ((‖𝔼 k ∈ Φ, A (k, PUnit.unit)‖ ^ 2 : ℝ) : ℂ) := by
      rw [norm_expect_sq, expect_product]
      refine expect_congr rfl fun k _ => ?_
      rw [expect_singleton, expect_product]
      exact expect_congr rfl fun k' _ => by rw [expect_singleton]; rfl
    rw [e, Complex.ofReal_re, expect_product]
    simp only [expect_singleton, zero_add, pow_one]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h₄ : ∀ k, ψ₂ k PUnit.unit = 1 := h₂
    have e₁ : 𝔼 k ∈ Φ, A (k, PUnit.unit) * ψ (k, PUnit.unit) =
        (𝔼 k ∈ Φ, A (k, PUnit.unit)) * ψ₁ PUnit.unit := by
      rw [expect_mul]
      exact expect_congr rfl fun k _ => by rw [h₃, h₄, mul_one]
    rw [e₁, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h₁ _)
  | r + 1, H, ⟨Φ, hΦ, H', hH', hH⟩, A, ψ, ⟨ψ₁, ψ₂, h₁, h₂, h₃⟩ => by
    subst hH
    have e : 𝔼 h ∈ Φ ×ˢ H', 𝔼 h' ∈ Φ ×ˢ H', cube (r + 1 + 1) A h h' =
        𝔼 k ∈ Φ, 𝔼 k' ∈ Φ, 𝔼 h ∈ H', 𝔼 h' ∈ H',
          cube (r + 1) (fun y => A (k, y) * conj (A (k', y))) h h' := by
      rw [expect_product]
      refine expect_congr rfl fun k _ => ?_
      rw [expect_comm]
      rw [expect_product]
      refine expect_congr rfl fun k' _ => ?_
      rw [expect_comm]
      refine expect_congr rfl fun h _ => expect_congr rfl fun h' _ => ?_
      rw [cube_mul, cube_conj]
      rfl
    have e₁ : 𝔼 h ∈ Φ ×ˢ H', A h * ψ h = 𝔼 k ∈ Φ, 𝔼 h ∈ H', A (k, h) * (ψ₁ h * ψ₂ k h) := by
      rw [expect_product]
      exact expect_congr rfl fun k _ => expect_congr rfl fun h _ => by rw [h₃]
    rw [e, e₁, pow_succ', pow_mul, Complex.re_expect]
    refine (pow_le_pow_left₀ (sq_nonneg _)
      ((norm_expect_mul_sq_le Φ H' A h₁ ψ₂).trans (norm_expect_le _ _)) _).trans ?_
    refine (pow_expect_le Φ (fun _ _ => norm_nonneg _) _).trans (expect_le_expect fun k _ => ?_)
    rw [Complex.re_expect]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_expect_le _ _) _).trans ?_
    refine (pow_expect_le Φ (fun _ _ => norm_nonneg _) _).trans (expect_le_expect fun k' _ => ?_)
    exact norm_expect_mul_pow_succ_le r hH' (fun h => A (k, h) * conj (A (k', h)))
      ((h₂ k).mul (h₂ k').star)

/-- **The inequality of Cauchy, Schwarz and Gowers.** The average over a box of the product of a
function `A` of at least one variable and a function `ψ` of lower complexity is bounded by the
average of the cube of `A`, which is a nonnegative real number. -/
theorem norm_expect_mul_pow_le {r : ℕ} (hr : r ≠ 0) {H : Finset (Tup K r)} (hH : IsBox r H)
    (A : Tup K r → ℂ) {ψ : Tup K r → ℂ} (hψ : IsLow r ψ) :
    ‖𝔼 h ∈ H, A h * ψ h‖ ^ 2 ^ r ≤ (𝔼 h ∈ H, 𝔼 h' ∈ H, cube r A h h').re := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  exact norm_expect_mul_pow_succ_le r hH A hψ

end Low

end P0095
