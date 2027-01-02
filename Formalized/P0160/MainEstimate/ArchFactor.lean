module

public import Formalized.P0160.MainEstimate.Pivot
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sums and determinants for one absolute value

Let `v` be an absolute value of a field. The absolute value of a sum of `N` terms is at most
`P0160.archFactor v N` times the largest absolute value of the terms, where this factor is `1` if
`v` is not Archimedean, and `N` otherwise. In the same way we estimate determinants
(`P0160.abv_det_le_prod`), and we compute the coefficients of linear forms by the rule of Cramer
(`P0160.vecMul_inv_mul_det`).
-/

@[expose] public section

open Matrix

namespace P0160

variable {𝕜 : Type*} [Field 𝕜] (v : AbsoluteValue 𝕜 ℝ)

open Classical in
/-- The factor in the estimate of a sum of `N` terms: `1` if the absolute value is not Archimedean,
and `N` otherwise. -/
noncomputable def archFactor (N : ℕ) : ℝ := if IsNonarchimedean v then 1 else N

variable {v}

theorem archFactor_of_isNonarchimedean (hv : IsNonarchimedean v) (N : ℕ) : archFactor v N = 1 :=
  ite_eq_left hv

theorem archFactor_of_archimedean (hv : ¬ IsNonarchimedean v) (N : ℕ) : archFactor v N = N :=
  ite_eq_right hv

theorem archFactor_nonneg (N : ℕ) : 0 ≤ archFactor v N := by
  unfold archFactor
  split_ifs <;> positivity

theorem one_le_archFactor {N : ℕ} (hN : 0 < N) : 1 ≤ archFactor v N := by
  unfold archFactor
  split_ifs
  · exact le_rfl
  · exact_mod_cast hN

theorem archFactor_pos {N : ℕ} (hN : 0 < N) : 0 < archFactor v N :=
  zero_lt_one.trans_le (one_le_archFactor hN)

theorem archFactor_mono {N M : ℕ} (h : N ≤ M) : archFactor v N ≤ archFactor v M := by
  unfold archFactor
  split_ifs
  · exact le_rfl
  · exact_mod_cast h

theorem archFactor_mul (N M : ℕ) : archFactor v (N * M) = archFactor v N * archFactor v M := by
  unfold archFactor
  split_ifs
  · rw [one_mul]
  · push_cast
    rfl

theorem archFactor_pow (N k : ℕ) : archFactor v (N ^ k) = archFactor v N ^ k := by
  unfold archFactor
  split_ifs
  · rw [one_pow]
  · push_cast
    rfl

theorem archFactor_le (N : ℕ) : archFactor v N ≤ max 1 (N : ℝ) := by
  unfold archFactor
  split_ifs
  exacts [le_max_left _ _, le_max_right _ _]

/-- **Sums.** -/
theorem abv_sum_le_archFactor {α : Type*} (s : Finset α) {x : α → 𝕜} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, v (x i) ≤ M) : v (∑ i ∈ s, x i) ≤ archFactor v s.card * M := by
  by_cases hv : IsNonarchimedean v
  · rw [archFactor_of_isNonarchimedean hv, one_mul]
    exact sum_le_of_isNonarchimedean hv s hM h
  · rw [archFactor_of_archimedean hv, ← nsmul_eq_mul]
    exact (v.sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ h)

/-- The values of a linear form. -/
theorem abv_dotProduct_le {κ : Type*} [Fintype κ] {x y : κ → 𝕜} {M M' : ℝ} (hM : 0 ≤ M)
    (hM' : 0 ≤ M') (hx : ∀ i, v (x i) ≤ M) (hy : ∀ i, v (y i) ≤ M') :
    v (x ⬝ᵥ y) ≤ archFactor v (Fintype.card κ) * (M * M') := by
  rw [← Finset.card_univ]
  refine abv_sum_le_archFactor _ (by positivity) fun i _ => ?_
  rw [map_mul]
  exact mul_le_mul (hx i) (hy i) (v.nonneg _) hM

/-- **Determinants.** If the entries of the column `c` have an absolute value of at most `B c`, then
the determinant is at most the product of the `B c`, up to a factor. -/
theorem abv_det_le_prod {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ 𝕜} {B : κ → ℝ}
    (h : ∀ s c, v (A s c) ≤ B c) :
    v A.det ≤ archFactor v (Fintype.card κ).factorial * ∏ c, B c := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
  · rw [det_isEmpty, map_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact one_le_archFactor (Nat.factorial_pos _)
  have hB (c) : 0 ≤ B c := (v.nonneg _).trans (h k c)
  rw [det_apply, ← Fintype.card_perm, ← Finset.card_univ]
  refine abv_sum_le_archFactor _ (Finset.prod_nonneg fun c _ => hB c) fun σ _ => ?_
  have h1 : v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = ∏ i, v (A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2
    · rw [h2, one_smul, map_prod]
    · rw [h2, Units.neg_smul, one_smul, AbsoluteValue.map_neg, map_prod]
  rw [h1]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => h _ i

/-- **The rule of Cramer** for the rows: the coefficients of a vector `y` with respect to the rows
of an invertible matrix `A`. -/
theorem vecMul_inv_mul_det {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : IsUnit A.det) (y : n → 𝕜) (k : n) : (y ᵥ* A⁻¹) k * A.det = (A.updateRow k y).det := by
  have h1 : y = ∑ i, (y ᵥ* A⁻¹) i • A i := by
    rw [← Matrix.vecMul_eq_sum, vecMul_vecMul, nonsing_inv_mul _ hA, vecMul_one]
  conv_rhs => rw [h1]
  rw [det_updateRow_sum, smul_eq_mul]

end P0160
