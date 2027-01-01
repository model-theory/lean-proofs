module

public import Formalized.P0160.Limit
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Estimates at a place

Let `(|·|_w)` be the absolute values that represent the height of a field `L`. This file contains
estimates of sums, determinants and values of polynomials for one of these absolute values. The
function `two R w = max (log |2|_w) 0` is `log 2` at the Archimedean places and `0` at the other
ones, so the number of the summands `n` contributes `logb 2 n * two R w` to the logarithm.

* `P0160.abv_sum_le`, `P0160.abv_det_le`: sums and determinants.
* `P0160.polySize`, `P0160.abv_aeval_le`: values of polynomials.
* `P0160.Close`: two elements of absolute value at most `1` whose difference has an absolute value
  of at most `δ`. If two rows of a matrix with entries of absolute value at most `1` are close to
  each other, then the determinant has an absolute value of at most `δ`
  (`P0160.abv_det_le_of_close_rows`).
-/

@[expose] public section

open P0102 MvPolynomial Function

universe w

namespace P0160

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L} (R : H.Repr)

theorem abv_eq_exp_lg (w : R.Ω) {c : L} (hc : c ≠ 0) : R.abv w c = Real.exp (lg R w c) :=
  (exp_lg R w hc).symm

theorem abv_le_exp_max (w : R.Ω) (c : L) : R.abv w c ≤ Real.exp (max 0 (lg R w c)) := by
  by_cases hc : c = 0
  · rw [hc, map_zero]
    positivity
  · rw [abv_eq_exp_lg R w hc]
    exact Real.exp_le_exp.2 (le_max_right _ _)

theorem isNonarchimedean_sum_le {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v) {α : Type*}
    (s : Finset α) {x : α → L} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, v (x i) ≤ M) :
    v (∑ i ∈ s, x i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv _ _).trans (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem logb_natCast_nonneg (n : ℕ) : 0 ≤ Real.logb 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)

theorem abv_sum_le (w : R.Ω) {α : Type*} (s : Finset α) {x : α → L} {M : ℝ}
    (h : ∀ i ∈ s, R.abv w (x i) ≤ Real.exp M) :
    R.abv w (∑ i ∈ s, x i) ≤ Real.exp (M + Real.logb 2 s.card * two R w) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.sum_empty, map_zero]
    positivity
  by_cases hw : IsNonarchimedean (R.abv w)
  · rw [two_of_isNonarchimedean R hw, mul_zero, add_zero]
    exact isNonarchimedean_sum_le hw s (Real.exp_pos _).le h
  · have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    rw [two_of_archimedean R hw, Real.logb, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.exp_add, Real.exp_log hc, mul_comm, ← nsmul_eq_mul]
    exact ((R.abv w).sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ h)

section Det

variable {m : Type*} [Fintype m] [DecidableEq m]

theorem abv_det_le (w : R.Ω) (M : Matrix m m L) {E : ℝ}
    (h : ∀ σ : Equiv.Perm m, ∏ i, R.abv w (M (σ i) i) ≤ Real.exp E) :
    R.abv w M.det ≤ Real.exp (E + Real.logb 2 (Fintype.card m).factorial * two R w) := by
  rw [Matrix.det_apply, ← Fintype.card_perm, ← Finset.card_univ]
  refine abv_sum_le R w _ fun σ _ => ?_
  have h1 : R.abv w (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = ∏ i, R.abv w (M (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2
    · rw [h2, one_smul, map_prod]
    · rw [h2, Units.neg_smul, one_smul, AbsoluteValue.map_neg, map_prod]
  rw [h1]
  exact h σ

end Det

/-! ### Values of polynomials -/

section Polynomial

variable {k : Subfield L} {τ : Type*}

/-- The contribution of the coefficients and of the number of the monomials of a polynomial to an
upper bound for the logarithms of its values. -/
noncomputable def polySize (Φ : MvPolynomial τ k) (w : R.Ω) : ℝ :=
  ∑ d ∈ Φ.support, max 0 (lg R w (Φ.coeff d)) + Real.logb 2 Φ.support.card * two R w

variable {R} in
theorem polySize_nonneg (Φ : MvPolynomial τ k) (w : R.Ω) : 0 ≤ polySize R Φ w :=
  add_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    (mul_nonneg (logb_natCast_nonneg _) (two_nonneg R w))

theorem polySize_eq_zero {w : R.Ω} (hw : ∀ c ∈ k, lg R w c = 0)
    (hw' : IsNonarchimedean (R.abv w)) (Φ : MvPolynomial τ k) : polySize R Φ w = 0 := by
  rw [polySize, two_of_isNonarchimedean R hw', mul_zero, add_zero]
  exact Finset.sum_eq_zero fun d _ => by rw [hw _ (Φ.coeff d).2, max_self]

theorem abv_aeval_le (w : R.Ω) (Φ : MvPolynomial τ k) {v : τ → L} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t, R.abv w (v t) ≤ Real.exp M) :
    R.abv w (aeval v Φ) ≤ Real.exp (polySize R Φ w + Φ.totalDegree * M) := by
  rw [aeval_def, eval₂_eq, polySize, add_right_comm]
  refine abv_sum_le R w _ fun d hd => ?_
  rw [map_mul, map_prod, Real.exp_add]
  refine mul_le_mul ((abv_le_exp_max R w _).trans (Real.exp_le_exp.2 ?_)) ?_
    (Finset.prod_nonneg fun _ _ => (R.abv w).nonneg _) (Real.exp_pos _).le
  · exact Finset.single_le_sum (f := fun d => max 0 (lg R w (Φ.coeff d)))
      (fun _ _ => le_max_left _ _) hd
  · calc ∏ i ∈ d.support, R.abv w (v i ^ d i) ≤ ∏ i ∈ d.support, Real.exp (d i * M) := by
          refine Finset.prod_le_prod₀ (fun _ _ => (R.abv w).nonneg _) fun i _ => ?_
          rw [map_pow, Real.exp_natCast_mul]
          exact pow_le_pow_left₀ ((R.abv w).nonneg _) (h i) _
      _ = Real.exp ((∑ i ∈ d.support, d i : ℕ) * M) := by
          rw [← Real.exp_sum, Nat.cast_sum, Finset.sum_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hM)
          exact_mod_cast le_totalDegree hd

theorem measurable_polySize (Φ : MvPolynomial τ k) : Measurable (polySize R Φ) :=
  (Finset.measurable_fun_sum _ fun _ _ => measurable_const.max (measurable_lg R _)).add
    ((measurable_two R).const_mul _)

theorem integrable_polySize (Φ : MvPolynomial τ k) :
    MeasureTheory.Integrable (polySize R Φ) R.ν :=
  (MeasureTheory.integrable_finsetSum _ fun _ _ =>
    (MeasureTheory.integrable_zero _ _ _).sup (integrable_lg R _)).add
      ((integrable_two R).const_mul _)

end Polynomial

/-! ### Elements that are close to each other -/

/-- The elements `x` and `y` have an absolute value of at most `1`, and their difference has an
absolute value of at most `δ`. -/
def Close (v : AbsoluteValue L ℝ) (δ : ℝ) (x y : L) : Prop := v x ≤ 1 ∧ v y ≤ 1 ∧ v (x - y) ≤ δ

namespace Close

variable {v : AbsoluteValue L ℝ} {δ : ℝ} {x y x' y' : L}

theorem refl (hδ : 0 ≤ δ) (hx : v x ≤ 1) : Close v δ x x := ⟨hx, hx, by simpa using hδ⟩

theorem add (hv : IsNonarchimedean v) (h : Close v δ x y) (h' : Close v δ x' y') :
    Close v δ (x + x') (y + y') := by
  refine ⟨(hv _ _).trans (max_le h.1 h'.1), (hv _ _).trans (max_le h.2.1 h'.2.1), ?_⟩
  rw [add_sub_add_comm]
  exact (hv _ _).trans (max_le h.2.2 h'.2.2)

theorem mul (hv : IsNonarchimedean v) (h : Close v δ x y) (h' : Close v δ x' y') :
    Close v δ (x * x') (y * y') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) h.1).trans h'.1
  · rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) h.2.1).trans h'.2.1
  · have h1 : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
    rw [h1]
    refine (hv _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) h.1).trans h'.2.2
    · rw [map_mul]
      exact (mul_le_of_le_one_right (v.nonneg _) h'.2.1).trans h.2.2

theorem pow (hv : IsNonarchimedean v) (hδ : 0 ≤ δ) (h : Close v δ x y) (n : ℕ) :
    Close v δ (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using refl (v := v) (x := 1) hδ (by rw [map_one])
  | succ n ih => simpa only [pow_succ] using ih.mul hv h

theorem finsetSum (hv : IsNonarchimedean v) (hδ : 0 ≤ δ) {α : Type*} (s : Finset α) {x y : α → L}
    (h : ∀ i ∈ s, Close v δ (x i) (y i)) : Close v δ (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl (v := v) (x := 0) hδ (by rw [map_zero]; exact zero_le_one)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add hv (ih fun j hj => h j (by simp [hj]))

theorem finsetProd (hv : IsNonarchimedean v) (hδ : 0 ≤ δ) {α : Type*} (s : Finset α) {x y : α → L}
    (h : ∀ i ∈ s, Close v δ (x i) (y i)) : Close v δ (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl (v := v) (x := 1) hδ (by rw [map_one])
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul hv (ih fun j hj => h j (by simp [hj]))

theorem aeval (hv : IsNonarchimedean v) (hδ : 0 ≤ δ) {k : Subfield L} (hk : ∀ c ∈ k, v c ≤ 1)
    {τ : Type*} (Φ : MvPolynomial τ k) {x y : τ → L} (h : ∀ t, Close v δ (x t) (y t)) :
    Close v δ (MvPolynomial.aeval x Φ) (MvPolynomial.aeval y Φ) := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq]
  exact finsetSum hv hδ _ fun d _ => (refl hδ (hk _ (Φ.coeff d).2)).mul hv
    (finsetProd hv hδ _ fun i _ => (h i).pow hv hδ _)

/-- A quotient, if the denominators have the absolute value `1`. -/
theorem div (hv : IsNonarchimedean v) (h : Close v δ x y) (h' : Close v δ x' y') (hx' : v x' = 1)
    (hy' : v y' = 1) : Close v δ (x / x') (y / y') := by
  have h1 : x' ≠ 0 := v.ne_zero_iff.1 (by rw [hx']; exact one_ne_zero)
  have h2 : y' ≠ 0 := v.ne_zero_iff.1 (by rw [hy']; exact one_ne_zero)
  refine ⟨by rw [map_div₀, hx', div_one]; exact h.1,
    by rw [map_div₀, hy', div_one]; exact h.2.1, ?_⟩
  have h3 : x / x' - y / y' = (x * (y' - x') + (x - y) * x') / (x' * y') := by
    field_simp
    ring
  rw [h3, map_div₀, map_mul v x', hx', hy', mul_one, div_one]
  refine (hv _ _).trans (max_le ?_ ?_)
  · rw [map_mul, v.map_sub]
    exact (mul_le_of_le_one_left (v.nonneg _) h.1).trans h'.2.2
  · rw [map_mul, hx', mul_one]
    exact h.2.2

end Close

section Det

variable {v : AbsoluteValue L ℝ} {m : Type*} [Fintype m] [DecidableEq m]

/-- If the entries of a row have an absolute value of at most `δ` and the other entries have an
absolute value of at most `1`, then the determinant has an absolute value of at most `δ`. -/
theorem abv_det_le_of_row (hv : IsNonarchimedean v) {δ : ℝ} (hδ : 0 ≤ δ) {M : Matrix m m L}
    (h1 : ∀ s t, v (M s t) ≤ 1) {s₀ : m} (h2 : ∀ t, v (M s₀ t) ≤ δ) : v M.det ≤ δ := by
  rw [Matrix.det_apply]
  refine isNonarchimedean_sum_le hv _ hδ fun σ _ => ?_
  have h3 : v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = ∏ i, v (M (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2
    · rw [h2, one_smul, map_prod]
    · rw [h2, Units.neg_smul, one_smul, AbsoluteValue.map_neg, map_prod]
  rw [h3, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ.symm s₀)), σ.apply_symm_apply]
  refine (mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _)
    fun i _ => h1 _ _)).trans (h2 _)

theorem abv_det_le_of_close_rows (hv : IsNonarchimedean v) {δ : ℝ} (hδ : 0 ≤ δ) {M : Matrix m m L}
    (h1 : ∀ s t, v (M s t) ≤ 1) {s₀ s₁ : m} (hs : s₀ ≠ s₁) (h2 : ∀ t, v (M s₀ t - M s₁ t) ≤ δ) :
    v M.det ≤ δ := by
  rw [← Matrix.det_updateRow_add_smul_self M hs (-1)]
  refine abv_det_le_of_row (s₀ := s₀) hv hδ (fun s t => ?_) fun t => ?_
  · by_cases hs' : s = s₀
    · subst hs'
      rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, neg_smul, one_smul]
      exact (hv _ _).trans (max_le (h1 _ _) (by rw [v.map_neg]; exact h1 _ _))
    · rw [Matrix.updateRow_ne hs']
      exact h1 _ _
  · rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, neg_smul, one_smul, ← sub_eq_add_neg]
    exact h2 t

theorem abv_det_le_of_close_cols (hv : IsNonarchimedean v) {δ : ℝ} (hδ : 0 ≤ δ) {M : Matrix m m L}
    (h1 : ∀ s t, v (M s t) ≤ 1) {t₀ t₁ : m} (ht : t₀ ≠ t₁) (h2 : ∀ s, v (M s t₀ - M s t₁) ≤ δ) :
    v M.det ≤ δ := by
  rw [← Matrix.det_transpose]
  exact abv_det_le_of_close_rows hv hδ (fun s t => h1 t s) ht h2

end Det

end P0160
