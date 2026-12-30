module

public import Formalized.P0102.BigLift.Cost
public import Formalized.P0102.BigLift.Forms
public import Formalized.P0102.Places.Main
import Formalized.P0102.FunctionField.Minors
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The height of the space of all forms of a degree

This file is Lemma 5 and Proposition 4 in Step 3 of the proof that is described in
`Formalized.P0102.BigLift.Main`. The definitions are in `Formalized.P0102.BigLift.Forms`.

For a matrix `A` with `m` rows and `r` columns, `P0102.BigLift.formMatrix A D` is the matrix of the
coefficients of the monomials of degree `D` in the linear forms `ℓ_i = ∑ j, A i j * z_j`. It is
multiplicative in `A` (`formMatrix_mul`). For a square matrix `B` it is the matrix of the
substitution `z ↦ B z` on the forms of degree `D`, in the basis of the monomials.

* `P0102.BigLift.det_formMatrix` (Lemma 5): the determinant of this substitution is `det B ^ κ`,
  where `κ` is the sum of the exponents of one variable over all monomials of degree `D`. The proof
  reduces to diagonal matrices and transvections.
* `annSpace_bot`: the space `N_D(0)` is the column space of `formMatrix Y D`.
* `abv_minors_formMatrix_le`: the estimate of the minors of `formMatrix Y D` at one absolute value.
  One divides `Y` by the `r` rows whose minor is the largest there; by the rule of Cramer the
  quotient has entries of absolute value at most `1`.
* `P0102.BigLift.annHeight_bot_le` (Proposition 4): `a_0(D) ≤ κ_D (plucker Y + ρ r log r)` with
  `κ_D = D * dim S_D / r`.
-/

@[expose] public section

universe w

open MvPolynomial MeasureTheory

namespace P0102.BigLift

variable {e : ℝ} {K : Type w} [Field K] {m r s : ℕ}

/-! ### The matrix of the coefficients, and Lemma 5 -/

/-- The matrix of the coefficients of the monomials `ℓ ^ α` of degree `D` in the linear forms. -/
noncomputable def formMatrix (A : Matrix (Fin m) (Fin r) K) (D : ℕ) :
    Matrix (Mon m D) (Mon r D) K :=
  Matrix.of fun α β => (monForm A α).coeff (monExp β)

/-- The substitution of the linear forms of `B` into those of `A` gives those of `A * B`. -/
theorem aeval_linForm (A : Matrix (Fin m) (Fin r) K) (B : Matrix (Fin r) (Fin s) K) (i : Fin m) :
    aeval (linForm B) (linForm A i) = linForm (A * B) i := by
  simp only [linForm, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, algebraMap_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [mul_assoc]

/-- The substitution of the linear forms of `B` into a monomial in those of `A`. -/
theorem aeval_monForm (A : Matrix (Fin m) (Fin r) K) (B : Matrix (Fin r) (Fin s) K) {D : ℕ}
    (α : Mon m D) : aeval (linForm B) (monForm A α) = monForm (A * B) α := by
  simp only [monForm, map_prod, map_pow, aeval_linForm]

/-- The matrix of the coefficients is multiplicative. -/
theorem formMatrix_mul (A : Matrix (Fin m) (Fin r) K) (B : Matrix (Fin r) (Fin s) K) (D : ℕ)
    [Fintype (Mon r D)] : formMatrix (A * B) D = formMatrix A D * formMatrix B D := by
  ext α β
  rw [Matrix.mul_apply]
  simp only [formMatrix, Matrix.of_apply]
  rw [← aeval_monForm]
  conv_lhs => rw [eq_sum_monomial (monForm_isHomogeneous A α)]
  rw [map_sum, coeff_sum]
  exact Finset.sum_congr rfl fun γ _ => by
    rw [map_smul, aeval_linForm_monomial, smul_eq_C_mul, coeff_C_mul]

/-- A monomial as a product of powers of the variables. -/
theorem monomial_monExp {n D : ℕ} (α : Mon n D) :
    monomial (monExp α) (1 : K) = ∏ i, X i ^ α.1 i := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl

/-- The matrix of the coefficients for a diagonal matrix is diagonal. -/
theorem formMatrix_diagonal (d : Fin r → K) (D : ℕ) [DecidableEq (Mon r D)] :
    formMatrix (Matrix.diagonal d) D = Matrix.diagonal fun α : Mon r D => ∏ i, d i ^ α.1 i := by
  classical
  ext α β
  have h1 (i : Fin r) : linForm (Matrix.diagonal d) i = C (d i) * X i := by
    rw [linForm, Finset.sum_eq_single i (fun j _ hj => by
      rw [Matrix.diagonal_apply_ne _ hj.symm, C_0, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h), Matrix.diagonal_apply_eq]
  have h2 : monForm (Matrix.diagonal d) α = C (∏ i, d i ^ α.1 i) * monomial (monExp α) 1 := by
    simp only [monForm, h1, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow, monomial_monExp]
  simp only [formMatrix, Matrix.of_apply, h2, coeff_C_mul, coeff_monomial, Matrix.diagonal_apply]
  by_cases h : α = β
  · simp [h]
  · have h' : ¬monExp β = monExp α := fun h' => h (monExp_injective h').symm
    simp [h, h']

/-- For a transvection `z_i ↦ z_i + c z_j` the coefficient of `z ^ β` in the image of `z ^ α` is
that of the identity if the exponent of `z_j` in `β` is at most that in `α`. -/
theorem formMatrix_transvection (t : Matrix.TransvectionStruct (Fin r) K) {D : ℕ}
    [DecidableEq (Mon r D)] (α β : Mon r D) (h : β.1 t.j ≤ α.1 t.j) :
    formMatrix t.toMatrix D α β = if α = β then 1 else 0 := by
  classical
  have h1 (k : Fin r) : linForm t.toMatrix k = X k + if k = t.i then C t.c * X t.j else 0 := by
    simp only [linForm, Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_apply,
      map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single k (fun l _ hl => by rw [Matrix.one_apply_ne hl.symm, C_0, zero_mul])
        (fun h => absurd (Finset.mem_univ k) h), Matrix.one_apply_eq, C_1, one_mul]
    · by_cases hk : k = t.i
      · rw [ite_eq_left hk, Finset.sum_eq_single t.j]
        · simp [hk]
        · intro l _ hl
          simp [Ne.symm hl]
        · simp
      · rw [ite_eq_right hk]
        exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
  have h2 : X t.j ^ (α.1 t.j + 1) ∣ monForm t.toMatrix α - monomial (monExp α) (1 : K) := by
    rw [monomial_monExp, monForm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t.i),
      ← Finset.mul_prod_erase _ (fun k => (X k : MvPolynomial (Fin r) K) ^ α.1 k)
        (Finset.mem_univ t.i),
      Finset.prod_congr rfl fun k hk => by
        rw [h1 k, ite_eq_right (Finset.ne_of_mem_erase hk), add_zero],
      ← sub_mul, pow_succ']
    refine mul_dvd_mul ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨t.hij.symm,
      Finset.mem_univ _⟩))
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ _)
    rw [h1, ite_eq_left rfl, add_sub_cancel_left]
    exact dvd_mul_left _ _
  obtain ⟨W, hW⟩ := h2
  have h3 : monForm t.toMatrix α =
      monomial (monExp α) 1 + monomial (Finsupp.single t.j (α.1 t.j + 1)) 1 * W := by
    rw [← X_pow_eq_monomial, ← hW]; ring
  change (monForm t.toMatrix α).coeff (monExp β) = _
  have h4 (P Q : MvPolynomial (Fin r) K) :
      (P + Q).coeff (monExp β) = P.coeff (monExp β) + Q.coeff (monExp β) :=
    (lcoeff K (monExp β)).map_add P Q
  rw [h3, h4, coeff_monomial_mul', ite_eq_right, add_zero, coeff_monomial]
  · exact if_congr ⟨fun h' => (monExp_injective h').symm, fun h' => by rw [h']⟩ rfl rfl
  · intro h'
    have := h' t.j
    simp only [Finsupp.single_eq_same] at this
    exact absurd (this.trans h) (by simp)

/-- The matrix of the coefficients for a transvection has the determinant `1`: it is triangular
for the exponent of `z_j`, with identity blocks. -/
theorem det_formMatrix_transvection (t : Matrix.TransvectionStruct (Fin r) K) (D : ℕ)
    [Fintype (Mon r D)] [DecidableEq (Mon r D)] : (formMatrix t.toMatrix D).det = 1 := by
  have h : (formMatrix t.toMatrix D).BlockTriangular fun β : Mon r D => β.1 t.j := by
    intro α β hαβ
    rw [formMatrix_transvection t α β hαβ.le, ite_eq_right]
    rintro rfl
    exact lt_irrefl _ hαβ
  rw [h.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have h1 : (formMatrix t.toMatrix D).toSquareBlock (fun β : Mon r D => β.1 t.j) a = 1 := by
    ext ⟨α, hα⟩ ⟨β, hβ⟩
    change formMatrix t.toMatrix D α β = _
    rw [formMatrix_transvection t α β (by rw [hα, hβ]), Matrix.one_apply]
    simp only [Subtype.mk.injEq]
  rw [h1, Matrix.det_one]

/-- **Lemma 5.** The determinant of the substitution `z ↦ B z` on the forms of degree `D`, that is,
of the matrix of the coefficients for a square matrix `B`, is `det B ^ κ`, where `κ` is the sum of
the first exponents of all monomials of degree `D`. -/
theorem det_formMatrix {D : ℕ} [Fintype (Mon (r + 1) D)] [DecidableEq (Mon (r + 1) D)]
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) K) :
    (formMatrix B D).det = B.det ^ ∑ β : Mon (r + 1) D, β.1 0 := by
  refine Matrix.diagonal_transvection_induction
    (fun B => (formMatrix B D).det = B.det ^ ∑ β : Mon (r + 1) D, β.1 0) B ?_ ?_ ?_
  · intro d _
    rw [formMatrix_diagonal, Matrix.det_diagonal, Matrix.det_diagonal, Finset.prod_comm,
      ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by
      rw [Finset.prod_pow_eq_pow_sum, sum_mon_apply D i 0]
  · intro t
    rw [det_formMatrix_transvection, t.det, one_pow]
  · intro A B hA hB
    rw [formMatrix_mul, Matrix.det_mul, Matrix.det_mul, hA, hB, mul_pow]

/-! ### The space of all forms as a column space -/

/-- The monomial in `m` variables that arises from a monomial in `r` variables by renaming the
variables along `f`. -/
def Mon.push (f : Fin r → Fin m) {D : ℕ} (γ : Mon r D) : Mon m D :=
  ⟨fun i => ∑ k with f k = i, γ.1 k, (Finset.sum_fiberwise _ _ _).trans γ.2⟩

/-- The monomials in `r` of the linear forms are monomials in all of them. -/
theorem monForm_push (Y : Matrix (Fin m) (Fin r) K) (f : Fin r → Fin m) {D : ℕ} (γ : Mon r D) :
    monForm Y (γ.push f) = monForm (Y.submatrix f id) γ := by
  rw [monForm, monForm, ← Finset.prod_fiberwise _ f]
  refine Finset.prod_congr rfl fun i _ => ?_
  change linForm Y i ^ (∑ k with f k = i, γ.1 k) = _
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [← (Finset.mem_filter.1 hk).2]
  rfl

/-- The rows of the matrix of the coefficients that belong to `r` rows of `Y`. -/
theorem formMatrix_push (Y : Matrix (Fin m) (Fin r) K) (f : Fin r → Fin m) (D : ℕ) :
    (formMatrix Y D).submatrix (Mon.push f) id = formMatrix (Y.submatrix f id) D := by
  ext γ β
  simp only [formMatrix, Matrix.submatrix_apply, Matrix.of_apply, monForm_push, id]

/-- The space `N_D(0)` is the column space of the matrix of the coefficients. -/
theorem annSpace_bot (Y : Matrix (Fin m) (Fin r) K) {D n : ℕ} (σ : Fin n ≃ Mon r D) :
    annSpace Y ⊥ D = Submodule.span K (Set.range ((formMatrix Y D).submatrix id σ).col) := by
  classical
  have := Fintype.ofFinite (Mon r D)
  have h0 : (⊥ : Ideal (MvPolynomial (Fin r) K)).restrictScalars K ⊓
      homogeneousSubmodule (Fin r) K D = ⊥ := by
    rw [Submodule.restrictScalars_bot, bot_inf_eq]
  rw [annSpace, h0, Submodule.dualAnnihilator_bot, Submodule.map_top]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨n, rfl⟩
    have h1 : evalMon Y D n = ∑ j, n (monomial (monExp (σ j)) 1) •
        ((formMatrix Y D).submatrix id σ).col j := by
      funext α
      change n (monForm Y α) = _
      conv_lhs => rw [eq_sum_monomial (monForm_isHomogeneous Y α)]
      rw [map_sum, ← Equiv.sum_comp σ, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      simp [formMatrix, Matrix.col, mul_comm]
    rw [h1]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  · rintro _ ⟨j, rfl⟩
    exact ⟨lcoeff K (monExp (σ j)), rfl⟩

/-! ### The rule of Cramer -/

/-- The entries of `U B⁻¹`, for `r` rows `B` of `U`, are quotients of minors of `U`. (The files on
number fields, which the files of this folder do not use, contain the same statement.) -/
theorem mul_inv_submatrix_apply (U : Matrix (Fin m) (Fin r) K) (g : Fin r → Fin m) (i : Fin m)
    (j : Fin r) :
    (U * (U.submatrix g id)⁻¹) i j = minors U (Function.update g j i) / minors U g := by
  have h : (U.submatrix g id).updateRow j (U i) = U.submatrix (Function.update g j i) id := by
    ext a b
    by_cases ha : a = j
    · subst ha
      simp
    · simp [Matrix.updateRow_apply, ha]
  have h1 : (U * (U.submatrix g id).adjugate) i j = minors U (Function.update g j i) := by
    rw [minors, ← h, ← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
      ← Matrix.adjugate_transpose]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, h1, Ring.inverse_eq_inv', smul_eq_mul,
    div_eq_inv_mul]
  rfl

/-! ### Local norms of products of linear forms -/

section Local

variable {H : GVFHeight e K} (R : H.Repr) (v : R.Ω)

/-- The local norm of a power. -/
theorem polyNorm_pow_le {σ : Type*} (P : MvPolynomial σ K) {c : ℝ}
    (h : polyNorm (R.abv v) P ≤ c) (n : ℕ) : polyNorm (R.abv v) (P ^ n) ≤ c ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← C_1, polyNorm_C, map_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polyNorm_mul_le R v _ _).trans
      (mul_le_mul ih h (polyNorm_nonneg _ _) ((polyNorm_nonneg _ _).trans ih))

/-- The local norm of a linear form is the norm of the row of the matrix. -/
theorem polyNorm_linForm (a : AbsoluteValue K ℝ) (A : Matrix (Fin m) (Fin r) K) (i : Fin m) :
    polyNorm a (linForm A i) = locNorm a (A i) := by
  classical
  have h1 (s : Fin r →₀ ℕ) : (linForm A i).coeff s =
      ∑ k, if s = Finsupp.single k 1 then A i k else 0 := by
    rw [linForm, coeff_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero]
  rw [← locNorm_coeff a (linForm A i) (fun j => Finsupp.single j 1)
    (fun j k h => Finsupp.single_left_injective one_ne_zero h)]
  · congr 1
    funext j
    rw [h1, Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · exact fun k _ hk => ite_eq_right fun h =>
        hk (Finsupp.single_left_injective one_ne_zero h.symm)
    · exact fun h => absurd (Finset.mem_univ j) h
  · intro s hs
    by_contra hn
    refine (mem_support_iff.1 hs) ?_
    rw [h1]
    exact Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hn ⟨k, h.symm⟩

/-- The local norm of a monomial of degree `D` in linear forms of norm at most `c`. -/
theorem polyNorm_monForm_le (A : Matrix (Fin m) (Fin r) K) {c : ℝ}
    (h : ∀ i, locNorm (R.abv v) (A i) ≤ c) {D : ℕ} (α : Mon m D) :
    polyNorm (R.abv v) (monForm A α) ≤ c ^ D := by
  have h1 (S : Finset (Fin m)) : polyNorm (R.abv v) (∏ i ∈ S, linForm A i ^ α.1 i) ≤
      c ^ ∑ i ∈ S, α.1 i := by
    classical
    induction S using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, pow_zero, ← C_1, polyNorm_C, map_one]
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
      have h2 := polyNorm_pow_le R v (linForm A i) ((polyNorm_linForm _ A i).trans_le (h i))
        (α.1 i)
      exact (polyNorm_mul_le R v _ _).trans
        (mul_le_mul h2 ih (polyNorm_nonneg _ _) ((polyNorm_nonneg _ _).trans h2))
  have h2 := h1 Finset.univ
  rwa [α.2] at h2

/-- The local norm of a row of the matrix of the coefficients. -/
theorem locNorm_formMatrix (a : AbsoluteValue K ℝ) (A : Matrix (Fin m) (Fin r) K) {D n : ℕ}
    (σ : Fin n ≃ Mon r D) (α : Mon m D) :
    locNorm a (fun j => formMatrix A D α (σ j)) = polyNorm a (monForm A α) := by
  refine locNorm_coeff a (monForm A α) (fun j => monExp (σ j))
    (fun j k h => σ.injective (monExp_injective h)) fun s hs => ?_
  have h1 : ∑ i, s i = D := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact monForm_isHomogeneous A α (mem_support_iff.1 hs)
  refine ⟨σ.symm ⟨s, h1⟩, ?_⟩
  change monExp (σ (σ.symm ⟨s, h1⟩)) = s
  rw [Equiv.apply_symm_apply]
  ext i; rfl

/-- The constant of a place: the number of the variables at an Archimedean place, `1` at the
others. -/
noncomputable def placeConst (a : AbsoluteValue K ℝ) (r : ℕ) : ℝ :=
  open Classical in if 1 < a 2 then r else 1

/-- The norm of a row with entries of absolute value at most `1`. -/
theorem locNorm_le_placeConst (a : AbsoluteValue K ℝ) (x : Fin (r + 1) → K)
    (h : ∀ j, a (x j) ≤ 1) : locNorm a x ≤ placeConst a (r + 1) := by
  rw [locNorm, placeConst]
  split_ifs
  · exact (Finset.sum_le_sum fun j _ => h j).trans (by simp)
  · exact ciSup_le h

/-- The minors of the matrix of the coefficients at one place. -/
theorem abv_minors_formMatrix_le {Y : Matrix (Fin m) (Fin (r + 1)) K} (hY : minors Y ≠ 0)
    {D n : ℕ} (σ : Fin n ≃ Mon (r + 1) D) [Fintype (Mon (r + 1) D)] (g : Fin n → Mon m D) :
    R.abv v (minors ((formMatrix Y D).submatrix id σ) g) ≤
      placeConst (R.abv v) (r + 1) ^ (n * D) *
        (⨆ f, R.abv v (minors Y f)) ^ ∑ β : Mon (r + 1) D, β.1 0 := by
  classical
  obtain ⟨f0, hf0⟩ := Function.ne_iff.1 hY
  have : Nonempty (Fin (r + 1) → Fin m) := ⟨f0⟩
  obtain ⟨f, hf⟩ := Finite.exists_max fun f => R.abv v (minors Y f)
  have hd : minors Y f ≠ 0 := (R.abv v).pos_iff.1 (((R.abv v).pos hf0).trans_le (hf f0))
  have hsup : R.abv v (minors Y f) ≤ ⨆ f, R.abv v (minors Y f) :=
    le_ciSup (f := fun f => R.abv v (minors Y f)) (Set.finite_range _).bddAbove f
  set B := Y.submatrix f id with hB
  set N := Y * B⁻¹ with hN
  have hYN : Y = N * B := by
    rw [hN, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), Matrix.mul_one]
  have hN1 (i : Fin m) : locNorm (R.abv v) (N i) ≤ placeConst (R.abv v) (r + 1) := by
    refine locNorm_le_placeConst _ _ fun j => ?_
    rw [hN, hB, mul_inv_submatrix_apply, map_div₀]
    exact div_le_one_of_le₀ (hf _) ((R.abv v).nonneg _)
  have h1 : ((formMatrix Y D).submatrix id σ).submatrix g id =
      (formMatrix N D).submatrix g σ * (formMatrix B D).submatrix σ σ := by
    rw [Matrix.submatrix_mul_equiv, ← formMatrix_mul, ← hYN]
    rfl
  rw [minors, h1, Matrix.det_mul, Matrix.det_submatrix_equiv_self, det_formMatrix, map_mul,
    map_pow]
  refine mul_le_mul ?_ (pow_le_pow_left₀ ((R.abv v).nonneg _) hsup _) (by positivity) ?_
  · refine (abv_det_le R v _).trans ?_
    rw [mul_comm, pow_mul, ← Fin.prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => locNorm_nonneg (ι := Fin n) (R.abv v) _) fun i _ => ?_
    change locNorm (R.abv v) (fun j => formMatrix N D (g i) (σ j)) ≤ _
    rw [locNorm_formMatrix]
    exact polyNorm_monForm_le R v N hN1 (g i)
  · refine pow_nonneg ?_ _
    rw [placeConst]
    split_ifs <;> positivity

end Local

/-! ### The height -/

open PlaneLift in
/-- Proposition 4 for a positive number of variables, in terms of the matrix of the
coefficients. -/
theorem plucker_formMatrix_le {H : GVFHeight e K} (R : H.Repr)
    {Y : Matrix (Fin m) (Fin (r + 1)) K} (hY : minors Y ≠ 0) {D n : ℕ}
    (σ : Fin n ≃ Mon (r + 1) D) [Fintype (Mon (r + 1) D)]
    (hΓ : minors ((formMatrix Y D).submatrix id σ) ≠ 0) :
    H.plucker ((formMatrix Y D).submatrix id σ) ≤
      (∑ β : Mon (r + 1) D, β.1 0 : ℕ) * H.plucker Y +
        ((n * D : ℕ) : ℝ) * Real.log (r + 1 : ℕ) * H.rho := by
  set κ := ∑ β : Mon (r + 1) D, β.1 0
  obtain ⟨hi1, he1⟩ := R.height_eq hΓ
  obtain ⟨hi2, he2⟩ := R.height_eq hY
  have hi3 : Integrable
      (R.arch.indicator fun _ => ((n * D : ℕ) : ℝ) * Real.log (r + 1 : ℕ)) R.ν :=
    (integrable_indicator_iff R.measurableSet_arch).2
      (integrableOn_const R.measure_arch_lt_top.ne)
  have h3 : ((n * D : ℕ) : ℝ) * Real.log (r + 1 : ℕ) * H.rho =
      ∫ v, R.arch.indicator (fun _ => ((n * D : ℕ) : ℝ) * Real.log (r + 1 : ℕ)) v ∂R.ν := by
    rw [integral_indicator_const _ R.measurableSet_arch, smul_eq_mul, R.measureReal_arch, mul_comm]
  rw [GVFHeight.plucker, GVFHeight.plucker, he1, he2, h3, ← integral_const_mul,
    ← integral_add (hi2.const_mul _) hi3]
  refine integral_mono hi1 ((hi2.const_mul _).add hi3) fun v => ?_
  have hS : 0 < supNorm (R.abv v) (minors Y) := supNorm_pos _ hY
  have hS' : 0 < supNorm (R.abv v) (minors ((formMatrix Y D).submatrix id σ)) :=
    supNorm_pos _ hΓ
  obtain ⟨g0, -⟩ := Function.ne_iff.1 hΓ
  have : Nonempty (Fin n → Mon m D) := ⟨g0⟩
  have hb : supNorm (R.abv v) (minors ((formMatrix Y D).submatrix id σ)) ≤
      placeConst (R.abv v) (r + 1) ^ (n * D) * supNorm (R.abv v) (minors Y) ^ κ :=
    ciSup_le fun g => abv_minors_formMatrix_le R v hY σ g
  have hc : Real.log (placeConst (R.abv v) (r + 1)) =
      R.arch.indicator (fun _ => Real.log (r + 1 : ℕ)) v := by
    by_cases hv : v ∈ R.arch
    · rw [Set.indicator_of_mem hv, placeConst, ite_eq_left (show 1 < R.abv v 2 from hv)]
    · rw [Set.indicator_of_notMem hv, placeConst, ite_eq_right (show ¬1 < R.abv v 2 from hv),
        Real.log_one]
  have hc0 : 0 < placeConst (R.abv v) (r + 1) := by
    rw [placeConst]
    split_ifs <;> positivity
  calc Real.log (supNorm (R.abv v) (minors ((formMatrix Y D).submatrix id σ)))
      ≤ Real.log (placeConst (R.abv v) (r + 1) ^ (n * D) * supNorm (R.abv v) (minors Y) ^ κ) :=
        Real.log_le_log hS' hb
    _ = (κ : ℝ) * Real.log (supNorm (R.abv v) (minors Y)) +
        R.arch.indicator (fun _ => ((n * D : ℕ) : ℝ) * Real.log (r + 1 : ℕ)) v := by
      rw [Real.log_mul (pow_ne_zero _ hc0.ne') (pow_ne_zero _ hS.ne'), Real.log_pow, Real.log_pow,
        hc, add_comm]
      congr 1
      by_cases hv : v ∈ R.arch
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]

/-- **Proposition 4.** `a_0(D) ≤ κ_D (plucker Y + ρ r log r)` with `κ_D = D * dim S_D / r`. -/
theorem annHeight_bot_le [Countable K] (H : GVFHeight e K) {Y : Matrix (Fin m) (Fin r) K}
    (hY : LinearIndependent K Y.col) (D : ℕ) :
    annHeight H Y ⊥ D ≤
      (D * Nat.card (Mon r D) / r : ℝ) * (H.plucker Y + H.rho * r * Real.log r) := by
  classical
  obtain ⟨R⟩ := H.nonempty_repr
  have := Fintype.ofFinite (Mon r D)
  let σ : Fin (Nat.card (Mon r D)) ≃ Mon r D := (Finite.equivFin _).symm
  have hsp := annSpace_bot Y σ
  cases r with
  | zero =>
    have h0 : annHeight H Y ⊥ D = 0 := by
      rcases Nat.eq_zero_or_pos D with rfl | hD
      · have : Subsingleton (Mon m 0) := ⟨fun α β => Subtype.ext (funext fun i => by
          rw [Finset.sum_eq_zero_iff.1 α.2 i (Finset.mem_univ i),
            Finset.sum_eq_zero_iff.1 β.2 i (Finset.mem_univ i)])⟩
        have h := GVFHeight.minors_ne_zero
          (GVFHeight.linearIndependent_col_finBasis
            (annSpace Y (⊥ : Ideal (MvPolynomial (Fin 0) K)) 0))
        obtain ⟨f, hf⟩ := Function.ne_iff.1 h
        let : Unique
            (Fin (Module.finrank K (annSpace Y (⊥ : Ideal (MvPolynomial (Fin 0) K)) 0)) →
              Mon m 0) := ⟨⟨f⟩, fun _ => Subsingleton.elim _ _⟩
        exact H.height_of_unique hf
      · have : IsEmpty (Mon 0 D) := ⟨fun α => hD.ne' (by simpa using α.2.symm)⟩
        have : IsEmpty (Fin (Nat.card (Mon 0 D))) := σ.isEmpty
        rw [annHeight, hsp, Set.range_eq_empty, Submodule.span_empty]
        exact H.subHeight_bot
    rw [h0]
    simp
  | succ r =>
    have hm := GVFHeight.minors_ne_zero hY
    obtain ⟨f, hf⟩ := Function.ne_iff.1 hm
    have hΓ : minors ((formMatrix Y D).submatrix id σ) ≠ 0 := by
      refine Function.ne_iff.2 ⟨fun j => (σ j).push f, ?_⟩
      have h1 : ((formMatrix Y D).submatrix id σ).submatrix (fun j => (σ j).push f) id =
          (formMatrix (Y.submatrix f id) D).submatrix σ σ := by
        rw [← formMatrix_push]
        rfl
      rw [minors, h1, Matrix.det_submatrix_equiv_self, det_formMatrix]
      exact pow_ne_zero _ hf
    rw [annHeight, hsp, H.subHeight_eq_plucker _ (linearIndependent_col_of_minors_ne_zero hΓ)]
    refine (plucker_formMatrix_le R hm σ hΓ).trans (le_of_eq ?_)
    have hκ := card_mul_sum_mon D (0 : Fin (r + 1))
    rw [← Nat.card_eq_fintype_card] at hκ
    have hκ' : ((∑ β : Mon (r + 1) D, β.1 0 : ℕ) : ℝ) =
        D * Nat.card (Mon (r + 1) D) / (r + 1 : ℕ) := by
      rw [eq_div_iff (by positivity), mul_comm]
      exact_mod_cast hκ
    rw [hκ']
    push_cast
    field_simp

end P0102.BigLift
