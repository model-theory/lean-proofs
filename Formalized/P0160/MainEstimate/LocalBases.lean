module

public import Formalized.P0160.MainEstimate.ArchFactor
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Adapted bases at Archimedean and at other places

Let `v` be an absolute value of a field. `P0160.HasLocalBases v` says that two kinds of bases exist,
which are integral and have a determinant of absolute value `1`:

* for every matrix `Y` with `r` independent columns a basis such that the product of the largest
  absolute values of the columns of `Y * μ` is at most the absolute value of a minor;
* for every matrix `B` with `d` rows a basis such that at most `d` columns of `B * V` are not `0`.

If `v` is not Archimedean, this is proved by pivoting (`P0160.hasLocalBases_of_isNonarchimedean`).
For the usual absolute value of `ℂ` (`P0160.hasLocalBases_complex`) the spectral theorem is used,
and the bounds contain factors that are powers of `r`.
-/

@[expose] public section

open Matrix

namespace P0160

variable {𝕜 : Type*} [Field 𝕜] {v : AbsoluteValue 𝕜 ℝ}

/-- The existence of adapted bases, see the explanation at the head of the file. -/
structure HasLocalBases (v : AbsoluteValue 𝕜 ℝ) : Prop where
  adapted : ∀ (m r : ℕ) (Y : Matrix (Fin m) (Fin r) 𝕜),
    (∃ g : Fin r → Fin m, (Y.submatrix g id).det ≠ 0) →
      ∃ (μ μ' : Matrix (Fin r) (Fin r) 𝕜) (d : Fin r → ℝ) (f : Fin r → Fin m), μ * μ' = 1 ∧
        IntMat v μ ∧ IntMat v μ' ∧ v μ.det = 1 ∧ (∀ j, 0 < d j) ∧
          (∀ s j, v ((Y * μ) s j) ≤ d j) ∧
            (∀ M, (∀ s i, v (Y s i) ≤ M) → ∀ j, d j ≤ archFactor v (r ^ 3) * M) ∧
              ∏ j, d j ≤ archFactor v (r ^ r) * v (Y.submatrix f id).det
  echelon : ∀ (d R : ℕ) (B : Matrix (Fin d) (Fin R) 𝕜),
    ∃ (V : Matrix (Fin R) (Fin R) 𝕜) (T : Finset (Fin R)), IntMat v V ∧ v V.det = 1 ∧
      T.card ≤ d ∧ ∀ i, ∀ j ∉ T, (B * V) i j = 0

/-- If a minor of `Y` is not `0`, then no column of `Y * μ` is `0`, for an invertible matrix
`μ`. -/
theorem exists_ne_zero_of_minor {m r : ℕ} {Y : Matrix (Fin m) (Fin r) 𝕜} {g : Fin r → Fin m}
    (hg : (Y.submatrix g id).det ≠ 0) {μ : Matrix (Fin r) (Fin r) 𝕜} (hμ : μ.det ≠ 0) (j : Fin r) :
    ∃ s, (Y * μ) s j ≠ 0 := by
  by_contra! h
  have h1 : (Y.submatrix g id * μ).det = 0 := det_eq_zero_of_column_eq_zero j fun i => by
    simpa [Matrix.mul_apply] using h (g i)
  rw [det_mul] at h1
  exact mul_ne_zero hg hμ h1

theorem hasLocalBases_of_isNonarchimedean (hv : IsNonarchimedean v) : HasLocalBases v where
  adapted m r Y hY := by
    obtain ⟨g, hg⟩ := hY
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : IsEmpty (Fin r) := ⟨fun i => (g i).elim0⟩
      exact ⟨1, 1, fun _ => 0, g, by simp, intMat_one, intMat_one, by simp, fun j => isEmptyElim j,
        fun s => s.elim0, fun _ _ j => isEmptyElim j, by
          rw [det_isEmpty, map_one, mul_one, Finset.univ_eq_empty, Finset.prod_empty,
            archFactor_of_isNonarchimedean hv]⟩
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      obtain ⟨μ, μ', f, h1, h2, h3, h4, h5⟩ := exists_pivot hv r Y
      have hdet : v μ.det = 1 := h2.det_eq_one hv h3 h1
      have hdet0 : μ.det ≠ 0 := fun h => by simp [h] at hdet
      refine ⟨μ, μ', fun j => v ((Y * μ) (f j) j), f, h1, h2, h3, hdet, fun j => ?_, h4,
        fun M hM j => ?_, le_of_eq ?_⟩
      · obtain ⟨s, hs⟩ := exists_ne_zero_of_minor hg hdet0 j
        exact (v.pos hs).trans_le (h4 s j)
      · have hM0 : 0 ≤ M := (v.nonneg _).trans (hM (f j) j)
        rw [archFactor_of_isNonarchimedean hv, one_mul]
        beta_reduce
        rw [Matrix.mul_apply]
        refine sum_le_of_isNonarchimedean hv _ hM0 fun k _ => ?_
        rw [map_mul]
        exact (mul_le_mul (hM _ _) (h2 _ _) (v.nonneg _) hM0).trans_eq (mul_one M)
      · have h6 : ((Y * μ).submatrix f id).det = ∏ j, (Y * μ) (f j) j :=
          det_of_isLowerTriangular _ fun i j hij => h5 i j hij
        have h7 : (Y * μ).submatrix f id = Y.submatrix f id * μ := by
          ext i j
          simp [Matrix.mul_apply]
        rw [archFactor_of_isNonarchimedean hv, one_mul, ← map_prod, ← h6, h7, det_mul, map_mul,
          hdet, mul_one]
  echelon d R B := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨1, ∅, intMat_one, by simp, by simp, fun i => i.elim0⟩
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      obtain ⟨V, V', f, h1, h2, h3, h4, h5⟩ := exists_pivot hv R B
      classical
      refine ⟨V, Finset.univ.filter fun j => (B * V) (f j) j ≠ 0, h2, h2.det_eq_one hv h3 h1, ?_,
        fun i j hj => ?_⟩
      · refine (Finset.card_le_card_of_injOn f (fun j _ => Finset.mem_univ _) ?_).trans_eq
          (Finset.card_fin d)
        intro i hi j hj hij
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
        rcases lt_trichotomy i j with h | h | h
        · exact absurd (hij ▸ h5 i j h) hj
        · exact h
        · exact absurd (hij ▸ h5 j i h) hi
      · have h6 : (B * V) (f j) j = 0 := by simpa using hj
        have h7 := h4 i j
        rw [h6, map_zero] at h7
        exact v.eq_zero.1 (le_antisymm h7 (v.nonneg _))

/-! ### The complex numbers -/

/-- The usual absolute value of the complex numbers. -/
noncomputable def absC : AbsoluteValue ℂ ℝ where
  toFun := norm
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' _ := norm_eq_zero
  add_le' := norm_add_le

theorem absC_apply (z : ℂ) : absC z = ‖z‖ := rfl

theorem archFactor_absC (N : ℕ) : archFactor absC N = N := by
  refine archFactor_of_archimedean (fun h => ?_) N
  have h1 := h 1 1
  simp only [absC_apply, norm_one, max_self, one_add_one_eq_two, Complex.norm_ofNat] at h1
  norm_num at h1

theorem star_mul_self (z : ℂ) : star z * z = (‖z‖ : ℂ) ^ 2 := by
  rw [mul_comm]
  exact Complex.mul_conj' z

open scoped ComplexOrder in
/-- **Singular values.** For every complex matrix `A` there is a unitary matrix `U` such that the
columns of `A * U` are orthogonal to each other. -/
theorem exists_unitary {m : Type*} [Fintype m] {r : ℕ} (A : Matrix m (Fin r) ℂ) :
    ∃ (U : Matrix (Fin r) (Fin r) ℂ) (l : Fin r → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ j, ∑ i, ‖(A * U) i j‖ ^ 2 = l j) ∧ ∏ j, (l j : ℂ) = (Aᴴ * A).det ∧
        (Finset.univ.filter fun j => l j ≠ 0).card ≤ Fintype.card m := by
  have hA := isHermitian_conjTranspose_mul_self A
  set U : Matrix (Fin r) (Fin r) ℂ := hA.eigenvectorUnitary.1 with hU
  have h1 : Uᴴ * U = 1 := (Unitary.mem_iff.1 hA.eigenvectorUnitary.2).1
  have h2 : U * Uᴴ = 1 := (Unitary.mem_iff.1 hA.eigenvectorUnitary.2).2
  refine ⟨U, hA.eigenvalues, h1, h2, fun j => ?_, hA.det_eq_prod_eigenvalues.symm, ?_⟩
  · have h3 := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h3
    have h4 : (A * U)ᴴ * (A * U) = diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      rw [← h3, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      rfl
    have h5 := congrFun (congrFun h4 j) j
    rw [Matrix.mul_apply, diagonal_apply_eq] at h5
    have h6 : ((∑ i, ‖(A * U) i j‖ ^ 2 : ℝ) : ℂ) = (hA.eigenvalues j : ℂ) := by
      refine Eq.trans ?_ h5
      push_cast
      exact Finset.sum_congr rfl fun i _ => (star_mul_self _).symm
    exact_mod_cast h6
  · have h3 := hA.rank_eq_card_non_zero_eigs
    rw [rank_conjTranspose_mul_self] at h3
    rw [← Fintype.card_subtype, ← h3]
    exact rank_le_card_height A

theorem intMat_of_unitary {r : ℕ} {U : Matrix (Fin r) (Fin r) ℂ} (h : U * Uᴴ = 1) :
    IntMat absC U := fun i j => by
  have h1 := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, one_apply_eq] at h1
  have h2 : ((∑ k, ‖U i k‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    push_cast
    refine Eq.trans ?_ h1
    exact Finset.sum_congr rfl fun k _ =>
      ((mul_comm _ _).trans (star_mul_self (U i k))).symm
  have h3 : ∑ k, ‖U i k‖ ^ 2 = 1 := by exact_mod_cast h2
  have h4 : ‖U i j‖ ^ 2 ≤ 1 := h3 ▸ Finset.single_le_sum (f := fun k => ‖U i k‖ ^ 2)
    (fun k _ => by positivity) (Finset.mem_univ j)
  rw [absC_apply]
  nlinarith [norm_nonneg (U i j)]

theorem norm_det_of_unitary {r : ℕ} {U : Matrix (Fin r) (Fin r) ℂ} (h : U * Uᴴ = 1) :
    ‖U.det‖ = 1 := by
  have h1 := congrArg (fun M => ‖M.det‖) h
  simp only [det_mul, det_conjTranspose, norm_mul, norm_star, det_one, norm_one] at h1
  nlinarith [norm_nonneg U.det]

/-- **Adapted bases over the complex numbers.** -/
theorem hasLocalBases_complex : HasLocalBases absC where
  adapted m r Y hY := by
    classical
    obtain ⟨g, hg⟩ := hY
    -- a minor of maximal absolute value
    obtain ⟨f, -, hf⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r → Fin m))
      (fun f => ‖(Y.submatrix f id).det‖) ⟨g, Finset.mem_univ _⟩
    replace hf (f') : ‖(Y.submatrix f' id).det‖ ≤ ‖(Y.submatrix f id).det‖ :=
      hf f' (Finset.mem_univ _)
    set A := Y.submatrix f id with hAdef
    have hA0 : 0 < ‖A.det‖ := (norm_pos_iff.2 hg).trans_le (hf g)
    have hA : IsUnit A.det := (norm_pos_iff.1 hA0).isUnit
    obtain ⟨U, l, h1, h2, h3, h4, -⟩ := exists_unitary A
    have hl (j) : 0 ≤ l j := h3 j ▸ Finset.sum_nonneg fun i _ => by positivity
    have hU : U.det ≠ 0 := fun h => by simpa [h] using norm_det_of_unitary h2
    have hl' (j) : 0 < l j := by
      obtain ⟨s, hs⟩ := exists_ne_zero_of_minor (Y := A) (g := id) (by simpa using hA.ne_zero) hU j
      rw [← h3 j]
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨s, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hs) 2⟩
    have hr (j : Fin r) : (0 : ℝ) < r := by exact_mod_cast j.pos
    have hY (s j) : ‖(Y * U) s j‖ ≤ r * Real.sqrt (l j) := by
      have h5 : Y * U = Y * A⁻¹ * (A * U) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹, nonsing_inv_mul _ hA, Matrix.one_mul]
      have h6 (k) : ‖(Y * A⁻¹) s k‖ ≤ 1 := by
        have h7 : (Y * A⁻¹) s k * A.det = (Y.submatrix (Function.update f k s) id).det := by
          refine (vecMul_inv_mul_det hA (Y s) k).trans (congrArg det ?_)
          ext i j
          by_cases hi : i = k
          · subst hi
            simp
          · simp [hi, hAdef]
        have h8 := hf (Function.update f k s)
        rw [← h7, norm_mul] at h8
        exact (mul_le_iff_le_one_left hA0).1 h8
      rw [h5, Matrix.mul_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.sqrt (l j))
        fun k _ => ?_).trans_eq (by simp))
      rw [norm_mul]
      have h8 : ‖(A * U) k j‖ ≤ Real.sqrt (l j) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [← h3 j]
        exact Finset.single_le_sum (f := fun k => ‖(A * U) k j‖ ^ 2) (fun k _ => by positivity)
          (Finset.mem_univ k)
      exact (mul_le_mul (h6 k) h8 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    refine ⟨U, Uᴴ, fun j => r * Real.sqrt (l j), f, h2, intMat_of_unitary h2,
      intMat_of_unitary (by rw [conjTranspose_conjTranspose]; exact h1), norm_det_of_unitary h2,
      fun j => mul_pos (hr j) (Real.sqrt_pos.2 (hl' j)), hY, fun M hM j => ?_, le_of_eq ?_⟩
    · have hM0 : 0 ≤ M := (absC.nonneg _).trans (hM (f j) j)
      have h5 (i) : ‖(A * U) i j‖ ≤ r * M := by
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun k _ => ?_).trans_eq
          (by simp))
        rw [norm_mul]
        exact (mul_le_mul (hM _ _) (intMat_of_unitary h2 _ _) (absC.nonneg _) hM0).trans_eq
          (mul_one M)
      have h6 : Real.sqrt (l j) ≤ r ^ 2 * M := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [← h3 j]
        have h7 : ∑ i, ‖(A * U) i j‖ ^ 2 ≤ r * (r * M) ^ 2 :=
          (Finset.sum_le_card_nsmul _ _ ((r * M) ^ 2) fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (h5 i) 2).trans_eq (by simp)
        have h8 : (1 : ℝ) ≤ r := by exact_mod_cast j.pos
        nlinarith [sq_nonneg (r * M), mul_nonneg (sq_nonneg (r * M)) (hr j).le]
      rw [archFactor_absC]
      push_cast
      calc (r : ℝ) * Real.sqrt (l j) ≤ r * (r ^ 2 * M) :=
            mul_le_mul_of_nonneg_left h6 (hr j).le
        _ = _ := by ring
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        absC_apply, archFactor_absC]
      push_cast
      congr 1
      have h5 : ((∏ j, l j : ℝ) : ℂ) = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        rw [h4, det_mul, det_conjTranspose]
        exact star_mul_self _
      have h6 : ∏ j, l j = ‖A.det‖ ^ 2 := by exact_mod_cast h5
      rw [← Real.sqrt_prod _ fun j _ => hl j, h6, Real.sqrt_sq (norm_nonneg _)]
  echelon d R B := by
    obtain ⟨U, l, h1, h2, h3, -, h5⟩ := exists_unitary B
    classical
    refine ⟨U, Finset.univ.filter fun j => l j ≠ 0, intMat_of_unitary h2, norm_det_of_unitary h2,
      h5.trans_eq (Fintype.card_fin d), fun i j hj => ?_⟩
    have h6 : l j = 0 := by simpa using hj
    have h7 := h3 j
    rw [h6, Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity] at h7
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h7 i (Finset.mem_univ i)))

end P0160
