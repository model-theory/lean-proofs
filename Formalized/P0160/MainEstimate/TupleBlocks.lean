module

public import Formalized.P0160.MainEstimate.SmallVectorsTransport

/-!
# The direct sum of matrices multiplied by tuples

For every block `i`, multiply each row of the same matrix `Y` by every entry of a tuple `w i`.
The resulting matrix is the one used in `P0160.exists_frame`. We bound its maximal minors by a
product, and its norm on a tensor product from below by the contribution of any word of blocks.
-/

@[expose] public section

open Matrix

namespace P0160

variable {L : Type*} [Field L] {ι κ α τ : Type*} [DecidableEq τ]

/-- The direct sum, over `i`, of the products of the tuple `w i` with `Y`. -/
def tupleBlocks (w : τ → α → L) (Y : Matrix ι κ L) : Matrix (τ × α × ι) (τ × κ) L :=
  Matrix.of fun x y => if x.1 = y.1 then w x.1 x.2.1 * Y x.2.2 y.2 else 0

variable [Fintype τ] [Fintype κ]

section Minor

variable [DecidableEq κ] {Y : Matrix ι κ L} {w : τ → α → L}

/-- A minor whose rows already belong to the matching blocks. -/
theorem det_tupleBlocks (f : τ × κ → τ × α × ι) (hf : ∀ i, (f i).1 = i.1) :
    ((tupleBlocks w Y).submatrix f id).det =
      ∏ i, (∏ j, w i (f (i, j)).2.1) * (Y.submatrix (fun j => (f (i, j)).2.2) id).det := by
  let M (i : τ) : Matrix κ κ L :=
    Matrix.of fun j k => w i (f (i, j)).2.1 * Y (f (i, j)).2.2 k
  let e := Equiv.prodComm κ τ
  have h : ((tupleBlocks w Y).submatrix f id).submatrix e e = blockDiagonal M := by
    ext ⟨j, i⟩ ⟨l, k⟩
    simp [e, tupleBlocks, hf, blockDiagonal_apply, M]
  rw [← det_submatrix_equiv_self e, h, det_blockDiagonal]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← det_mul_column]
  rfl

/-- When the original matrix has independent columns, so does the direct sum. -/
theorem exists_minor_tupleBlocks (hY : ∃ f, (Y.submatrix f id).det ≠ 0) (hw : ∀ i, w i ≠ 0) :
    ∃ f, ((tupleBlocks w Y).submatrix f id).det ≠ 0 := by
  obtain ⟨f, hf⟩ := hY
  choose q hq using fun i => Function.ne_iff.1 (hw i)
  refine ⟨fun x => (x.1, q x.1, f x.2), ?_⟩
  rw [det_tupleBlocks (fun x => (x.1, q x.1, f x.2)) (fun _ => rfl)]
  exact Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => hq i) hf

/-- In any nonzero minor, a permutation matches the rows to the column blocks. -/
theorem exists_perm_tupleBlocks {f : τ × κ → τ × α × ι}
    (hf : ((tupleBlocks w Y).submatrix f id).det ≠ 0) :
    ∃ σ : Equiv.Perm (τ × κ), ∀ i, (f (σ i)).1 = i.1 := by
  rw [det_apply'] at hf
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  refine ⟨σ, fun i => ?_⟩
  by_contra h
  have h0 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hσ) i (Finset.mem_univ i)
  simp [tupleBlocks, h] at h0

variable [Finite ι] [Finite α]

/-- An upper bound for the maximal minors of the direct sum. -/
theorem wminor_tupleBlocks_le (v : AbsoluteValue L ℝ) (w : τ → α → L) (Y : Matrix ι κ L) :
    wminor v (tupleBlocks w Y) (fun _ _ => 0) ≤
      ∏ i, (⨆ q, v (w i q)) ^ Fintype.card κ * wminor v Y (fun _ _ => 0) := by
  have h0 : 0 ≤ ∏ i, (⨆ q, v (w i q)) ^ Fintype.card κ * wminor v Y (fun _ _ => 0) :=
    Finset.prod_nonneg fun _ _ => mul_nonneg
      (pow_nonneg (Real.iSup_nonneg fun _ => v.nonneg _) _) (wminor_nonneg v _ _)
  refine Real.iSup_le (fun f => ?_) h0
  simp only [Finset.sum_const_zero, Real.exp_zero, mul_one]
  by_cases hf : ((tupleBlocks w Y).submatrix f id).det = 0
  · rwa [hf, map_zero]
  obtain ⟨σ, hσ⟩ := exists_perm_tupleBlocks hf
  have h1 : v ((tupleBlocks w Y).submatrix f id).det =
      v ((tupleBlocks w Y).submatrix (f ∘ σ) id).det := by
    change _ = v (((tupleBlocks w Y).submatrix f id).submatrix σ id).det
    rw [det_permute]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [h1, det_tupleBlocks (f ∘ σ) hσ, map_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => ?_
  rw [map_mul, map_prod]
  refine mul_le_mul ?_ ?_ (v.nonneg _) (pow_nonneg (Real.iSup_nonneg fun _ => v.nonneg _) _)
  · rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ => v.nonneg _) fun j _ =>
      le_iSup_of_finite (fun q => v (w i q)) _
  · simpa using le_wminor v Y (fun _ _ => 0) (fun j => (f (σ (i, j))).2.2)

end Minor

section Norm

variable {n : ℕ}

/-- Rows in the blocks given by `i` retain only the matching slice of `x`. -/
theorem tpow_tupleBlocks_mulVec (w : Fin n → τ → α → L) (Y : Fin n → Matrix ι κ L)
    (x : (Fin n → τ × κ) → L) (i : Fin n → τ) (q : Fin n → α) (s : Fin n → ι) :
    (tpow (fun j => tupleBlocks (w j) (Y j)) *ᵥ x) (fun j => (i j, q j, s j)) =
      (∏ j, w j (i j) (q j)) * (tpow Y *ᵥ fun k => x fun j => (i j, k j)) s := by
  classical
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => τ) fun _ => κ
  rw [mulVec, dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · simp only [e, Equiv.arrowProdEquivProdArrow_symm_apply, tpow_apply, tupleBlocks,
      Matrix.of_apply, ite_true, Finset.prod_mul_distrib, mulVec, dotProduct, Finset.mul_sum,
      mul_assoc]
    rfl
  · intro i' _ hi
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hi.symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [tpow_apply, Finset.prod_eq_zero (Finset.mem_univ j) ?_, zero_mul]
    simp [tupleBlocks, e, hj]
  · simp

/-- The contribution to the norm of any one word of blocks. -/
theorem le_wnorm_tupleBlocks [Finite ι] [Finite α] [Nonempty α] (v : AbsoluteValue L ℝ)
    (w : Fin n → τ → α → L) (Y : Fin n → Matrix ι κ L) (x : (Fin n → τ × κ) → L)
    (i : Fin n → τ) :
    (∏ j, ⨆ q, v (w j (i j) q)) *
      wnorm v (tpow Y) (fun _ _ => 0) (fun k => x fun j => (i j, k j)) ≤
        wnorm v (tpow fun j => tupleBlocks (w j) (Y j)) (fun _ _ => 0) x := by
  choose q hq using fun j => exists_eq_ciSup_of_finite (f := fun q => v (w j (i j) q))
  rw [← Finset.prod_congr rfl fun j _ => hq j, wnorm,
    Real.mul_iSup_of_nonneg (Finset.prod_nonneg fun _ _ => v.nonneg _)]
  refine Real.iSup_le (fun s => ?_) (wnorm_nonneg _ _ _ _)
  refine le_trans ?_ (le_wnorm _ _ _ _ fun j => (i j, q j, s j))
  rw [tpow_tupleBlocks_mulVec, map_mul, map_prod, mul_assoc]

end Norm

end P0160
