module

public import Formalized.P0102.FunctionField.Minors

/-!
# The Plücker height of a direct sum

Let `Y₁, …, Y_d` be matrices with `m` rows and `r` columns. The block diagonal matrix with these
blocks has `d m` rows and `d r` columns. Each of its minors of size `d r` is zero or, up to the
sign, a product of minors of size `r` of the blocks, one for each block. So its Plücker height is at
most the sum of the Plücker heights of the blocks
(`P0102.GVFHeight.plucker_blockDiagonal_le`).
-/

@[expose] public section

universe w

namespace P0102

variable {K : Type w} [CommRing K] {m r d : ℕ}

/-- A minor of a block diagonal matrix as a determinant of a matrix whose rows and columns are
indexed by pairs. -/
theorem minors_blockDiagonal_aux (Y : Fin d → Matrix (Fin m) (Fin r) K)
    (f : Fin (r * d) → Fin m × Fin d) :
    minors ((Matrix.blockDiagonal Y).submatrix id finProdFinEquiv.symm) f =
      ((Matrix.blockDiagonal Y).submatrix (f ∘ finProdFinEquiv) id).det := by
  have h1 : ((Matrix.blockDiagonal Y).submatrix id finProdFinEquiv.symm).submatrix f id =
      ((Matrix.blockDiagonal Y).submatrix (f ∘ finProdFinEquiv) id).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext q q'
    simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply, Equiv.apply_symm_apply]
  rw [minors, h1, Matrix.det_submatrix_equiv_self]

/-- The minor of a block diagonal matrix for a choice of rows that takes `r` rows of every block
is the product of the minors of the blocks. -/
theorem minors_blockDiagonal (Y : Fin d → Matrix (Fin m) (Fin r) K) (g : Fin d → Fin r → Fin m) :
    minors ((Matrix.blockDiagonal Y).submatrix id finProdFinEquiv.symm)
      (fun q => ((g (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1),
        (finProdFinEquiv.symm q).2)) = ∏ s, minors (Y s) (g s) := by
  have h : (Matrix.blockDiagonal Y).submatrix ((fun q : Fin (r * d) =>
      ((g (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1), (finProdFinEquiv.symm q).2)) ∘
        finProdFinEquiv) id = Matrix.blockDiagonal fun s => (Y s).submatrix (g s) id := by
    ext ⟨j, s⟩ ⟨j', s'⟩
    simp only [Matrix.submatrix_apply, Function.comp_apply, id_eq, Equiv.symm_apply_apply,
      Matrix.blockDiagonal_apply]
  rw [minors_blockDiagonal_aux, h, Matrix.det_blockDiagonal]
  rfl

/-- Every minor of a block diagonal matrix is zero or, up to the sign, a product of minors of the
blocks. -/
theorem minors_blockDiagonal_eq (Y : Fin d → Matrix (Fin m) (Fin r) K)
    (f : Fin (r * d) → Fin m × Fin d) :
    minors ((Matrix.blockDiagonal Y).submatrix id finProdFinEquiv.symm) f = 0 ∨
      ∃ g : Fin d → Fin r → Fin m,
        minors ((Matrix.blockDiagonal Y).submatrix id finProdFinEquiv.symm) f =
            ∏ s, minors (Y s) (g s) ∨
          minors ((Matrix.blockDiagonal Y).submatrix id finProdFinEquiv.symm) f =
            -∏ s, minors (Y s) (g s) := by
  rw [minors_blockDiagonal_aux]
  set N := (Matrix.blockDiagonal Y).submatrix (f ∘ finProdFinEquiv) id with hN
  by_cases h : ∃ π : Equiv.Perm (Fin r × Fin d), ∀ a, (f (finProdFinEquiv (π a))).2 = a.2
  · obtain ⟨π, hπ⟩ := h
    refine .inr ⟨fun s j => (f (finProdFinEquiv (π (j, s)))).1, ?_⟩
    have h1 : N.submatrix π id = Matrix.blockDiagonal fun s =>
        (Y s).submatrix (fun j => (f (finProdFinEquiv (π (j, s)))).1) id := by
      ext ⟨j, s⟩ ⟨j', s'⟩
      have h2 : (f (finProdFinEquiv (π (j, s)))).2 = s := hπ (j, s)
      simp only [hN, Matrix.submatrix_apply, Function.comp_apply, id_eq,
        Matrix.blockDiagonal_apply]
      rw [h2]
    have h3 := Matrix.det_permute π N
    rw [h1, Matrix.det_blockDiagonal] at h3
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h4 | h4
    · left
      have h5 : N.det = ∏ s, ((Y s).submatrix
          (fun j => (f (finProdFinEquiv (π (j, s)))).1) id).det := by
        rw [h3, h4]
        simp
      exact h5
    · right
      have h5 : N.det = -∏ s, ((Y s).submatrix
          (fun j => (f (finProdFinEquiv (π (j, s)))).1) id).det := by
        rw [h3, h4]
        simp
      exact h5
  · left
    push Not at h
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun π _ => ?_
    obtain ⟨a, ha⟩ := h π
    rw [Finset.prod_eq_zero (Finset.mem_univ a), smul_zero]
    rw [hN, Matrix.submatrix_apply, Function.comp_apply, id_eq,
      ← Prod.mk.eta (p := f (finProdFinEquiv (π a))), ← Prod.mk.eta (p := a),
      Matrix.blockDiagonal_apply, ite_eq_right ha]

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) {m r d : ℕ}

/-- The Plücker height of a block diagonal matrix is at most the sum of the Plücker heights of the
blocks. -/
theorem plucker_blockDiagonal_le (Y : Fin d → Matrix (Fin m) (Fin r) K)
    (hY : ∀ s, minors (Y s) ≠ 0) :
    H.plucker ((Matrix.blockDiagonal Y).submatrix id finProdFinEquiv.symm) ≤
      ∑ s, H.plucker (Y s) := by
  refine le_trans ?_ (H.height_pi_prod hY).le
  refine H.height_le_of_forall fun f => ?_
  rcases minors_blockDiagonal_eq Y f with h | ⟨g, h | h⟩
  · exact .inl h
  · exact .inr ⟨g, .inl h⟩
  · exact .inr ⟨g, .inr h⟩

end GVFHeight

end P0102
