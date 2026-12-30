module

public import Formalized.P0102.V4.Plucker

/-!
# The Plücker height of a kernel

Let `W` be a subspace of dimension `r` of `K ^ m`, and let `E` be a matrix with `m - r` rows and
rank `m - r` whose kernel is `W`. Then the minors of size `m - r` of `E` are, up to signs and one
common nonzero factor, the minors of size `r` of a matrix whose columns form a basis of `W`, taken
at the complementary sets of indices. So the Plücker height of `W` is the height of the tuple of
all minors of size `m - r` of `E`. This is Lemma 2.5(b) of the paper on P0102. The file proves
the equation between the complementary minors (`det_submatrix_eq_of_mul_eq_zero`) and the
statement on the Plücker height (`plucker_eq_height_minors_of_mul_eq_zero`).

The proof does not use a normal form. Let `Y` be a matrix whose columns form a basis of `W`, and
let `X` be a right inverse of `E`. For a set `S` of `r` rows, let `L` be the square matrix that
consists of the rows of the identity matrix with indices in `S`, above `E`. The product of `L` and
of the square matrix `(Y, X)` is a block triangular matrix with the blocks `Y_S` and `1` on the
diagonal. The determinant of `L` is, up to a sign, the minor of `E` at the columns outside `S`. So
the minor of `Y` at `S` is, up to a sign, the product of this minor of `E` and `det (Y, X)`.
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w

namespace P0102.GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- An injective map into a finite set extends to a bijection from a disjoint sum, if the numbers
of the elements fit. -/
theorem exists_bijective_sumElim {α β : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (hd : Fintype.card α + Fintype.card β = Fintype.card ι) {f : α → ι}
    (hf : Function.Injective f) : ∃ g : β → ι, Function.Bijective (Sum.elim f g) := by
  classical
  have h1 : Fintype.card β = Fintype.card {i // i ∉ Set.range f} := by
    have h2 := Fintype.card_subtype_compl (· ∈ Set.range f)
    have h3 : Fintype.card {i // i ∈ Set.range f} = Fintype.card α :=
      Set.card_range_of_injective hf
    omega
  let σ : β ≃ {i // i ∉ Set.range f} := Fintype.equivOfCardEq h1
  refine ⟨fun b => (σ b : ι), (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩⟩
  · exact hf.sumElim (Subtype.val_injective.comp σ.injective) fun a b h => (σ b).2 ⟨a, h⟩
  · rw [Fintype.card_sum, hd]

omit [Fintype ι] in
/-- The same for the second summand. -/
theorem exists_bijective_sumElim' {α β : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (hd : Fintype.card α + Fintype.card β = Fintype.card ι) {g : β → ι}
    (hg : Function.Injective g) : ∃ f : α → ι, Function.Bijective (Sum.elim f g) := by
  obtain ⟨f, hf⟩ := exists_bijective_sumElim (α := β) (β := α) (by omega) hg
  refine ⟨f, ?_⟩
  have h : Sum.elim f g = Sum.elim g f ∘ Sum.swap := by
    funext x
    cases x <;> rfl
  rw [h]
  exact hf.comp (Equiv.sumComm α β).bijective

/-- A matrix with linearly independent rows has a right inverse. -/
theorem exists_mul_eq_one_of_row {p : ℕ} {E : Matrix (Fin p) ι K}
    (hE : LinearIndependent K E.row) : ∃ X : Matrix ι (Fin p) K, E * X = 1 := by
  classical
  obtain ⟨g, hg⟩ := E.transpose.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Matrix.mulVec_injective_iff.2 hE))
  refine ⟨(LinearMap.toMatrix' g).transpose, ?_⟩
  have h : LinearMap.toMatrix' g * E.transpose = 1 := by
    rw [← LinearMap.toMatrix'_id, ← hg, LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin]
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose, h,
    Matrix.transpose_one]

/-- Complementary minors. Let `E * Y = 0` and `E * X = 1`, and let `τ` be a bijection from the
disjoint sum of the sets of the columns of `Y` and of the rows of `E` to the set of the rows of
`Y`. Then the minor of `Y` at the first part of `τ` is the product of the minor of `E` at the
second part and of the determinant of `(Y, X)`, with its rows in the order that `τ` gives. -/
theorem det_submatrix_eq_of_mul_eq_zero {p r : ℕ} {E : Matrix (Fin p) ι K}
    {Y : Matrix ι (Fin r) K} {X : Matrix ι (Fin p) K} (h : E * Y = 0) (hX : E * X = 1)
    (τ : Fin r ⊕ Fin p ≃ ι) :
    (Y.submatrix (τ ∘ Sum.inl) id).det =
      (E.submatrix id (τ ∘ Sum.inr)).det * ((Matrix.fromCols Y X).submatrix τ id).det := by
  classical
  let L : Matrix (Fin r ⊕ Fin p) ι K :=
    Matrix.fromRows ((1 : Matrix ι ι K).submatrix (τ ∘ Sum.inl) id) E
  have h1 : L * Matrix.fromCols Y X = Matrix.fromBlocks (Y.submatrix (τ ∘ Sum.inl) id)
      (X.submatrix (τ ∘ Sum.inl) id) 0 1 := by
    have h2 (Z : Matrix ι (Fin r) K) :
        (1 : Matrix ι ι K).submatrix (τ ∘ Sum.inl) id * Z =
          Z.submatrix (τ ∘ Sum.inl) id := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    have h3 (Z : Matrix ι (Fin p) K) :
        (1 : Matrix ι ι K).submatrix (τ ∘ Sum.inl) id * Z =
          Z.submatrix (τ ∘ Sum.inl) id := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    rw [Matrix.fromRows_mul_fromCols, h2, h3, h, hX]
  have h4 : L.submatrix id τ = Matrix.fromBlocks 1 0 (E.submatrix id (τ ∘ Sum.inl))
      (E.submatrix id (τ ∘ Sum.inr)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [L, Matrix.one_apply, τ.injective.eq_iff]
  have h5 : (L * Matrix.fromCols Y X).det =
      (L.submatrix id τ).det * ((Matrix.fromCols Y X).submatrix τ id).det := by
    rw [← Matrix.det_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [h1, h4, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    Matrix.det_one, mul_one, one_mul] at h5
  exact h5

/-- A minor with a repeated row is zero. -/
theorem det_submatrix_eq_zero_of_not_injective {κ : Type*} {r : ℕ} (Y : Matrix κ (Fin r) K)
    {f : Fin r → κ} (hf : ¬ Function.Injective f) : (Y.submatrix f id).det = 0 := by
  rw [Function.Injective] at hf
  push Not at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  exact Matrix.det_zero_of_row_eq hne (by ext k; simp [hij])

/-- The Plücker height of the kernel of a matrix `E` with linearly independent rows is the height
of the tuple of the maximal minors of `E`. -/
theorem plucker_eq_height_minors_of_mul_eq_zero {p r : ℕ} {E : Matrix (Fin p) ι K}
    {Y : Matrix ι (Fin r) K} (hE : LinearIndependent K E.row) (hY : LinearIndependent K Y.col)
    (h : E * Y = 0) (hd : p + r = Fintype.card ι) :
    H.plucker Y = H.height (minors E.transpose) := by
  classical
  obtain ⟨X, hX⟩ := exists_mul_eq_one_of_row hE
  have hd' : Fintype.card (Fin r) + Fintype.card (Fin p) = Fintype.card ι := by
    simp only [Fintype.card_fin]
    omega
  let τ₀ : Fin r ⊕ Fin p ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_sum, hd'])
  let c : K := ((Matrix.fromCols Y X).submatrix τ₀ id).det
  -- the formula for the minors, with a fixed order of the rows of `(Y, X)`
  have key (f : Fin r → ι) (g : Fin p → ι) (hfg : Function.Bijective (Sum.elim f g)) :
      minors Y f = c * minors E.transpose g ∨ minors Y f = -(c * minors E.transpose g) := by
    let τ : Fin r ⊕ Fin p ≃ ι := Equiv.ofBijective _ hfg
    have h1 := det_submatrix_eq_of_mul_eq_zero h hX τ
    have h2 : (Matrix.fromCols Y X).submatrix τ id =
        ((Matrix.fromCols Y X).submatrix τ₀ id).submatrix (τ.trans τ₀.symm) id := by
      ext i j
      simp
    have h3 : minors E.transpose g = (E.submatrix id (τ ∘ Sum.inr)).det := by
      rw [minors, ← Matrix.det_transpose]
      rfl
    have h4 : minors Y f = (Y.submatrix (τ ∘ Sum.inl) id).det := rfl
    rw [h2, Matrix.det_permute] at h1
    rw [h3, h4, h1]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (τ.trans τ₀.symm)) with h5 | h5 <;>
      simp [h5, c, mul_comm]
  have hf0 (f : Fin r → ι) (hf : ¬ Function.Injective f) : minors Y f = 0 :=
    det_submatrix_eq_zero_of_not_injective Y hf
  have hg0 (g : Fin p → ι) (hg : ¬ Function.Injective g) : minors E.transpose g = 0 :=
    det_submatrix_eq_zero_of_not_injective E.transpose hg
  -- the factor is not zero
  have hc : c ≠ 0 := by
    obtain ⟨f, hf⟩ := Function.ne_iff.1 (minors_ne_zero hY)
    have hfi : Function.Injective f := by
      by_contra h1
      exact hf (hf0 f h1)
    obtain ⟨g, hg⟩ := exists_bijective_sumElim hd' hfi
    rintro hc
    rcases key f g hg with h1 | h1 <;> exact hf (by simp [h1, hc])
  rw [plucker, ← H.height_mul_left hc (minors E.transpose)]
  refine le_antisymm (H.height_le_of_forall fun f => ?_) (H.height_le_of_forall fun g => ?_)
  · by_cases hf : Function.Injective f
    · obtain ⟨g, hg⟩ := exists_bijective_sumElim hd' hf
      exact Or.inr ⟨g, key f g hg⟩
    · exact Or.inl (hf0 f hf)
  · by_cases hg : Function.Injective g
    · obtain ⟨f, hf⟩ := exists_bijective_sumElim' hd' hg
      refine Or.inr ⟨f, (key f g hf).imp (fun h1 => h1.symm) fun h1 => ?_⟩
      rw [h1, neg_neg]
    · exact Or.inl (by rw [hg0 g hg, mul_zero])

end P0102.GVFHeight
