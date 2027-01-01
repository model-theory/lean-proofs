module

public import Formalized.P0102.FunctionField.Rational
public import Formalized.P0102.FunctionField.Greedy
public import Formalized.P0102.FunctionField.Conjugates
public import Formalized.P0102.FunctionField.BlockDiagonal
public import Mathlib.RingTheory.Discriminant

/-!
# Subspaces over a finite separable extension of `k(t)`

Let `E` be a finite separable extension of `F = k(t)` in `k(t)^alg`, of degree `d`. For every `m`
and `r` there is a number `c` such that every subspace of dimension `r` of `(k(t)^alg)^m` that is
defined over `E` has a basis whose heights have a sum of at most the Plücker height plus `c`
(`P0102.exists_forall_colSum_le`).

The proof is a restriction of scalars. Let `Y` be a matrix over `E` with `m` rows and `r`
independent columns, let `ω₁, …, ω_d` be a basis of `E` over `F` and let `σ₁, …, σ_d` be the
embeddings of `E` into `k(t)^alg` over `F`. The vectors `ω_l Y_j` form a basis of the column space
of `Y` over `F`, and their coordinates form a matrix `R` over `F` with `d m` rows and `d r` columns.
Over `k(t)^alg` this matrix is the product of a matrix that depends only on the `σ_s (ω_l)`, of the
block diagonal matrix with the blocks `σ_s (Y)`, and of an invertible matrix. So the Plücker height
of `R` is at most `d` times the Plücker height of `Y` plus a constant. Over `F` there is a basis of
the column space of `R` whose heights have a sum of at most the Plücker height of `R`. The vectors
of this basis are `d r` vectors of the column space of `Y` that are linearly independent over `F`,
and `r` of them are linearly independent over `E` and have heights whose sum is at most the `d`-th
part of the sum of all heights.
-/

@[expose] public section

universe u

namespace P0102

open Module Matrix Kronecker

/-! ### The matrix of the restriction of scalars -/

section Algebra

variable {F E K : Type*} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] {m r d : ℕ}

/-- The matrix of the restriction of scalars: its columns are the coordinates, for the basis `ω` of
`E` over `F`, of the products `ω_l Y_j` of the vectors of the basis with the columns of `Y`. -/
noncomputable def resMatrix (ω : Basis (Fin d) F E) (Y : Matrix (Fin m) (Fin r) E) :
    Matrix (Fin m × Fin d) (Fin (r * d)) F :=
  Matrix.of fun p q =>
    ω.repr (ω (finProdFinEquiv.symm q).2 * Y p.1 (finProdFinEquiv.symm q).1) p.2

/-- The matrix of the conjugates `σ_s (ω_l)` of a basis. -/
noncomputable def conjMatrix (σ : Fin d → E →ₐ[F] K) (ω : Basis (Fin d) F E) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun s l => σ s (ω l)

theorem sum_conjMatrix_mul (σ : Fin d → E →ₐ[F] K) (ω : Basis (Fin d) F E) (s : Fin d) (z : E) :
    ∑ l, conjMatrix σ ω s l * algebraMap F K (ω.repr z l) = σ s z := by
  conv_rhs => rw [← ω.sum_repr z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rfl

/-- Over `K` the matrix of the restriction of scalars is, up to invertible matrices that depend
only on the conjugates of the basis, the block diagonal matrix of the conjugates of `Y`. -/
theorem kronecker_mul_resMatrix (σ : Fin d → E →ₐ[F] K) (ω : Basis (Fin d) F E)
    (Y : Matrix (Fin m) (Fin r) E) :
    ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ conjMatrix σ ω) * (resMatrix ω Y).map (algebraMap F K) =
      (blockDiagonal fun s => Y.map (σ s)).submatrix id finProdFinEquiv.symm *
        ((1 : Matrix (Fin r) (Fin r) K) ⊗ₖ conjMatrix σ ω).submatrix finProdFinEquiv.symm
          finProdFinEquiv.symm := by
  ext ⟨i, s⟩ q
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective q
  have h1 : ∀ p : Fin m × Fin d, ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ conjMatrix σ ω) (i, s) p *
      (resMatrix ω Y).map (algebraMap F K) p (finProdFinEquiv (j, l)) =
      if p.1 = i then conjMatrix σ ω s p.2 * algebraMap F K (ω.repr (ω l * Y i j) p.2) else 0 := by
    rintro ⟨i', l'⟩
    rw [kronecker_apply, Matrix.one_apply]
    split_ifs with h h' h'
    · subst h
      simp only [resMatrix, map_apply, of_apply, Equiv.symm_apply_apply, one_mul]
    · exact (h' h.symm).elim
    · exact (h h'.symm).elim
    · simp
  have h2 : ∀ p : Fin r × Fin d, (blockDiagonal fun s => Y.map (σ s)) (i, s) p *
      ((1 : Matrix (Fin r) (Fin r) K) ⊗ₖ conjMatrix σ ω) p (j, l) =
      if p = (j, s) then σ s (Y i j) * conjMatrix σ ω s l else 0 := by
    rintro ⟨j', s'⟩
    rw [kronecker_apply, Matrix.one_apply, blockDiagonal_apply]
    rcases eq_or_ne s s' with rfl | h
    · rcases eq_or_ne j' j with rfl | h' <;> simp [Prod.ext_iff, *]
    · rcases eq_or_ne j' j with rfl | h' <;> simp [Prod.ext_iff, h.symm, *]
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv]
  simp only [submatrix_apply, id_eq, Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_congr rfl fun p _ => h2 p,
    Fintype.sum_prod_type, Finset.sum_ite_eq' Finset.univ (j, s), ite_eq_left (Finset.mem_univ _)]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [sum_conjMatrix_mul, map_mul, mul_comm]
  rfl

variable [Algebra E K] [IsScalarTower F E K]

/-- The vectors of `E^r` whose coordinates for the basis `ω` are the columns of a matrix over
`F`. -/
noncomputable def vecOfCoord (ω : Basis (Fin d) F E) (C : Matrix (Fin (r * d)) (Fin (r * d)) F)
    (q : Fin (r * d)) : Fin r → E :=
  fun j => ∑ l, C (finProdFinEquiv (j, l)) q • ω l

theorem linearIndependent_vecOfCoord (ω : Basis (Fin d) F E)
    {C : Matrix (Fin (r * d)) (Fin (r * d)) F} (hC : C.det ≠ 0) :
    LinearIndependent F (vecOfCoord ω C) := by
  let Φ : (Fin (r * d) → F) →ₗ[F] (Fin r → E) :=
    { toFun := fun x j => ∑ l, x (finProdFinEquiv (j, l)) • ω l
      map_add' := fun x y => by
        funext j
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext j
        simp [mul_smul, Finset.smul_sum] }
  have hΦ : LinearMap.ker Φ = ⊥ := by
    refine (LinearMap.ker_eq_bot'.2 fun x hx => funext fun q => ?_)
    obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective q
    exact Fintype.linearIndependent_iff.1 ω.linearIndependent _ (congrFun hx j) l
  exact (Matrix.linearIndependent_cols_of_det_ne_zero hC).map' Φ hΦ

/-- The products of `Y` with the vectors `vecOfCoord ω C q` have the columns of
`resMatrix ω Y * C` as their coordinates. -/
theorem mulVec_vecOfCoord (ω : Basis (Fin d) F E) (Y : Matrix (Fin m) (Fin r) E)
    (C : Matrix (Fin (r * d)) (Fin (r * d)) F) (q : Fin (r * d)) (i : Fin m) :
    Y.mulVec (vecOfCoord ω C q) i = ∑ l, (resMatrix ω Y * C) (i, l) q • ω l := by
  have h1 (j : Fin r) (l' : Fin d) : ∑ l, resMatrix ω Y (i, l) (finProdFinEquiv (j, l')) • ω l =
      ω l' * Y i j := by
    simp only [resMatrix, of_apply, Equiv.symm_apply_apply]
    exact ω.sum_repr _
  simp only [Matrix.mulVec, dotProduct, vecOfCoord, Matrix.mul_apply, Finset.sum_smul,
    Finset.mul_sum]
  rw [Finset.sum_comm (γ := Fin d), ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [Finset.sum_congr rfl fun l _ => by rw [mul_comm, mul_smul], ← Finset.smul_sum, h1,
    mul_smul_comm, mul_comm (Y i j)]

end Algebra

variable (k : Type u) [Field k]

/-- The Plücker height of a conjugate of a matrix over a finite extension of `k(t)`. -/
theorem plucker_map_algHom (E : IntermediateField (RatFunc k) (AlgFun k))
    (σ : E →ₐ[RatFunc k] AlgFun k) {m r : ℕ} (Y : Matrix (Fin m) (Fin r) E) :
    (heightAlgFun k).plucker (Y.map σ) =
      (heightAlgFun k).plucker (Y.map (algebraMap E (AlgFun k))) := by
  have h1 : minors (Y.map σ) = σ ∘ minors Y :=
    minors_map (K := E) (L := AlgFun k) σ Y
  have h2 : minors (Y.map (algebraMap E (AlgFun k))) = algebraMap E (AlgFun k) ∘ minors Y :=
    minors_map _ Y
  rw [GVFHeight.plucker, GVFHeight.plucker, h1, h2]
  exact heightAlgFun_height_comp_algHom k E σ _

/-- Let `E` be a finite separable extension of `k(t)`. Every subspace of dimension `r` of
`(k(t)^alg)^m` that is defined over `E` has a basis whose heights have a sum of at most the Plücker
height of the subspace plus a number that depends only on `E`, `m` and `r`. -/
theorem exists_forall_colSum_le (E : IntermediateField (RatFunc k) (AlgFun k))
    [FiniteDimensional (RatFunc k) E] [Algebra.IsSeparable (RatFunc k) E] (m r : ℕ) :
    ∃ c : ℝ, ∀ Y : Matrix (Fin m) (Fin r) E,
      LinearIndependent (AlgFun k) (Y.map (algebraMap E (AlgFun k))).col →
      ∃ C : Matrix (Fin r) (Fin r) (AlgFun k), C.det ≠ 0 ∧
        (heightAlgFun k).colSum (Y.map (algebraMap E (AlgFun k)) * C) ≤
          (heightAlgFun k).plucker (Y.map (algebraMap E (AlgFun k))) + c := by
  set H := heightAlgFun k
  have hρ : H.rho = 0 := H.rho_eq_zero
  let d := finrank (RatFunc k) E
  have hd : 0 < d := finrank_pos
  let ω : Basis (Fin d) (RatFunc k) E := finBasis (RatFunc k) E
  let se : Fin d ≃ (E →ₐ[RatFunc k] AlgFun k) :=
    (Fintype.equivFinOfCardEq (AlgHom.card (RatFunc k) E (AlgFun k))).symm
  let σ : Fin d → E →ₐ[RatFunc k] AlgFun k := se
  let Ω := conjMatrix σ ω
  have hΩ : Ω.det ≠ 0 := by
    have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two (RatFunc k) (AlgFun k) ω se
    have h2 := Algebra.discr_not_zero_of_basis (RatFunc k) ω
    have h3 : Ω = (Algebra.embeddingsMatrixReindex (RatFunc k) (AlgFun k) ω se)ᵀ := by
      ext s l
      simp [Ω, σ, conjMatrix, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix]
    rw [h3, det_transpose]
    intro h0
    rw [h0, zero_pow two_ne_zero] at h1
    exact h2 ((map_eq_zero _).1 h1)
  let P : Matrix (Fin m × Fin d) (Fin m × Fin d) (AlgFun k) := (1 : Matrix (Fin m) (Fin m) _) ⊗ₖ Ω
  let Pinv : Matrix (Fin m × Fin d) (Fin m × Fin d) (AlgFun k) :=
    (1 : Matrix (Fin m) (Fin m) _) ⊗ₖ Ω⁻¹
  have hP : Pinv * P = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hΩ),
      one_kronecker_one]
  let T : Matrix (Fin (r * d)) (Fin (r * d)) (AlgFun k) :=
    ((1 : Matrix (Fin r) (Fin r) _) ⊗ₖ Ω).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  have hT : T.det ≠ 0 := by
    rw [det_submatrix_equiv_self, det_kronecker, det_one, one_pow, one_mul]
    exact pow_ne_zero _ hΩ
  let hω := H.height fun l => (ω l : AlgFun k)
  let cA := H.height fun p : (Fin (r * d) → Fin m × Fin d) × (Fin (r * d) → Fin m × Fin d) =>
    ∏ i, Pinv (p.1 i) (p.2 i)
  refine ⟨r * hω + cA / d, fun Y hY => ?_⟩
  set YK := Y.map (algebraMap E (AlgFun k))
  let R := resMatrix ω Y
  let RK := R.map (algebraMap (RatFunc k) (AlgFun k))
  let Yt := (blockDiagonal fun s => Y.map (σ s)).submatrix id finProdFinEquiv.symm
  have hI : P * RK = Yt * T := kronecker_mul_resMatrix σ ω Y
  have hRK : RK = Pinv * Yt * T := by
    rw [Matrix.mul_assoc, ← hI, ← Matrix.mul_assoc, hP, Matrix.one_mul]
  -- some minor of each of these matrices is not zero
  have hmY : minors Y ≠ 0 := by
    intro h0
    apply GVFHeight.minors_ne_zero hY
    rw [minors_map (algebraMap E (AlgFun k)) Y, h0]
    funext f
    exact map_zero _
  obtain ⟨f₀, hf₀⟩ := Function.ne_iff.1 hmY
  have hs' (s : Fin d) : minors (Y.map (σ s)) f₀ ≠ 0 := by
    have h1 : minors (Y.map (σ s)) = σ s ∘ minors Y :=
      minors_map (K := E) (L := AlgFun k) (σ s) Y
    rw [h1]
    exact (map_ne_zero _).2 hf₀
  have hs (s : Fin d) : minors (Y.map (σ s)) ≠ 0 := Function.ne_iff.2 ⟨f₀, hs' s⟩
  have hYt : minors Yt ≠ 0 := fun h0 => Finset.prod_ne_zero_iff.2 (fun s _ => hs' s)
    ((minors_blockDiagonal (fun s => Y.map (σ s)) fun _ => f₀).symm.trans (congrFun h0 _))
  have hmPY : minors (Pinv * Yt) ≠ 0 := by
    intro h0
    apply hYt
    have h1 : Yt = P * (Pinv * Yt) := by
      rw [← Matrix.mul_assoc, mul_eq_one_comm.1 hP, Matrix.one_mul]
    rw [h1]
    funext f
    rw [minors_mul_left, h0]
    simp
  have hmRK : minors RK ≠ 0 := by
    rw [hRK, minors_mul_right]
    exact fun h0 => hmPY (funext fun f => (mul_eq_zero.1 (congrFun h0 f)).resolve_left hT)
  have hmR : minors R ≠ 0 := by
    intro h0
    apply hmRK
    rw [minors_map (algebraMap (RatFunc k) (AlgFun k)) R, h0]
    funext f
    exact map_zero _
  -- the theorem of Birkhoff and Grothendieck
  let H0 := H.comap (algebraMap (RatFunc k) (AlgFun k))
  obtain ⟨C', hC', hle⟩ := H0.exists_colSum_le_plucker (comap_heightAlgFun_ht_algebraMap k) R
    (linearIndependent_col_of_minors_ne_zero hmR)
  have hpl : H0.plucker R = H.plucker RK := by
    rw [GVFHeight.plucker, GVFHeight.plucker, minors_map (algebraMap (RatFunc k) (AlgFun k)) R]
    rfl
  have h1 : H.plucker RK ≤ d * H.plucker YK + cA := by
    rw [hRK, H.plucker_mul _ hT]
    have h2 := H.plucker_mul_left_le Pinv hmPY
    rw [hρ, zero_mul, add_zero] at h2
    have h3 := H.plucker_blockDiagonal_le (fun s => Y.map (σ s)) hs
    have h4 : ∑ s, H.plucker (Y.map (σ s)) = d * H.plucker YK := by
      rw [Finset.sum_congr rfl fun s _ => plucker_map_algHom k E (σ s) Y, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  -- the vectors
  let a : Fin (r * d) → ℝ := fun q => H0.height fun p => (R * C') p q
  have hsum : H0.colSum (R * C') = ∑ q, a q := rfl
  obtain ⟨g, hg, hga⟩ := exists_linearIndependent_comp_sum_le (F := RatFunc k) (E := E)
    (vecOfCoord ω C') (linearIndependent_vecOfCoord ω hC') a
  let CE : Matrix (Fin r) (Fin r) E := Matrix.of fun j j' => vecOfCoord ω C' (g j') j
  have hRC : LinearIndependent (RatFunc k) (R * C').col :=
    linearIndependent_col_of_minors_ne_zero (by
      rw [minors_mul_right]
      exact fun h0 => hmR (funext fun f => (mul_eq_zero.1 (congrFun h0 f)).resolve_left hC'))
  refine ⟨CE.map (algebraMap E (AlgFun k)), ?_, ?_⟩
  · have hcol : LinearIndependent E CE.col := hg
    have h5 : CE.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 hcol)).ne_zero
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).2 h5
  · have hcolj (j' : Fin r) :
        H.height (fun i => (YK * CE.map (algebraMap E (AlgFun k))) i j') ≤ hω + a (g j') := by
      have hx : (fun p : Fin m × Fin d =>
          algebraMap (RatFunc k) (AlgFun k) ((R * C') p (g j'))) ≠ 0 := by
        intro h0
        exact hRC.ne_zero (g j') (funext fun p => (map_eq_zero _).1 (congrFun h0 p))
      have hw : (fun l => (ω l : AlgFun k)) ≠ 0 := by
        intro h0
        exact ω.ne_zero ⟨0, hd⟩ (Subtype.ext (congrFun h0 ⟨0, hd⟩))
      have h5 := H.height_sum_mul_le hw hx
      rw [hρ, zero_mul, add_zero] at h5
      refine (le_of_eq (congrArg H.height (funext fun i => ?_))).trans h5
      have h7 : (YK * CE.map (algebraMap E (AlgFun k))) i j' =
          algebraMap E (AlgFun k) (Y.mulVec (vecOfCoord ω C' (g j')) i) := by
        simp [YK, CE, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [h7, mulVec_vecOfCoord, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, map_mul, mul_comm, ← IsScalarTower.algebraMap_apply]
      rfl
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h8 : (d : ℝ) * ∑ j', a (g j') ≤ d * H.plucker YK + cA := by linarith
    have h9 := (le_div_iff₀' hd').2 h8
    rw [add_div, mul_div_cancel_left₀ _ hd'.ne'] at h9
    calc H.colSum (YK * CE.map (algebraMap E (AlgFun k)))
        ≤ ∑ j', (hω + a (g j')) := Finset.sum_le_sum fun j' _ => hcolj j'
      _ = r * hω + ∑ j', a (g j') := by simp [Finset.sum_add_distrib]
      _ ≤ H.plucker YK + (r * hω + cA / d) := by linarith

end P0102
