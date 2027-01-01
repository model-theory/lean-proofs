module

public import TauCeti.NumberTheory.Height.Adelic.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# A twist of a Hermitian adelic bundle at the infinite places

Let `K` be a number field of degree `d`, let `A` be an invertible matrix of size `r` over the
adeles of `K`, let `G` be an invertible matrix over `K` with the columns `y_1, …, y_r`, and let
`λ_1 ≤ … ≤ λ_r` be real numbers. There is an invertible matrix `A'` over the adeles with the
following properties (`P0102.exists_twist`). The idele norm of `det A'` is `exp (-d ∑ λ_j)` times
the idele norm of `det A`. If `x = ∑ c_j y_j` is a vector over a finite extension of `K` with
`c_k ≠ 0` and `c_j = 0` for `j > k`, then the height of `x` for `A'` is at least `exp (-λ_k)` times
the height of `x` for `A`.

The matrix `A'` has the same components as `A` at the finite places. At an infinite place `w` write
`A_w G = Q R` with a unitary matrix `Q` and an upper triangular matrix `R` (the method of Gram and
Schmidt); then `A'_w = D Q⁻¹ A_w`, where `D` is the diagonal matrix with the entries `exp (-λ_j)`.
So `A'_w x = D R c`, and the entries of `R c` after the `k`-th one vanish.

The file has the method of Gram and Schmidt for matrices
(`P0102.exists_unitary_mul_upperTriangular`), the step at one infinite place
(`P0102.exists_local_twist`, `P0102.local_twist_le`), the matrix over the adeles with given
components at the infinite places (`P0102.twistMatrix`), its idele norm and the inequality of the
heights (`P0102.le_adelicHeight_twistMatrix_mul`).
-/

@[expose] public section

open IsDedekindDomain Module NumberField TauCeti
open scoped Matrix

namespace P0102

/-- The method of Gram and Schmidt for a square matrix `M` over the real or the complex numbers:
there is a unitary matrix `U` such that `U * M` is upper triangular. -/
theorem exists_unitary_mul_upperTriangular {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) 𝕜) :
    ∃ U ∈ Matrix.unitaryGroup (Fin r) 𝕜, ∀ i j, j < i → (U * M) i j = 0 := by
  have h : finrank 𝕜 (EuclideanSpace 𝕜 (Fin r)) = Fintype.card (Fin r) := by simp
  let f : Fin r → EuclideanSpace 𝕜 (Fin r) := fun j => WithLp.toLp 2 fun i => M i j
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis h f
  refine ⟨Matrix.of fun i k => star (b i k), ?_, fun i j hij => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have := orthonormal_iff_ite.1 b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply, eq_comm, mul_comm] using this
  · have := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular h f hij
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [Matrix.mul_apply, dotProduct, f, mul_comm] using this

/-- A ring homomorphism that commutes with the conjugation maps unitary matrices to unitary
matrices. -/
theorem map_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {r : ℕ} (χ : 𝕜 →+* ℂ)
    (hχ : ∀ x, χ (star x) = star (χ x)) {U : Matrix (Fin r) (Fin r) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin r) 𝕜) : U.map χ ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose, ← Matrix.conjTranspose_map (f := χ) (fun x => hχ x),
    ← Matrix.map_mul, ← Matrix.star_eq_conjTranspose, hU]
  simp

/-- A unitary complex matrix preserves the sum of the squares of the absolute values. -/
theorem sum_norm_sq_mulVec_of_mem_unitaryGroup {r : ℕ} {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) (v : Fin r → ℂ) :
    ∑ i, ‖(U *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have key : ∀ z : Fin r → ℂ, ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ z := fun z => by
    simp [dotProduct, Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [key, key, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.1 hU, Matrix.vecMul_one]

variable {K : Type} [Field K] [NumberField K] {r : ℕ}

omit [NumberField K] in
/-- The local step of the twist at an infinite place `w`: for a square matrix `M` over the
completion there are a matrix `T`, unitary after every continuous embedding into the complex
numbers, with `T * M` upper triangular, and elements `d j` of absolute value `exp (-l j)`. -/
theorem exists_local_twist (w : InfinitePlace K) (M : Matrix (Fin r) (Fin r) w.Completion)
    (l : Fin r → ℝ) :
    ∃ (T : Matrix (Fin r) (Fin r) w.Completion) (d : Fin r → w.Completion),
      (∀ j, ‖d j‖ = Real.exp (-l j)) ∧ (∀ i j, j < i → (T * M) i j = 0) ∧
      ∀ χ : w.Completion →+* ℂ, Continuous χ → T.map χ ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  rcases w.isReal_or_isComplex with hw | hw
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    have he : ∀ y : ℝ, ‖e.symm y‖ = ‖y‖ := fun y => by
      exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
        hw).symm.isometry.norm_map_of_map_zero
        (map_zero e.symm) y
    obtain ⟨O, hO, htri⟩ := exists_unitary_mul_upperTriangular (M.map e)
    refine ⟨O.map e.symm, fun j => e.symm (Real.exp (-l j)), fun j => ?_, fun i j hij => ?_,
      fun χ hχ => ?_⟩
    · rw [he, Real.norm_of_nonneg (Real.exp_pos _).le]
    · have := congrArg e.symm (htri i j hij)
      simpa [Matrix.mul_apply] using this
    · have hc : Continuous (χ.comp (e.symm : ℝ →+* w.Completion)) :=
        hχ.comp (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.continuous
      have h1 : (O.map e.symm).map χ = O.map (Complex.ofRealHom) := by
        rw [← Complex.ringHom_eq_ofReal_of_continuous hc]
        ext i j
        simp
      rw [h1]
      exact map_mem_unitaryGroup _ (fun x => by simp) hO
  · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    have he : ∀ y : ℂ, ‖e.symm y‖ = ‖y‖ := fun y => by
      exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        hw).symm.isometry.norm_map_of_map_zero (map_zero e.symm) y
    obtain ⟨O, hO, htri⟩ := exists_unitary_mul_upperTriangular (M.map e)
    refine ⟨O.map e.symm, fun j => e.symm (Real.exp (-l j) : ℝ), fun j => ?_, fun i j hij => ?_,
      fun χ hχ => ?_⟩
    · rw [he, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    · have := congrArg e.symm (htri i j hij)
      simpa [Matrix.mul_apply] using this
    · have hc : Continuous (χ.comp (e.symm : ℂ →+* w.Completion)) :=
        hχ.comp (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.continuous
      have h1 : (O.map e.symm).map χ = O.map (χ.comp (e.symm : ℂ →+* w.Completion)) := by
        ext i j
        simp
      rw [h1]
      rcases Complex.ringHom_eq_id_or_conj_of_continuous hc with h | h <;> rw [h]
      · exact map_mem_unitaryGroup _ (fun x => by simp) hO
      · exact map_mem_unitaryGroup _ (fun x => by simp) hO

/-- The inequality of the twist at one place. Here `ρ` is the map between the completions and `ι`
an embedding into the complex numbers that preserves the absolute value. -/
theorem local_twist_le {F F' : Type*} [Field F] [NormedField F'] (ρ : F →+* F') (ι : F' →+* ℂ)
    (hι : ∀ x, ‖ι x‖ = ‖x‖) (T M : Matrix (Fin r) (Fin r) F) (d : Fin r → F) (l : Fin r → ℝ)
    (hl : Monotone l) (hd : ∀ j, ‖ρ (d j)‖ = Real.exp (-l j))
    (htri : ∀ i j, j < i → (T * M) i j = 0)
    (hT : T.map (ι.comp ρ) ∈ Matrix.unitaryGroup (Fin r) ℂ) (c : Fin r → F') (k : Fin r)
    (hc : ∀ j, k < j → c j = 0) :
    Real.exp (-l k) ^ 2 * ∑ i, ‖((M.map ρ) *ᵥ c) i‖ ^ 2 ≤
      ∑ i, ‖(((Matrix.diagonal d * T) * M).map ρ *ᵥ c) i‖ ^ 2 := by
  set u : Fin r → F' := (T * M).map ρ *ᵥ c with hu
  have h1 : ∀ i, (((Matrix.diagonal d * T) * M).map ρ *ᵥ c) i = ρ (d i) * u i := fun i => by
    rw [Matrix.mul_assoc]
    simp only [hu, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.diagonal_mul, map_mul,
      Finset.mul_sum, mul_assoc]
  have h2 : ∀ i, k < i → u i = 0 := fun i hi => by
    simp only [hu, Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_or_ge j i with hj | hj
    · rw [htri i j hj, map_zero, zero_mul]
    · rw [hc j (lt_of_lt_of_le hi hj), mul_zero]
  have h3 : ∑ i, ‖u i‖ ^ 2 = ∑ i, ‖((M.map ρ) *ᵥ c) i‖ ^ 2 := by
    have := sum_norm_sq_mulVec_of_mem_unitaryGroup hT fun i => ι (((M.map ρ) *ᵥ c) i)
    simp only [hι] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hι (u i)]
    congr 2
    simp [hu, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    exact Finset.sum_comm
  rw [← h3, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h1, norm_mul, hd, mul_pow]
  rcases le_or_gt i k with hi | hi
  · gcongr
    exact hl hi
  · rw [h2 i hi]
    simp

/-- The matrix over the adeles with the components `B w` at the infinite places and the
component `1` at the finite places. -/
noncomputable def twistMatrix (B : ∀ w : InfinitePlace K, Matrix (Fin r) (Fin r) w.Completion) :
    Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K) :=
  Matrix.of fun i j => ((fun w => B w i j, (1 : Matrix (Fin r) (Fin r) _) i j) :
    InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)

/-- The components of `twistMatrix B` at an infinite place `w` form the matrix `B w`. -/
theorem twistMatrix_fst (B : ∀ w : InfinitePlace K, Matrix (Fin r) (Fin r) w.Completion)
    (w : InfinitePlace K) :
    (twistMatrix B).map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)) = B w :=
  rfl

/-- The finite components of `twistMatrix B` form the unit matrix. -/
theorem twistMatrix_snd (B : ∀ w : InfinitePlace K, Matrix (Fin r) (Fin r) w.Completion) :
    (twistMatrix B).map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) = 1 :=
  rfl

/-- The component of the determinant of `twistMatrix B` at an infinite place `w`. -/
theorem det_twistMatrix_fst (B : ∀ w : InfinitePlace K, Matrix (Fin r) (Fin r) w.Completion)
    (w : InfinitePlace K) : (twistMatrix B).det.1 w = (B w).det := by
  rw [← twistMatrix_fst B w]
  exact RingHom.map_det ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)) (twistMatrix B)

/-- The finite component of the determinant of `twistMatrix B` is `1`. -/
theorem det_twistMatrix_snd (B : ∀ w : InfinitePlace K, Matrix (Fin r) (Fin r) w.Completion) :
    (twistMatrix B).det.2 = 1 := by
  have := RingHom.map_det (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
    (twistMatrix B)
  rw [RingHom.mapMatrix_apply, twistMatrix_snd, Matrix.det_one] at this
  exact this

/-- The matrix `twistMatrix B` is invertible if every `B w` is. -/
theorem isUnit_det_twistMatrix (B : ∀ w : InfinitePlace K, Matrix (Fin r) (Fin r) w.Completion)
    (hB : ∀ w, (B w).det ≠ 0) : IsUnit (twistMatrix B).det := by
  have : IsUnit ((twistMatrix B).det : InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K) := by
    rw [Prod.isUnit_iff]
    refine ⟨?_, ?_⟩
    · rw [Pi.isUnit_iff]
      intro w
      rw [det_twistMatrix_fst]
      exact (hB w).isUnit
    · rw [det_twistMatrix_snd]
      exact isUnit_one
  exact this

/-- The idele norm of the determinant of `twistMatrix B`, if all `det (B w)` have the absolute
value `exp (-s)`. -/
theorem ideleNorm_det_twistMatrix (B : ∀ w : InfinitePlace K, Matrix (Fin r) (Fin r) w.Completion)
    (s : ℝ) (hB : ∀ w, ‖(B w).det‖ = Real.exp (-s)) (u : IdeleGroup (𝓞 K) K)
    (hu : (u : AdeleRing (𝓞 K) K) = (twistMatrix B).det) :
    (GlobalNumberFields.ideleNorm u : ℝ) = Real.exp (-(finrank ℚ K * s)) := by
  rw [GlobalNumberFields.coe_ideleNorm]
  have h1 : ∀ v : HeightOneSpectrum (𝓞 K),
      ‖(v.ideleFiniteCoord u : v.adicCompletion K)‖ = 1 := fun v => by
    rw [HeightOneSpectrum.coe_ideleFiniteCoord, hu, det_twistMatrix_snd]
    exact norm_one
  have h2 : ∀ w : InfinitePlace K,
      w.completionNormalizedAbsValue (w.ideleInfiniteCoord u) = Real.exp (-s * w.mult) :=
      fun w => by
    rw [InfinitePlace.completionNormalizedAbsValue_apply, InfinitePlace.coe_ideleInfiniteCoord, hu,
      det_twistMatrix_fst, hB, Real.exp_mul, Real.rpow_natCast]
  simp only [h1, h2, finprod_one, mul_one]
  rw [← Real.exp_sum, ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  congr 1
  ring

/-- The heights for `twistMatrix (D * T) * P` and for `P`, for a vector `c` whose coordinates
after the `k`-th vanish, if every `T w * P_w` is upper triangular and every `T w` is unitary. -/
theorem le_adelicHeight_twistMatrix_mul {L : Type} [Field L] [NumberField L] [Algebra K L]
    (P : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K))
    (T : ∀ w : InfinitePlace K, Matrix (Fin r) (Fin r) w.Completion)
    (d : ∀ w : InfinitePlace K, Fin r → w.Completion) (l : Fin r → ℝ) (hl : Monotone l)
    (hd : ∀ w j, ‖d w j‖ = Real.exp (-l j))
    (htri : ∀ w i j, j < i →
      (T w * P.map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))) i j = 0)
    (hT : ∀ w (χ : w.Completion →+* ℂ), Continuous χ →
      (T w).map χ ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (c : Fin r → L) (k : Fin r) (hc : ∀ j, k < j → c j = 0) :
    Real.exp (-l k) * Matrix.adelicHeight P c ≤
      Matrix.adelicHeight (twistMatrix (fun w => Matrix.diagonal (d w) * T w) * P) c := by
  set E := twistMatrix (fun w => Matrix.diagonal (d w) * T w) with hE
  have hfin : ∀ v : HeightOneSpectrum (𝓞 L),
      (E * P).map (adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v) =
        P.map (adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v) := fun v => by
    have h1 : E.map (adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v) = 1 := by
      refine Matrix.ext fun i j => ?_
      have h0 : (E i j).2 = (1 : Matrix (Fin r) (Fin r) (FiniteAdeleRing (𝓞 K) K)) i j := rfl
      rw [Matrix.map_apply, adeleExtensionFiniteComponent_apply, adeleExtension_snd, h0]
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs
      · rw [map_one]
        rfl
      · rw [map_zero]
        rfl
    rw [Matrix.map_mul, h1, one_mul]
  have hinf : ∀ w' : InfinitePlace L,
      Real.exp (-l k) ^ 2 * ∑ i, ‖(P.map (adeleExtensionInfiniteComponent (𝓞 K) K (𝓞 L) L w') *ᵥ
        fun j ↦ algebraMap L w'.Completion (c j)) i‖ ^ 2 ≤
      ∑ i, ‖((E * P).map (adeleExtensionInfiniteComponent (𝓞 K) K (𝓞 L) L w') *ᵥ
        fun j ↦ algebraMap L w'.Completion (c j)) i‖ ^ 2 := fun w' => by
    let w := w'.comap (algebraMap K L)
    let ρ : w.Completion →+* w'.Completion := AbsoluteValue.Completion.map w.val w'.val
    have hρ : ∀ x, ‖ρ x‖ = ‖x‖ :=
      (AbsoluteValue.Completion.isometry_map w.val w'.val).norm_map_of_map_zero (map_zero ρ)
    have hι : ∀ x, ‖InfinitePlace.Completion.extensionEmbedding w' x‖ = ‖x‖ :=
      (InfinitePlace.Completion.isometry_extensionEmbedding w').norm_map_of_map_zero (map_zero _)
    have h1 : P.map (adeleExtensionInfiniteComponent (𝓞 K) K (𝓞 L) L w') =
        (P.map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))).map ρ := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.map_apply, adeleExtensionInfiniteComponent_apply, adeleExtension_fst,
        infiniteAdeleExtension_apply]
      rfl
    have h3 : E.map (adeleExtensionInfiniteComponent (𝓞 K) K (𝓞 L) L w') =
        (Matrix.diagonal (d w) * T w).map ρ := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.map_apply, adeleExtensionInfiniteComponent_apply, adeleExtension_fst,
        infiniteAdeleExtension_apply]
      rfl
    have h2 : (E * P).map (adeleExtensionInfiniteComponent (𝓞 K) K (𝓞 L) L w') =
        ((Matrix.diagonal (d w) * T w) *
          P.map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))).map ρ := by
      rw [Matrix.map_mul, Matrix.map_mul, h1, h3]
    rw [h1, h2]
    refine local_twist_le ρ (InfinitePlace.Completion.extensionEmbedding w') hι (T w) _ (d w) l hl
      (fun j => by rw [hρ, hd]) (htri w) (hT w _ ?_) _ k fun j hj => by rw [hc j hj, map_zero]
    exact (InfinitePlace.Completion.isometry_extensionEmbedding w').continuous.comp
      (AbsoluteValue.Completion.continuous_map w.val w'.val)
  rw [Matrix.adelicHeight_eq_mulVec, Matrix.adelicHeight_eq_mulVec]
  simp only [hfin]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (finprod_nonneg fun v => Real.rpow_nonneg
    (Real.iSup_nonneg fun i => norm_nonneg _) _)
  have hexp : Real.exp (-l k) = ∏ w' : InfinitePlace L,
      (Real.exp (-l k) ^ 2) ^ ((w'.mult : ℝ) / (2 * finrank ℚ L)) := by
    have hL : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
    simp only [← Real.exp_natCast_mul, ← Real.exp_mul]
    rw [← Real.exp_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum,
      InfinitePlace.sum_mult_eq]
    congr 1
    push_cast
    field_simp
  rw [hexp, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w' _ => by positivity) fun w' _ => ?_
  rw [← Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ => by positivity)]
  exact Real.rpow_le_rpow (by positivity) (hinf w') (by positivity)

/-- The twist of a bundle at the infinite places along a basis `y_1, …, y_r` (the columns of `G`)
with weights `l_1 ≤ … ≤ l_r`: the height of the bundle is multiplied by `exp (-∑ l_j)`, and the
height of a vector `∑ c_j y_j` whose last nonzero coefficient is `c_k` is multiplied by at least
`exp (-l_k)`. -/
theorem exists_twist {K : Type} [Field K] [NumberField K] {r : ℕ}
    (A : GL (Fin r) (AdeleRing (𝓞 K) K)) (G : GL (Fin r) K) (l : Fin r → ℝ) (hl : Monotone l) :
    ∃ A' : GL (Fin r) (AdeleRing (𝓞 K) K),
      (GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det A') : ℝ) =
        Real.exp (-(finrank ℚ K * ∑ j, l j)) *
          (GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det A) : ℝ) ∧
      ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (c : Fin r → L) (k : Fin r),
        c k ≠ 0 → (∀ j, k < j → c j = 0) →
        Real.exp (-l k) * Matrix.adelicHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K))
            ((G : Matrix (Fin r) (Fin r) K).map (algebraMap K L) *ᵥ c) ≤
          Matrix.adelicHeight (A' : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K))
            ((G : Matrix (Fin r) (Fin r) K).map (algebraMap K L) *ᵥ c) := by
  choose T d hd htri hT using fun w : InfinitePlace K => exists_local_twist w
    ((A * (G : Matrix (Fin r) (Fin r) K).map (algebraMap K (AdeleRing (𝓞 K) K))).map
      ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))) l
  have hB : ∀ w, ‖(Matrix.diagonal (d w) * T w).det‖ = Real.exp (-∑ j, l j) := fun w => by
    have h1 : ‖(T w).det‖ = 1 := by
      have hι := InfinitePlace.Completion.isometry_extensionEmbedding w
      rw [← hι.norm_map_of_map_zero (map_zero _), RingHom.map_det]
      exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary (hT w _ hι.continuous))
    rw [Matrix.det_mul, Matrix.det_diagonal, norm_mul, h1, mul_one, norm_prod,
      ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => hd w j
  let E : GL (Fin r) (AdeleRing (𝓞 K) K) := Matrix.GeneralLinearGroup.mk''
    (twistMatrix fun w => Matrix.diagonal (d w) * T w)
    (isUnit_det_twistMatrix _ fun w h => by
      have := hB w
      rw [h, norm_zero] at this
      exact (Real.exp_pos _).ne this)
  refine ⟨E * A, ?_, fun L _ _ _ c k _ hc => ?_⟩
  · rw [map_mul, map_mul, Units.val_mul, NNReal.coe_mul]
    congr 1
    exact ideleNorm_det_twistMatrix _ _ hB _ rfl
  · rw [← Matrix.adelicHeight_mul_map_algebraMap, ← Matrix.adelicHeight_mul_map_algebraMap,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_assoc]
    exact le_adelicHeight_twistMatrix_mul _ T d l hl hd htri hT c k hc

end P0102
