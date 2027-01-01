module

public import Formalized.P0102.StandardQ
import Formalized.P0102.NumberField.Tower
public import TauCeti.NumberTheory.Height.Adelic.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Heights over a number field as products over the places

This file compares the heights that are used for the algebraic numbers.

* `P0102.exp_logHeight_div`: for a nonzero tuple `x` over a number field `L` of degree `d`, the
  absolute Weil height `exp (logHeight x / d)` is the product over the places of `L` of the maximum
  of the absolute values of the entries, with the exponent `[L_w : ℝ] / d` at an infinite place `w`
  and `1 / d` at a finite place. These are the exponents of `Matrix.adelicHeight`, where the
  Euclidean norm replaces the maximum at the infinite places.
* `P0102.absLogHeight_comp_ringHom`: the absolute logarithmic height of a tuple of algebraic
  numbers that comes from a number field `L` is `logHeight / [L : ℚ]`.
* `P0102.exists_pos_le_adelicHeight`: the heights of the nonzero vectors for an invertible matrix
  over the adeles have a positive lower bound.

For the last statement let `C` be the inverse of the matrix `A`. At every place the norm of a
vector `y` is at most the norm of `A y` times a constant made of the entries of `C`. The product of
these constants over the places of an extension `L` is the height of the vector `1` for a column
matrix over the adeles of `K`, so it does not depend on `L`
(`P0102.adelicHeight_algebraMap_tower`), and the Euclidean height of `y ≠ 0` is at least `1`.
-/

@[expose] public section

open IsDedekindDomain Module NumberField TauCeti Height
open scoped Matrix

namespace P0102

/-- The absolute Weil height of a nonzero tuple over a number field is the product over the places
of the maximum of the absolute values of the entries, with the exponents of
`Matrix.adelicHeight`. -/
theorem exp_logHeight_div {L : Type*} [Field L] [NumberField L] {ι : Type*} [Finite ι]
    {x : ι → L} (hx : x ≠ 0) :
    Real.exp (logHeight x / finrank ℚ L) =
      (∏ w : InfinitePlace L,
        (⨆ i, ‖algebraMap L w.Completion (x i)‖) ^ ((w.mult : ℝ) / finrank ℚ L)) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 L),
        (⨆ i, ‖algebraMap L (v.adicCompletion L) (x i)‖) ^ ((1 : ℝ) / finrank ℚ L) := by
  have h0 (w : InfinitePlace L) : 0 ≤ ⨆ i, w (x i) := Real.iSup_nonneg fun _ => apply_nonneg _ _
  rw [logHeight_eq_log_mulHeight, div_eq_mul_one_div, mul_comm,
    ← Real.log_rpow (mulHeight_pos x),
    Real.exp_log (Real.rpow_pos_of_pos (mulHeight_pos x) _), NumberField.mulHeight_eq hx,
    Real.mul_rpow (Finset.prod_nonneg fun w _ => pow_nonneg (h0 w) _)
      (finprod_nonneg fun v => Real.iSup_nonneg fun _ => apply_nonneg _ _),
    ← Real.finsetProd_rpow _ _ fun w _ => pow_nonneg (h0 w) _,
    Real.finprod_rpow (FinitePlace.hasFiniteMulSupport_iSup hx)
      (fun v => Real.iSup_nonneg fun _ => apply_nonneg _ _)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (h0 w), mul_one_div]
    simp only [InfinitePlace.Completion.norm_algebraMap]
  · rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun v => ?_
    simp only [FinitePlace.equivHeightOneSpectrum_symm_apply,
      FinitePlace.norm_algebraMap_adicCompletion, FinitePlace.mk_apply]

/-- The absolute logarithmic height of a tuple of algebraic numbers that is the image of a tuple
over a number field `L` is the logarithmic height over `L` divided by the degree of `L`. -/
theorem absLogHeight_comp_ringHom {L : Type*} [Field L] [NumberField L] {n : ℕ}
    (σ : L →+* Qbar) (y : Fin n → L) :
    absLogHeight (σ ∘ y) = logHeight y / finrank ℚ L := by
  let e : L ≃ₐ[ℚ] σ.toRatAlgHom.fieldRange := AlgEquiv.ofInjectiveField σ.toRatAlgHom
  have : FiniteDimensional ℚ σ.toRatAlgHom.fieldRange := e.toLinearEquiv.finiteDimensional
  let _ : Algebra L σ.toRatAlgHom.fieldRange := e.toRingEquiv.toRingHom.toAlgebra
  have h1 := logHeight_algebraMap (L := σ.toRatAlgHom.fieldRange) y
  have h2 : finrank ℚ L * finrank L σ.toRatAlgHom.fieldRange = finrank ℚ L * 1 := by
    rw [finrank_mul_finrank, mul_one]
    exact e.toLinearEquiv.finrank_eq.symm
  have h3 : finrank L σ.toRatAlgHom.fieldRange = 1 := Nat.eq_of_mul_eq_mul_left finrank_pos h2
  have h4 : σ ∘ y = fun i => ((algebraMap L σ.toRatAlgHom.fieldRange (y i) :
      σ.toRatAlgHom.fieldRange) : Qbar) := rfl
  rw [h4, absLogHeight_eq, h1, h3, Nat.cast_one, one_mul, e.toLinearEquiv.finrank_eq]

section Lower

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The column whose entries are `1` and the entries of the matrix `C`. -/
private def entryColumn {R : Type*} [One R] (C : Matrix ι ι' R) :
    Matrix (Option (ι × ι')) Unit R :=
  Matrix.of fun k _ => k.elim 1 fun p => C p.1 p.2

private theorem entryColumn_leftInverse {R : Type*} [CommRing R] (C : Matrix ι ι' R) :
    (Matrix.of fun (_ : Unit) (k : Option (ι × ι')) => k.elim (1 : R) fun _ => 0) *
      entryColumn C = 1 := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_option, entryColumn]

/-- If `C * A = 1`, then the Euclidean norm of a vector `u` is bounded by the Euclidean norm of
`A u` and the entries of `C`. -/
private theorem sum_sq_le_mul {R 𝕜 : Type*} [CommRing R] [NormedField 𝕜] [DecidableEq ι]
    (ψ : R →+* 𝕜) {A : Matrix ι' ι R} {C : Matrix ι ι' R} (hCA : C * A = 1) (u : ι → 𝕜) :
    ∑ i, ‖u i‖ ^ 2 ≤
      (∑ k, ‖ψ (entryColumn C k ())‖ ^ 2) * ∑ i, ‖(A.map ψ *ᵥ u) i‖ ^ 2 := by
  have hu : u = C.map ψ *ᵥ (A.map ψ *ᵥ u) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hCA, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.one_mulVec]
  generalize A.map ψ *ᵥ u = z at hu ⊢
  have h1 (i : ι) : ‖u i‖ ^ 2 ≤ (∑ j, ‖ψ (C i j)‖ ^ 2) * ∑ j, ‖z j‖ ^ 2 := by
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hu]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)
  have h2 : ∑ i, ∑ j, ‖ψ (C i j)‖ ^ 2 ≤ ∑ k, ‖ψ (entryColumn C k ())‖ ^ 2 := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    exact le_add_of_nonneg_left (sq_nonneg _)
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ i, (∑ j, ‖ψ (C i j)‖ ^ 2) * ∑ j, ‖z j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = (∑ i, ∑ j, ‖ψ (C i j)‖ ^ 2) * ∑ j, ‖z j‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- If `C * A = 1`, then the maximum norm of a vector `u` over an ultrametric field is bounded by
the maximum norm of `A u` and the entries of `C`. -/
private theorem iSup_norm_le_mul {R 𝕜 : Type*} [CommRing R] [NormedField 𝕜] [IsUltrametricDist 𝕜]
    [DecidableEq ι] (ψ : R →+* 𝕜) {A : Matrix ι' ι R} {C : Matrix ι ι' R} (hCA : C * A = 1)
    (u : ι → 𝕜) :
    ⨆ i, ‖u i‖ ≤ (⨆ k, ‖ψ (entryColumn C k ())‖) * ⨆ i, ‖(A.map ψ *ᵥ u) i‖ := by
  have hu : u = C.map ψ *ᵥ (A.map ψ *ᵥ u) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hCA, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.one_mulVec]
  generalize A.map ψ *ᵥ u = z at hu ⊢
  have hc : 0 ≤ ⨆ k, ‖ψ (entryColumn C k ())‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  have h0 : 0 ≤ ⨆ j, ‖z j‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  have hz : ‖z‖ ≤ ⨆ j, ‖z j‖ :=
    (pi_norm_le_iff_of_nonneg h0).2 fun j =>
      le_ciSup (f := fun j => ‖z j‖) (Finite.bddAbove_range _) j
  have hM (i : ι) (j : ι') : ‖C.map ψ i j‖ ≤ ⨆ k, ‖ψ (entryColumn C k ())‖ :=
    le_ciSup (f := fun k => ‖ψ (entryColumn C k ())‖) (Finite.bddAbove_range _) (some (i, j))
  refine Real.iSup_le (fun i => ?_) (mul_nonneg hc h0)
  rw [hu]
  exact (norm_le_pi_norm (C.map ψ *ᵥ z) i).trans
    ((Matrix.norm_mulVec_le_of_norm_le hc hM z).trans (mul_le_mul_of_nonneg_left hz hc))

omit [Fintype ι] [Fintype ι'] in
private theorem entryColumn_map_mulVec {R 𝕜 L : Type*} [CommRing R] [NormedField 𝕜] [Field L]
    [Algebra L 𝕜] (ψ : R →+* 𝕜) (C : Matrix ι ι' R) (k : Option (ι × ι')) :
    ((entryColumn C).map ψ *ᵥ fun j => algebraMap L 𝕜 ((1 : Unit → L) j)) k =
      ψ (entryColumn C k ()) := by
  simp [Matrix.mulVec, dotProduct]

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- If `A` has a left inverse over the adeles and `x ≠ 0`, then at all but finitely many finite
places of `L` the maximum norm of `A x` is `1`. -/
private theorem hasFiniteMulSupport_iSup_norm_mulVec [DecidableEq ι]
    {A : Matrix ι' ι (AdeleRing (𝓞 K) K)} {C : Matrix ι ι' (AdeleRing (𝓞 K) K)}
    (hCA : C * A = 1) {x : ι → L} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 L) =>
      ⨆ i, ‖(A.map (adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v) *ᵥ
        fun j => algebraMap L (v.adicCompletion L) (x j)) i‖ := by
  have hint (a : AdeleRing (𝓞 K) K) : ∀ᶠ v : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ‖adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v a‖ ≤ 1 :=
    (eventually_adeleExtensionFiniteComponent_mem_adicCompletionIntegers _ _ _ _ a).mono
      fun _ hv => Valued.toNormedField.norm_le_one_iff.mpr hv
  have hA : ∀ᶠ v : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ∀ i j, ‖adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v (A i j)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hint (A i j)
  have hC : ∀ᶠ v : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ∀ i j, ‖adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v (C i j)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hint (C i j)
  have hx1 : ∀ᶠ v : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ⨆ j, ‖algebraMap L (v.adicCompletion L) (x j)‖ = 1 := by
    refine hasFiniteMulSupport_iff_eventually_eq_one.1 ?_
    convert (FinitePlace.hasFiniteMulSupport_iSup hx).comp_of_injective
      FinitePlace.equivHeightOneSpectrum.symm.injective
    simp only [Function.comp_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
      FinitePlace.norm_algebraMap_adicCompletion, FinitePlace.mk_apply]
  refine hasFiniteMulSupport_iff_eventually_eq_one.2 ((hA.and hC).and hx1 |>.mono ?_)
  rintro v ⟨⟨hAv, hCv⟩, hxv⟩
  set φ := adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v
  set u : ι → v.adicCompletion L := fun j => algebraMap L (v.adicCompletion L) (x j)
  have hCA' : C.map φ * A.map φ = 1 := by
    rw [← Matrix.map_mul, hCA, Matrix.map_one _ (map_zero _) (map_one _)]
  have hle := Matrix.iSup_norm_mulVec_le (A.map φ) hAv u
  have hge := Matrix.iSup_norm_mulVec_le (C.map φ) hCv (A.map φ *ᵥ u)
  rw [Matrix.mulVec_mulVec, hCA', Matrix.one_mulVec] at hge
  exact le_antisymm (hle.trans hxv.le) (hxv.symm.le.trans hge)

/-- If `C * A = 1` over the adeles of `K`, then the Euclidean height of a nonzero vector `y` over
an extension `L` is bounded by the height of `y` for `A` times a height that is made of the
entries of `C`. -/
private theorem adelicHeight_one_le_mul [DecidableEq ι] {A : Matrix ι' ι (AdeleRing (𝓞 K) K)}
    {C : Matrix ι ι' (AdeleRing (𝓞 K) K)} (hCA : C * A = 1) {y : ι → L} (hy : y ≠ 0) :
    Matrix.adelicHeight (1 : Matrix ι ι (AdeleRing (𝓞 K) K)) y ≤
      Matrix.adelicHeight (entryColumn C) (1 : Unit → L) * Matrix.adelicHeight A y := by
  have he (w : InfinitePlace L) : 0 ≤ (w.mult : ℝ) / (2 * finrank ℚ L) := by positivity
  have hd : (0 : ℝ) ≤ 1 / finrank ℚ L := by positivity
  have hs1 := (hasFiniteMulSupport_iSup_norm_mulVec (L := L)
    (one_mul (1 : Matrix ι ι (AdeleRing (𝓞 K) K))) hy).comp
    (g := fun t : ℝ => t ^ ((1 : ℝ) / finrank ℚ L)) (by simp)
  have hsA := (hasFiniteMulSupport_iSup_norm_mulVec hCA hy).comp
    (g := fun t : ℝ => t ^ ((1 : ℝ) / finrank ℚ L)) (by simp)
  have hsN := (hasFiniteMulSupport_iSup_norm_mulVec (L := L) (entryColumn_leftInverse C)
    (one_ne_zero (α := Unit → L))).comp (g := fun t : ℝ => t ^ ((1 : ℝ) / finrank ℚ L)) (by simp)
  simp only [Function.comp_def] at hs1 hsA hsN
  simp only [Matrix.adelicHeight_eq_mulVec]
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← finprod_mul_distrib hsN hsA]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ => Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) fun w _ => ?_)
    (finprod_le_finprod₀ hs1 (fun v => Real.rpow_nonneg
      (Real.iSup_nonneg fun _ => norm_nonneg _) _) (hsN.mul hsA) fun v => ?_)
    (finprod_nonneg fun v => Real.rpow_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) _)
    (Finset.prod_nonneg fun w _ => mul_nonneg
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _))
  · rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec,
      ← Real.mul_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [entryColumn_map_mulVec]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (sum_sq_le_mul _ hCA _) (he w)
  · change _ ≤ _ * _
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec,
      ← Real.mul_rpow (Real.iSup_nonneg fun _ => norm_nonneg _)
        (Real.iSup_nonneg fun _ => norm_nonneg _)]
    simp only [entryColumn_map_mulVec]
    exact Real.rpow_le_rpow (Real.iSup_nonneg fun _ => norm_nonneg _)
      (iSup_norm_le_mul _ hCA _) hd

end Lower

/-- The heights of the nonzero vectors for an invertible matrix over the adeles have a positive
lower bound, which does not depend on the field of the coordinates. -/
theorem exists_pos_le_adelicHeight {K : Type} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : GL ι (AdeleRing (𝓞 K) K)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (y : ι → L), y ≠ 0 →
      c ≤ Matrix.adelicHeight (A : Matrix ι ι (AdeleRing (𝓞 K) K)) y := by
  have hBA : ((A⁻¹ : GL ι (AdeleRing (𝓞 K) K)) : Matrix ι ι (AdeleRing (𝓞 K) K)) * A = 1 := by
    simp
  generalize ((A⁻¹ : GL ι (AdeleRing (𝓞 K) K)) : Matrix ι ι (AdeleRing (𝓞 K) K)) = B at hBA
  have key (L : Type) [Field L] [NumberField L] [Algebra K L] (y : ι → L) (hy : y ≠ 0) :
      1 ≤ Matrix.adelicHeight (entryColumn B) (1 : Unit → K) *
        Matrix.adelicHeight (A : Matrix ι ι (AdeleRing (𝓞 K) K)) y := by
    have h1 := adelicHeight_one_le_mul hBA hy
    have h2 : Matrix.adelicHeight (entryColumn B) (1 : Unit → L) =
        Matrix.adelicHeight (entryColumn B) (1 : Unit → K) := by
      rw [← adelicHeight_algebraMap_tower (L := K) (L' := L) (entryColumn B) (1 : Unit → K)]
      congr 1
      funext i
      simp
    rw [Matrix.adelicHeight_one_eq_absoluteHeight2, h2] at h1
    exact (one_le_absoluteHeight2_of_ne_zero hy).trans h1
  by_cases hc : 0 < Matrix.adelicHeight (entryColumn B) (1 : Unit → K)
  · refine ⟨(Matrix.adelicHeight (entryColumn B) (1 : Unit → K))⁻¹, inv_pos.2 hc,
      fun L _ _ _ y hy => ?_⟩
    rw [inv_le_iff_one_le_mul₀' hc]
    exact key L y hy
  · refine ⟨1, one_pos, fun L _ _ _ y hy => ?_⟩
    have h1 := key L y hy
    nlinarith [Matrix.adelicHeight_nonneg (A : Matrix ι ι (AdeleRing (𝓞 K) K)) y, not_lt.1 hc]

end P0102
