module

public import Formalized.P0102.StandardQ
public import Formalized.P0102.V4.Basic
public import TauCeti.NumberTheory.Height.Adelic.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Chebyshev

/-!
# The bundle of the dominating coordinates of a subspace

Let `K` be a number field of degree `d` and let `U` be a matrix with `m` rows and `r` independent
columns over `K`. At every place `v` of `K` choose `r` rows of `U` whose minor has the largest
absolute value at `v`. There are only finitely many choices of `r` rows, so the adele ring of `K`
is a finite product of rings, one for each choice, and the chosen submatrices are the components
of a matrix `A` over the adeles of `K` (`P0102.glue`). It is invertible, because every chosen
submatrix is invertible over `K` (`P0102.exists_dominating`).

* The idele norm of `det A` is the product over the places of the maximum of the absolute values of
  the minors of `U`, so its logarithm, divided by `d`, is the Plücker height of the column space
  of `U`.
* By the rule of Cramer, at every place `v` the matrix `U` is the product of a matrix `N` with
  entries of absolute value at most `1` and the chosen submatrix. Hence for a vector `y` over a
  finite extension the absolute values of the entries of `U y` are at most the maximum norm of
  `A_v y` at a finite place, and at most `√r` times the Euclidean norm of `A_v y` at an infinite
  place. So the absolute Weil height of `U y` is at most `√r` times the height of `y` for `A`.

This is the construction of Appendix A of the paper on P0102.
-/

@[expose] public section

open IsDedekindDomain Module NumberField TauCeti Height
open scoped Matrix

namespace P0102

variable {K : Type} [Field K] [NumberField K]

/-! ### Adeles that are `1` at some places and `0` at the others -/

/-- The adele whose component at an infinite place `w` is `1` if `P w` holds and `0` otherwise, and
whose component at a finite place `v` is `1` if `Q v` holds and `0` otherwise. -/
noncomputable def placeIndicator (P : InfinitePlace K → Prop) [DecidablePred P]
    (Q : HeightOneSpectrum (𝓞 K) → Prop) [DecidablePred Q] : AdeleRing (𝓞 K) K :=
  (fun w => if P w then 1 else 0,
    ⟨fun v => if Q v then 1 else 0, Filter.Eventually.of_forall fun v => by
      by_cases h : Q v
      · simp [h, one_mem]
      · simp [h, zero_mem]⟩)

theorem placeIndicator_fst (P : InfinitePlace K → Prop) [DecidablePred P]
    (Q : HeightOneSpectrum (𝓞 K) → Prop) [DecidablePred Q] (w : InfinitePlace K) :
    (placeIndicator P Q).1 w = if P w then 1 else 0 :=
  rfl

theorem placeIndicator_snd (P : InfinitePlace K → Prop) [DecidablePred P]
    (Q : HeightOneSpectrum (𝓞 K) → Prop) [DecidablePred Q] (v : HeightOneSpectrum (𝓞 K)) :
    (placeIndicator P Q).2 v = if Q v then 1 else 0 :=
  rfl

/-- Two adeles with the same components are equal. -/
theorem adele_ext {a b : AdeleRing (𝓞 K) K} (h₁ : ∀ w, a.1 w = b.1 w) (h₂ : ∀ v, a.2 v = b.2 v) :
    a = b :=
  Prod.ext (funext h₁) (RestrictedProduct.ext _ _ h₂)

/-- The component of an adele at an infinite place, as a ring homomorphism. -/
noncomputable def infComp (w : InfinitePlace K) : AdeleRing (𝓞 K) K →+* w.Completion :=
  (Pi.evalRingHom _ w).comp (RingHom.fst _ _)

/-- The component of an adele at a finite place, as a ring homomorphism. -/
noncomputable def finComp (v : HeightOneSpectrum (𝓞 K)) :
    AdeleRing (𝓞 K) K →+* v.adicCompletion K :=
  (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)

theorem infComp_apply (w : InfinitePlace K) (a : AdeleRing (𝓞 K) K) : infComp w a = a.1 w :=
  rfl

theorem finComp_apply (v : HeightOneSpectrum (𝓞 K)) (a : AdeleRing (𝓞 K) K) :
    finComp v a = a.2 v :=
  rfl

theorem infComp_algebraMap (w : InfinitePlace K) (c : K) :
    infComp w (algebraMap K (AdeleRing (𝓞 K) K) c) = algebraMap K w.Completion c :=
  rfl

theorem finComp_algebraMap (v : HeightOneSpectrum (𝓞 K)) (c : K) :
    finComp v (algebraMap K (AdeleRing (𝓞 K) K) c) = algebraMap K (v.adicCompletion K) c :=
  rfl

section Extension

variable {L : Type} [Field L] [NumberField L] [Algebra K L]

theorem adeleExtensionInfiniteComponent_placeIndicator (P : InfinitePlace K → Prop)
    [DecidablePred P] (Q : HeightOneSpectrum (𝓞 K) → Prop) [DecidablePred Q]
    (w : InfinitePlace L) :
    adeleExtensionInfiniteComponent (𝓞 K) K (𝓞 L) L w (placeIndicator P Q) =
      if P (w.comap (algebraMap K L)) then 1 else 0 := by
  rw [adeleExtensionInfiniteComponent_apply, adeleExtension_fst, infiniteAdeleExtension_apply,
    placeIndicator_fst]
  split_ifs
  · exact map_one _
  · exact map_zero _

theorem adeleExtensionFiniteComponent_placeIndicator (P : InfinitePlace K → Prop)
    [DecidablePred P] (Q : HeightOneSpectrum (𝓞 K) → Prop) [DecidablePred Q]
    (v : HeightOneSpectrum (𝓞 L)) :
    adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v (placeIndicator P Q) =
      if Q (v.under (𝓞 K)) then 1 else 0 := by
  rw [adeleExtensionFiniteComponent_apply, adeleExtension_snd, finiteAdeleExtension_apply,
    placeIndicator_snd]
  split_ifs
  · exact map_one _
  · exact map_zero _

end Extension

/-! ### A matrix over the adeles with a given matrix over `K` at every place -/

section Glue

variable {m r : ℕ}

/-- The matrix over the adeles of `K` whose component at an infinite place `w` is `M (fi w)` and
whose component at a finite place `v` is `M (ff v)`, for a family `M` of matrices over `K`. -/
noncomputable def glue (fi : InfinitePlace K → Fin r → Fin m)
    (ff : HeightOneSpectrum (𝓞 K) → Fin r → Fin m)
    (M : (Fin r → Fin m) → Matrix (Fin r) (Fin r) K) :
    Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K) :=
  ∑ g, placeIndicator (fun w => fi w = g) (fun v => ff v = g) •
    (M g).map (algebraMap K (AdeleRing (𝓞 K) K))

variable (fi : InfinitePlace K → Fin r → Fin m) (ff : HeightOneSpectrum (𝓞 K) → Fin r → Fin m)
  (M M' : (Fin r → Fin m) → Matrix (Fin r) (Fin r) K)

theorem glue_map {F : Type*} [CommRing F] (φ : AdeleRing (𝓞 K) K →+* F) (g₀ : Fin r → Fin m)
    (h : ∀ g, φ (placeIndicator (fun w => fi w = g) (fun v => ff v = g)) =
      if g₀ = g then 1 else 0) :
    (glue fi ff M).map φ = (M g₀).map (φ.comp (algebraMap K (AdeleRing (𝓞 K) K))) := by
  ext i j
  simp [glue, Matrix.sum_apply, h]

theorem glue_map_infComp (w : InfinitePlace K) :
    (glue fi ff M).map (infComp w) = (M (fi w)).map (algebraMap K w.Completion) :=
  glue_map fi ff M (infComp w) (fi w) fun _ => rfl

theorem glue_map_finComp (v : HeightOneSpectrum (𝓞 K)) :
    (glue fi ff M).map (finComp v) = (M (ff v)).map (algebraMap K (v.adicCompletion K)) :=
  glue_map fi ff M (finComp v) (ff v) fun _ => rfl

/-- Two matrices over the adeles with the same components are equal. -/
theorem adeleMatrix_ext {ι ι' : Type*} {A B : Matrix ι ι' (AdeleRing (𝓞 K) K)}
    (h₁ : ∀ w, A.map (infComp w) = B.map (infComp w))
    (h₂ : ∀ v, A.map (finComp v) = B.map (finComp v)) : A = B := by
  ext i j : 1
  exact adele_ext (fun w => congrFun (congrFun (h₁ w) i) j) fun v => congrFun (congrFun (h₂ v) i) j

theorem glue_mul_glue (h₁ : ∀ w, M (fi w) * M' (fi w) = 1) (h₂ : ∀ v, M (ff v) * M' (ff v) = 1) :
    glue fi ff M * glue fi ff M' = 1 := by
  refine adeleMatrix_ext (fun w => ?_) fun v => ?_
  · rw [Matrix.map_mul, glue_map_infComp, glue_map_infComp, ← Matrix.map_mul, h₁,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [Matrix.map_mul, glue_map_finComp, glue_map_finComp, ← Matrix.map_mul, h₂,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _)]

variable {L : Type} [Field L] [NumberField L] [Algebra K L]

theorem glue_map_adeleExtensionInfiniteComponent (w : InfinitePlace L) :
    (glue fi ff M).map (adeleExtensionInfiniteComponent (𝓞 K) K (𝓞 L) L w) =
      (M (fi (w.comap (algebraMap K L)))).map
        ((algebraMap L w.Completion).comp (algebraMap K L)) := by
  rw [glue_map fi ff M _ (fi (w.comap (algebraMap K L))) fun g =>
    adeleExtensionInfiniteComponent_placeIndicator _ _ w]
  congr 1
  funext c
  exact adeleExtensionInfiniteComponent_algebraMap (𝓞 K) K (𝓞 L) L w c

theorem glue_map_adeleExtensionFiniteComponent (v : HeightOneSpectrum (𝓞 L)) :
    (glue fi ff M).map (adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v) =
      (M (ff (v.under (𝓞 K)))).map
        ((algebraMap L (v.adicCompletion L)).comp (algebraMap K L)) := by
  rw [glue_map fi ff M _ (ff (v.under (𝓞 K))) fun g =>
    adeleExtensionFiniteComponent_placeIndicator _ _ v]
  congr 1
  funext c
  exact adeleExtensionFiniteComponent_algebraMap (𝓞 K) K (𝓞 L) L v c

end Glue

/-! ### The rule of Cramer for a submatrix with a nonzero minor -/

section Cramer

variable {k : Type*} [Field k] {m r : ℕ} (U : Matrix (Fin m) (Fin r) k)

theorem mul_adjugate_submatrix_apply (g : Fin r → Fin m) (i : Fin m) (j : Fin r) :
    (U * (U.submatrix g id).adjugate) i j = minors U (Function.update g j i) := by
  have h : (U.submatrix g id).updateRow j (U i) = U.submatrix (Function.update g j i) id := by
    ext a b
    by_cases ha : a = j
    · subst ha
      simp
    · simp [Matrix.updateRow_apply, ha]
  rw [minors, ← h, ← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- The entries of `U B⁻¹`, for a submatrix `B` of `U` with a nonzero determinant, are quotients of
minors of `U`. -/
theorem mul_inv_submatrix_apply (g : Fin r → Fin m) (i : Fin m) (j : Fin r) :
    (U * (U.submatrix g id)⁻¹) i j = minors U (Function.update g j i) / minors U g := by
  rw [Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, mul_adjugate_submatrix_apply,
    Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
  rfl

theorem submatrix_mul_inv {g : Fin r → Fin m} (hg : minors U g ≠ 0) :
    U.submatrix g id * (U.submatrix g id)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg)

theorem mul_inv_mul_submatrix {g : Fin r → Fin m} (hg : minors U g ≠ 0) :
    U * (U.submatrix g id)⁻¹ * U.submatrix g id = U := by
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), Matrix.mul_one]

variable {U}

theorem exists_isMax_minors (hU : minors U ≠ 0) (v : AbsoluteValue k ℝ) :
    ∃ g, ∀ g', v (minors U g') ≤ v (minors U g) := by
  obtain ⟨g, -⟩ := Function.ne_iff.1 hU
  have : Nonempty (Fin r → Fin m) := ⟨g⟩
  exact Finite.exists_max fun g => v (minors U g)

theorem minors_ne_zero_of_isMax (hU : minors U ≠ 0) (v : AbsoluteValue k ℝ) {g : Fin r → Fin m}
    (hg : ∀ g', v (minors U g') ≤ v (minors U g)) : minors U g ≠ 0 := by
  obtain ⟨g', hg'⟩ := Function.ne_iff.1 hU
  exact v.pos_iff.1 ((v.pos hg').trans_le (hg g'))

theorem iSup_minors_eq (v : AbsoluteValue k ℝ) {g : Fin r → Fin m}
    (hg : ∀ g', v (minors U g') ≤ v (minors U g)) : ⨆ g', v (minors U g') = v (minors U g) := by
  have : Nonempty (Fin r → Fin m) := ⟨g⟩
  exact le_antisymm (ciSup_le hg)
    (le_ciSup (f := fun g' => v (minors U g')) (Set.finite_range _).bddAbove g)

/-- If the minor for `g` has the largest absolute value, the entries of `U B⁻¹` have absolute value
at most `1`, where `B` is the submatrix for `g`. -/
theorem abv_mul_inv_submatrix_le_one (v : AbsoluteValue k ℝ)
    {g : Fin r → Fin m} (hg : ∀ g', v (minors U g') ≤ v (minors U g)) (i : Fin m) (j : Fin r) :
    v ((U * (U.submatrix g id)⁻¹) i j) ≤ 1 := by
  rw [mul_inv_submatrix_apply, map_div₀]
  exact div_le_one_of_le₀ (hg _) (v.nonneg _)

end Cramer

/-! ### The adele matrix of the dominating submatrices -/

section Dominating

variable {m r : ℕ} {U : Matrix (Fin m) (Fin r) K}
  {fi : InfinitePlace K → Fin r → Fin m} {ff : HeightOneSpectrum (𝓞 K) → Fin r → Fin m}

/-- If at every place the chosen minor has the largest absolute value, the idele norm of the
determinant of the adele matrix of the chosen submatrices is the multiplicative height of the
tuple of all minors. -/
theorem ideleNorm_det_eq_mulHeight (hU : minors U ≠ 0)
    (hfi : ∀ (w : InfinitePlace K) g, w.1 (minors U g) ≤ w.1 (minors U (fi w)))
    (hff : ∀ v g, (FinitePlace.mk v).1 (minors U g) ≤ (FinitePlace.mk v).1 (minors U (ff v)))
    (A : GL (Fin r) (AdeleRing (𝓞 K) K))
    (hA : (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) = glue fi ff fun g => U.submatrix g id) :
    (GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det A) : ℝ) =
      mulHeight (minors U) := by
  have h₁ (w : InfinitePlace K) :
      ((Matrix.GeneralLinearGroup.det A : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).1 w =
        algebraMap K w.Completion (minors U (fi w)) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hA, ← infComp_apply, RingHom.map_det,
      RingHom.mapMatrix_apply, glue_map_infComp, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have h₂ (v : HeightOneSpectrum (𝓞 K)) :
      ((Matrix.GeneralLinearGroup.det A : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 v =
        algebraMap K (v.adicCompletion K) (minors U (ff v)) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hA, ← finComp_apply, RingHom.map_det,
      RingHom.mapMatrix_apply, glue_map_finComp, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [GlobalNumberFields.coe_ideleNorm, NumberField.mulHeight_eq hU, ← FinitePlace.finprod_comp_mk]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [InfinitePlace.coe_ideleInfiniteCoord, h₁,
      InfinitePlace.completionNormalizedAbsValue_algebraMap]
    exact congrArg (· ^ w.mult) (iSup_minors_eq w.1 (hfi w)).symm
  · refine finprod_congr fun v => ?_
    rw [HeightOneSpectrum.coe_ideleFiniteCoord, h₂, FinitePlace.norm_algebraMap_adicCompletion]
    exact (iSup_minors_eq _ (hff v)).symm

end Dominating

/-! ### From the local inequalities to the heights -/

/-- The global inequality from the local ones: if `a w ≤ R √(b w)` at the infinite places and
`a' v ≤ b' v` at the finite places, the product of the `a`, with the weights of the Weil height,
is at most `R` times the product of the `b`, with the weights of the height of a Hermitian
bundle. -/
theorem rpow_prod_le_of_local {ι κ : Type*} [Fintype ι] {d : ℝ} (hd : 0 < d) (mult : ι → ℕ)
    (hmult : ∑ w, (mult w : ℝ) = d) {a b : ι → ℝ} {a' b' : κ → ℝ} {R : ℝ} (hR : 0 < R)
    (ha : ∀ w, 0 ≤ a w) (hb : ∀ w, 0 ≤ b w) (hab : ∀ w, a w ≤ R * √(b w))
    (ha' : ∀ v, 0 ≤ a' v) (hab' : ∀ v, a' v ≤ b' v) (hfa' : a'.HasFiniteMulSupport)
    (hfb' : b'.HasFiniteMulSupport) :
    ((∏ w, a w ^ mult w) * ∏ᶠ v, a' v) ^ (1 / d) ≤
      R * ((∏ w, b w ^ ((mult w : ℝ) / (2 * d))) * ∏ᶠ v, b' v ^ (1 / d)) := by
  have hb' : ∀ v, 0 ≤ b' v := fun v => (ha' v).trans (hab' v)
  have h1 : (∏ w, a w ^ mult w) * ∏ᶠ v, a' v ≤ (∏ w, (R * √(b w)) ^ mult w) * ∏ᶠ v, b' v :=
    mul_le_mul (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (ha w) _)
      fun w _ => pow_le_pow_left₀ (ha w) (hab w) _) (finprod_le_finprod₀ hfa' ha' hfb' hab')
      (finprod_nonneg ha') (Finset.prod_nonneg fun w _ => by positivity)
  have h2 (w : ι) : ((R * √(b w)) ^ mult w) ^ (1 / d) =
      R ^ ((mult w : ℝ) / d) * b w ^ ((mult w : ℝ) / (2 * d)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow hR.le (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (hb w)]
    congr 2
    · ring
    · ring
  have h3 : ∏ w, R ^ ((mult w : ℝ) / d) = R := by
    rw [← Real.rpow_sum_of_pos hR, ← Finset.sum_div, hmult, div_self hd.ne', Real.rpow_one]
  refine (Real.rpow_le_rpow (mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (ha w) _)
    (finprod_nonneg ha')) h1 (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (Finset.prod_nonneg fun w _ => by positivity) (finprod_nonneg hb'),
    ← Real.finsetProd_rpow _ _ (fun w _ => by positivity), Real.finprod_rpow hfb' hb']
  simp_rw [h2]
  rw [Finset.prod_mul_distrib, h3, mul_assoc]

/-- A matrix with entries of absolute value at most `1` and `r` columns multiplies the Euclidean
norm of a vector by at most `√r`, if the result is measured by its largest entry. -/
theorem iSup_norm_mulVec_le_sqrt {F : Type*} [NormedField F] {m r : ℕ}
    (N : Matrix (Fin m) (Fin r) F) (hN : ∀ i j, ‖N i j‖ ≤ 1) (z : Fin r → F) :
    ⨆ i, ‖(N *ᵥ z) i‖ ≤ √r * √(∑ j, ‖z j‖ ^ 2) := by
  refine Real.iSup_le (fun i => ?_) (by positivity)
  have h1 : ‖(N *ᵥ z) i‖ ≤ ∑ j, ‖z j‖ := by
    rw [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hN i j)
  have h2 : (∑ j, ‖z j‖) ^ 2 ≤ r * ∑ j, ‖z j‖ ^ 2 := by
    simpa using _root_.sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖z j‖)
  rw [← Real.sqrt_mul (Nat.cast_nonneg r)]
  exact h1.trans (Real.le_sqrt_of_sq_le h2)

section Local

variable {L : Type} [Field L] [NumberField L] [Algebra K L]

omit [NumberField K] [NumberField L] in
theorem norm_algebraMap_infinite (w : InfinitePlace L) (c : K) :
    ‖algebraMap L w.Completion (algebraMap K L c)‖ = (w.comap (algebraMap K L)).1 c := by
  rw [InfinitePlace.Completion.norm_algebraMap]
  rfl

theorem norm_algebraMap_finite_le_one (v : HeightOneSpectrum (𝓞 L)) {c : K}
    (h : (FinitePlace.mk (v.under (𝓞 K))).1 c ≤ 1) :
    ‖algebraMap L (v.adicCompletion L) (algebraMap K L c)‖ ≤ 1 := by
  rw [← adeleExtensionFiniteComponent_algebraMap (𝓞 K) K (𝓞 L) L v c,
    adeleExtensionFiniteComponent_apply, adeleExtension_snd, finiteAdeleExtension_apply]
  exact Valued.toNormedField.norm_le_one_iff.mpr
    (HeightOneSpectrum.adicCompletionExtension_mem_adicCompletionIntegers K L _ v
      ⟨_, (FinitePlace.mk_apply_le_one_iff_algebraMap_mem _ c).1 h⟩)

variable {m r : ℕ} (U : Matrix (Fin m) (Fin r) K)

omit [NumberField K] [NumberField L] in
/-- The rule of Cramer after a homomorphism `ψ` of `L` into a field: the vector `U y` is the
product of the matrix `U B⁻¹` and of `B y`, where `B` is a submatrix of `U` with a nonzero
determinant. -/
theorem map_mulVec_apply_eq {F : Type*} [Field F] (ψ : L →+* F) {g : Fin r → Fin m}
    (hg : minors U g ≠ 0) (y : Fin r → L) (i : Fin m) :
    ψ ((U.map (algebraMap K L) *ᵥ y) i) =
      ((U * (U.submatrix g id)⁻¹).map (ψ.comp (algebraMap K L)) *ᵥ
        ((U.submatrix g id).map (ψ.comp (algebraMap K L)) *ᵥ fun j => ψ (y j))) i := by
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, mul_inv_mul_submatrix U hg]
  simp [Matrix.mulVec, dotProduct]

omit [NumberField K] [NumberField L] in
theorem map_mulVec_ne_zero (hU : minors U ≠ 0) {y : Fin r → L} (hy : y ≠ 0) :
    U.map (algebraMap K L) *ᵥ y ≠ 0 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hU
  intro h
  have h1 : ((U.submatrix g id)⁻¹).map (algebraMap K L) *
      (U.submatrix g id).map (algebraMap K L) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : (U.submatrix g id).map (algebraMap K L) *ᵥ y = 0 :=
    funext fun k => congrFun h (g k)
  apply hy
  rw [← Matrix.one_mulVec y, ← h1, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]

end Local

/-! ### The heights -/

section Height

variable {L : Type} [Field L] [NumberField L] [Algebra K L] {m r : ℕ}

theorem hasFiniteMulSupport_iSup_norm_algebraMap {ι : Type*} [Finite ι] {x : ι → L}
    (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 L) =>
      ⨆ i, ‖algebraMap L (v.adicCompletion L) (x i)‖ := by
  convert (FinitePlace.hasFiniteMulSupport_iSup hx).comp_of_injective
    FinitePlace.equivHeightOneSpectrum.symm.injective
  simp only [Function.comp_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_algebraMap_adicCompletion, FinitePlace.mk_apply]

/-- If `A` has a left inverse over the adeles of `K` and `x ≠ 0`, then at all but finitely many
finite places of `L` the largest norm of an entry of `A x` is `1`. -/
theorem hasFiniteMulSupport_iSup_norm_mulVec {A C : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)}
    (hCA : C * A = 1) {x : Fin r → L} (hx : x ≠ 0) :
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
      ⨆ j, ‖algebraMap L (v.adicCompletion L) (x j)‖ = 1 :=
    hasFiniteMulSupport_iff_eventually_eq_one.1
      (hasFiniteMulSupport_iSup_norm_algebraMap hx)
  refine hasFiniteMulSupport_iff_eventually_eq_one.2 ((hA.and hC).and hx1 |>.mono ?_)
  rintro v ⟨⟨hAv, hCv⟩, hxv⟩
  set φ := adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v
  set u : Fin r → v.adicCompletion L := fun j => algebraMap L (v.adicCompletion L) (x j)
  have hCA' : C.map φ * A.map φ = 1 := by
    rw [← Matrix.map_mul, hCA, Matrix.map_one _ (map_zero _) (map_one _)]
  have hle := Matrix.iSup_norm_mulVec_le (A.map φ) hAv u
  have hge := Matrix.iSup_norm_mulVec_le (C.map φ) hCv (A.map φ *ᵥ u)
  rw [Matrix.mulVec_mulVec, hCA', Matrix.one_mulVec] at hge
  exact le_antisymm (hle.trans hxv.le) (hxv.symm.le.trans hge)

variable {U : Matrix (Fin m) (Fin r) K}
  {fi : InfinitePlace K → Fin r → Fin m} {ff : HeightOneSpectrum (𝓞 K) → Fin r → Fin m}

/-- If at every place the chosen minor has the largest absolute value, the absolute Weil height of
`U y` is at most `√r` times the height of `y` for the adele matrix of the chosen submatrices. -/
theorem logHeight_mulVec_le (hU : minors U ≠ 0)
    (hfi : ∀ (w : InfinitePlace K) g, w.1 (minors U g) ≤ w.1 (minors U (fi w)))
    (hff : ∀ v g, (FinitePlace.mk v).1 (minors U g) ≤ (FinitePlace.mk v).1 (minors U (ff v)))
    (A : GL (Fin r) (AdeleRing (𝓞 K) K))
    (hA : (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) = glue fi ff fun g => U.submatrix g id)
    {y : Fin r → L} (hy : y ≠ 0) :
    logHeight (U.map (algebraMap K L) *ᵥ y) / finrank ℚ L ≤
      Real.log (Matrix.adelicHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) y) +
        Real.log r / 2 := by
  set x := U.map (algebraMap K L) *ᵥ y with hxdef
  have hx : x ≠ 0 := map_mulVec_ne_zero U hU hy
  have hd : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have hr : 0 < r := by
    by_contra h
    obtain rfl : r = 0 := by omega
    exact hy (Subsingleton.elim _ _)
  have hinf (w : InfinitePlace L) : (⨆ i, w (x i)) ≤ √r * √(∑ i,
      ‖((A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)).map
        (adeleExtensionInfiniteComponent (𝓞 K) K (𝓞 L) L w) *ᵥ
          fun j => algebraMap L w.Completion (y j)) i‖ ^ 2) := by
    have hg := minors_ne_zero_of_isMax hU _ (hfi (w.comap (algebraMap K L)))
    have e (i : Fin m) : w (x i) = ‖((U * (U.submatrix (fi (w.comap (algebraMap K L))) id)⁻¹).map
        ((algebraMap L w.Completion).comp (algebraMap K L)) *ᵥ
        ((A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)).map
          (adeleExtensionInfiniteComponent (𝓞 K) K (𝓞 L) L w) *ᵥ
            fun j => algebraMap L w.Completion (y j))) i‖ := by
      rw [← InfinitePlace.Completion.norm_algebraMap, map_mulVec_apply_eq U _ hg, hA,
        glue_map_adeleExtensionInfiniteComponent]
    simp_rw [e]
    refine iSup_norm_mulVec_le_sqrt _ (fun i j => ?_) _
    rw [Matrix.map_apply, RingHom.comp_apply, norm_algebraMap_infinite]
    exact abv_mul_inv_submatrix_le_one _ (hfi _) i j
  have hfin (v : HeightOneSpectrum (𝓞 L)) : (⨆ i, ‖algebraMap L (v.adicCompletion L) (x i)‖) ≤
      ⨆ i, ‖((A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)).map
        (adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v) *ᵥ
          fun j => algebraMap L (v.adicCompletion L) (y j)) i‖ := by
    have hg := minors_ne_zero_of_isMax hU _ (hff (v.under (𝓞 K)))
    have e (i : Fin m) : ‖algebraMap L (v.adicCompletion L) (x i)‖ =
        ‖((U * (U.submatrix (ff (v.under (𝓞 K))) id)⁻¹).map
        ((algebraMap L (v.adicCompletion L)).comp (algebraMap K L)) *ᵥ
        ((A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)).map
          (adeleExtensionFiniteComponent (𝓞 K) K (𝓞 L) L v) *ᵥ
            fun j => algebraMap L (v.adicCompletion L) (y j))) i‖ := by
      rw [map_mulVec_apply_eq U _ hg, hA, glue_map_adeleExtensionFiniteComponent]
    simp_rw [e]
    refine Matrix.iSup_norm_mulVec_le _ (fun i j => ?_) _
    rw [Matrix.map_apply, RingHom.comp_apply]
    exact norm_algebraMap_finite_le_one v (abv_mul_inv_submatrix_le_one _ (hff _) i j)
  have hCA : ((A⁻¹ : GL (Fin r) (AdeleRing (𝓞 K) K)) : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) *
      (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have key := rpow_prod_le_of_local hd (fun w : InfinitePlace L => w.mult)
    (by exact_mod_cast congrArg (Nat.cast (R := ℝ)) (InfinitePlace.sum_mult_eq (K := L)))
    (Real.sqrt_pos.2 (Nat.cast_pos.2 hr))
    (fun w => Real.iSup_nonneg fun i => apply_nonneg w (x i))
    (fun w => Finset.sum_nonneg fun i _ => sq_nonneg _) hinf
    (fun v => Real.iSup_nonneg fun i => norm_nonneg _) hfin
    (hasFiniteMulSupport_iSup_norm_algebraMap hx) (hasFiniteMulSupport_iSup_norm_mulVec hCA hy)
  have hmul : mulHeight x = (∏ w : InfinitePlace L, (⨆ i, w (x i)) ^ w.mult) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 L), ⨆ i, ‖algebraMap L (v.adicCompletion L) (x i)‖ := by
    rw [NumberField.mulHeight_eq hx, ← FinitePlace.finprod_comp_mk]
    simp_rw [FinitePlace.norm_algebraMap_adicCompletion]
  rw [← hmul, ← Matrix.adelicHeight_eq_mulVec] at key
  have hpos : 0 < mulHeight x := zero_lt_one.trans_le (one_le_mulHeight x)
  have hpos' : 0 < mulHeight x ^ (1 / (finrank ℚ L : ℝ)) := Real.rpow_pos_of_pos hpos _
  have hH : 0 < Matrix.adelicHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) y :=
    lt_of_not_ge fun h => absurd (key.trans
      (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)) (not_le.2 hpos')
  calc logHeight x / finrank ℚ L = Real.log (mulHeight x ^ (1 / (finrank ℚ L : ℝ))) := by
        rw [Real.log_rpow hpos, logHeight_eq_log_mulHeight]
        ring
    _ ≤ Real.log (√r *
          Matrix.adelicHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) y) :=
        Real.log_le_log hpos' key
    _ = _ := by
        rw [Real.log_mul (Real.sqrt_pos.2 (Nat.cast_pos.2 hr)).ne' hH.ne',
          Real.log_sqrt (Nat.cast_nonneg r)]
        ring

end Height

/-- The bundle of the dominating coordinates: for a matrix `U` over a number field `K` with `r`
independent columns there is an invertible matrix `A` of size `r` over the adeles of `K` whose
height is the Plücker height of `U`, and such that the absolute Weil height of `U y` is at most
`√r` times the height of `y` for `A`, for all nonzero vectors `y` over finite extensions of `K`. -/
theorem exists_dominating {K : Type} [Field K] [NumberField K] {m r : ℕ}
    (U : Matrix (Fin m) (Fin r) K) (hU : minors U ≠ 0) :
    ∃ A : GL (Fin r) (AdeleRing (𝓞 K) K),
      Real.log ((GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det A) : ℝ) ^
        ((finrank ℚ K : ℝ)⁻¹)) = logHeight (minors U) / finrank ℚ K ∧
      ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (y : Fin r → L), y ≠ 0 →
        logHeight (U.map (algebraMap K L) *ᵥ y) / finrank ℚ L ≤
          Real.log (Matrix.adelicHeight (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 K) K)) y) +
            Real.log r / 2 := by
  classical
  choose fi hfi using fun w : InfinitePlace K => exists_isMax_minors hU w.1
  choose ff hff using fun v : HeightOneSpectrum (𝓞 K) => exists_isMax_minors hU (FinitePlace.mk v).1
  have h1 : glue fi ff (fun g => U.submatrix g id) * glue fi ff (fun g => (U.submatrix g id)⁻¹) =
      1 :=
    glue_mul_glue _ _ _ _ (fun w => submatrix_mul_inv U (minors_ne_zero_of_isMax hU _ (hfi w)))
      fun v => submatrix_mul_inv U (minors_ne_zero_of_isMax hU _ (hff v))
  let A : GL (Fin r) (AdeleRing (𝓞 K) K) := ⟨_, _, h1, mul_eq_one_comm.1 h1⟩
  refine ⟨A, ?_, fun L _ _ _ y hy => logHeight_mulVec_le hU hfi hff A rfl hy⟩
  rw [ideleNorm_det_eq_mulHeight hU hfi hff A rfl,
    Real.log_rpow (zero_lt_one.trans_le (one_le_mulHeight _)), logHeight_eq_log_mulHeight]
  ring

end P0102
