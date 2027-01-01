module

public import TauCeti.NumberTheory.Height.Adelic.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Norm
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import TauCeti.Algebra.BigOperators.Finprod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The height of a Hermitian adelic bundle does not depend on the field

Let `K` be a number field and let `A` be a matrix over the adeles of `K`. For a vector `y` with
coordinates in a finite extension `L` of `K` the height `Matrix.adelicHeight A y` is a product over
the places of `L`. This file proves that this number is the same in every larger number field
(`P0102.adelicHeight_algebraMap_tower`: at the infinite places the completions are isometric and
the multiplicities above a place add up to the degree; at the finite places the norm is raised to
the local degree, and the local degrees above a place add up to the degree), so that the height
is a function on the vectors with coordinates in an algebraic extension `Ω` of `K`
(`P0102.algHeight`).

The field `K` itself can be replaced by a finite extension `E`: the matrix `A` is mapped to the
adeles of `E` (`P0102.baseChange`), the heights of the vectors do not change
(`P0102.adelicHeight_baseChange`), and the height of the bundle, which is the idele norm of the
determinant to the power `1 / [K : ℚ]`, does not change (`P0102.ideleNorm_det_baseChange`).
-/

@[expose] public section

open IsDedekindDomain Module NumberField TauCeti
open scoped Matrix

namespace P0102

/-- An intermediate field of finite degree over a number field is a number field. -/
instance {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] : NumberField E :=
  NumberField.of_module_finite K E

section extension

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {ι : Type*} [Fintype ι]

/-- The product over the infinite places of `L` of the Euclidean norms of a family of adeles of `K`,
with the exponents of the height over `L`, is the same product over the infinite places of `K`. -/
theorem prod_infinite_adeleExtension (u : ι → AdeleRing (𝓞 K) K) :
    ∏ w : InfinitePlace L, (∑ i, ‖(adeleExtension (𝓞 K) K (𝓞 L) L (u i)).1 w‖ ^ 2) ^
        ((w.mult : ℝ) / (2 * finrank ℚ L)) =
      ∏ v : InfinitePlace K, (∑ i, ‖(u i).1 v‖ ^ 2) ^ ((v.mult : ℝ) / (2 * finrank ℚ K)) := by
  have hK : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have hKL : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have h0 (v : InfinitePlace K) : 0 ≤ ∑ i, ‖(u i).1 v‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h (w : InfinitePlace L) : (∑ i, ‖(adeleExtension (𝓞 K) K (𝓞 L) L (u i)).1 w‖ ^ 2) ^
      ((w.mult : ℝ) / (2 * finrank ℚ L)) =
      ((fun v : InfinitePlace K => (∑ i, ‖(u i).1 v‖ ^ 2) ^ ((1 : ℝ) / (2 * finrank ℚ L)))
        (w.comap (algebraMap K L))) ^ w.mult := by
    simp only [adeleExtension_fst, infiniteAdeleExtension_apply, AbsoluteValue.Completion.norm_map]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (h0 _)]
    congr 1
    ring
  rw [Finset.prod_congr rfl fun w _ => h w]
  refine (InfinitePlace.prod_comap_pow_mult (K := K) (L := L)
    fun v : InfinitePlace K => (∑ i, ‖(u i).1 v‖ ^ 2) ^ ((1 : ℝ) / (2 * finrank ℚ L))).trans ?_
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (h0 _), ← finrank_mul_finrank ℚ K L]
  congr 1
  push_cast
  field_simp

/-- A nonzero real power of a nonnegative number is `1` only for the number `1`. -/
private theorem rpow_eq_one_iff_of_nonneg {t a : ℝ} (ht : 0 ≤ t) (ha : a ≠ 0) :
    t ^ a = 1 ↔ t = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, Real.one_rpow]⟩
  rw [← Real.rpow_rpow_inv ht ha, h, Real.one_rpow]

open scoped AdicCompletionExtension in
omit [Fintype ι] in
/-- At a finite place `w` of `L` the largest norm of a family of adeles of `K` is the largest norm
at the place of `K` below `w`, to the power of the local degree. -/
theorem iSup_norm_adeleExtension (u : ι → AdeleRing (𝓞 K) K) (w : HeightOneSpectrum (𝓞 L)) :
    ⨆ i, ‖(adeleExtension (𝓞 K) K (𝓞 L) L (u i)).2 w‖ =
      (⨆ i, ‖(u i).2 (w.under (𝓞 K))‖) ^
        finrank ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L) := by
  have : Module.Finite ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L) :=
    finite_of_valuativeExtension _ _
  rw [Real.iSup_pow_of_ne_zero (fun _ => norm_nonneg _) finrank_pos.ne']
  simp only [adeleExtension_snd, finiteAdeleExtension_apply,
    HeightOneSpectrum.norm_adicCompletionExtension]

open scoped AdicCompletionExtension in
omit [Fintype ι] in
/-- The product over the finite places of `L` above a place `v` of `K` of the largest norms of a
family of adeles of `K`, with the exponent of the height over `L`, is the factor at `v` of the
height over `K`. -/
theorem finprod_fibre_adeleExtension (u : ι → AdeleRing (𝓞 K) K) (v : HeightOneSpectrum (𝓞 K)) :
    ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v},
        (⨆ i, ‖(adeleExtension (𝓞 K) K (𝓞 L) L (u i)).2 w.val‖) ^ ((1 : ℝ) / finrank ℚ L) =
      (⨆ i, ‖(u i).2 v‖) ^ ((1 : ℝ) / finrank ℚ K) := by
  classical
  have hK : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have hKL : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have h0 : 0 ≤ ⨆ i, ‖(u i).2 v‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  let e : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v} ≃
      {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} :=
    Equiv.subtypeEquivRight fun w =>
      ⟨fun hw => hw ▸ inferInstance, fun hw => HeightOneSpectrum.asIdeal_injective hw.over.symm⟩
  let _ : Fintype {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} :=
    Fintype.ofFinite _
  have h : ∏ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
      ((⨆ i, ‖(u i).2 v‖) ^ ((1 : ℝ) / finrank ℚ L)) ^
        finrank (v.adicCompletion K) (w.val.adicCompletion L) =
      (⨆ i, ‖(u i).2 v‖) ^ ((1 : ℝ) / finrank ℚ K) := by
    rw [Finset.prod_pow_eq_pow_sum, v.sum_finrank_adicCompletion_of_finite, ← Real.rpow_natCast,
      ← Real.rpow_mul h0, ← finrank_mul_finrank ℚ K L]
    congr 1
    push_cast
    field_simp
  rw [← h, ← finprod_eq_prod_of_fintype, ← finprod_comp_equiv e]
  refine finprod_congr ?_
  rintro ⟨w, hw⟩
  have hw' : w.under (𝓞 K) = v := hw
  subst v
  rw [iSup_norm_adeleExtension, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0,
    ← Real.rpow_mul h0, mul_comm]
  rfl

open scoped AdicCompletionExtension in
omit [Fintype ι] in
/-- The product over the finite places of `L` of the largest norms of a family of adeles of `K`,
with the exponent of the height over `L`, is the same product over the finite places of `K`. If
infinitely many factors are different from `1`, both products are `1` by convention. -/
theorem finprod_finite_adeleExtension (u : ι → AdeleRing (𝓞 K) K) :
    ∏ᶠ w : HeightOneSpectrum (𝓞 L),
        (⨆ i, ‖(adeleExtension (𝓞 K) K (𝓞 L) L (u i)).2 w‖) ^ ((1 : ℝ) / finrank ℚ L) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), (⨆ i, ‖(u i).2 v‖) ^ ((1 : ℝ) / finrank ℚ K) := by
  have hK : (1 : ℝ) / finrank ℚ K ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.2 finrank_pos.ne')
  have hL : (1 : ℝ) / finrank ℚ L ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.2 finrank_pos.ne')
  have h0 (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ ⨆ i, ‖(u i).2 v‖ :=
    Real.iSup_nonneg fun _ => norm_nonneg _
  have hsupp : Function.mulSupport (fun w : HeightOneSpectrum (𝓞 L) =>
      (⨆ i, ‖(adeleExtension (𝓞 K) K (𝓞 L) L (u i)).2 w‖) ^ ((1 : ℝ) / finrank ℚ L)) =
      HeightOneSpectrum.under (𝓞 K) ⁻¹' Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) =>
        (⨆ i, ‖(u i).2 v‖) ^ ((1 : ℝ) / finrank ℚ K)) := by
    ext w
    have : Module.Finite ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L) :=
      finite_of_valuativeExtension _ _
    rw [Set.mem_preimage, Function.mem_mulSupport, Function.mem_mulSupport, Ne, Ne,
      iSup_norm_adeleExtension, rpow_eq_one_iff_of_nonneg (pow_nonneg (h0 _) _) hL,
      rpow_eq_one_iff_of_nonneg (h0 _) hK, pow_eq_one_iff_of_nonneg (h0 _) finrank_pos.ne']
  by_cases hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) =>
      (⨆ i, ‖(u i).2 v‖) ^ ((1 : ℝ) / finrank ℚ K)).Finite
  · have hfin' : (Function.mulSupport fun w : HeightOneSpectrum (𝓞 L) =>
        (⨆ i, ‖(adeleExtension (𝓞 K) K (𝓞 L) L (u i)).2 w‖) ^ ((1 : ℝ) / finrank ℚ L)).Finite := by
      rw [hsupp]
      have h := HeightOneSpectrum.tendsto_under_cofinite_of_isFractionRing (𝓞 K) (𝓞 L) K L
        hfin.compl_mem_cofinite
      rwa [Filter.mem_map, Filter.mem_cofinite, ← Set.preimage_compl, compl_compl] at h
    rw [← TauCeti.finprod_fiberwise (HeightOneSpectrum.under (𝓞 K)) _ hfin']
    exact finprod_congr fun v => finprod_fibre_adeleExtension u v
  · rw [finprod_of_infinite_mulSupport hfin, finprod_of_infinite_mulSupport]
    rw [hsupp]
    exact Set.Infinite.preimage hfin fun v _ => HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v

/-- The height of a vector `y` over `L` for a matrix `A` over the adeles of `K`, written with the
adeles `∑ j, A i j * y j` of `L`. -/
theorem adelicHeight_eq_adele {ι' : Type*} [Fintype ι'] (A : Matrix ι' ι (AdeleRing (𝓞 K) K))
    (y : ι → L) :
    Matrix.adelicHeight A y =
      (∏ w : InfinitePlace L, (∑ i, ‖(∑ j, adeleExtension (𝓞 K) K (𝓞 L) L (A i j) *
          algebraMap L (AdeleRing (𝓞 L) L) (y j)).1 w‖ ^ 2) ^
            ((w.mult : ℝ) / (2 * finrank ℚ L))) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 L), (⨆ i, ‖(∑ j, adeleExtension (𝓞 K) K (𝓞 L) L (A i j) *
          algebraMap L (AdeleRing (𝓞 L) L) (y j)).2 v‖) ^ ((1 : ℝ) / finrank ℚ L) := by
  have h1 (i : ι') (w : InfinitePlace L) :
      (∑ j, adeleExtension (𝓞 K) K (𝓞 L) L (A i j) * algebraMap L (AdeleRing (𝓞 L) L) (y j)).1 w =
        ∑ j, (adeleExtension (𝓞 K) K (𝓞 L) L (A i j)).1 w * algebraMap L w.Completion (y j) :=
    map_sum ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))
      (fun j => adeleExtension (𝓞 K) K (𝓞 L) L (A i j) * algebraMap L (AdeleRing (𝓞 L) L) (y j)) _
  have h2 (i : ι') (v : HeightOneSpectrum (𝓞 L)) :
      (∑ j, adeleExtension (𝓞 K) K (𝓞 L) L (A i j) * algebraMap L (AdeleRing (𝓞 L) L) (y j)).2 v =
        ∑ j, (adeleExtension (𝓞 K) K (𝓞 L) L (A i j)).2 v *
          algebraMap L (v.adicCompletion L) (y j) :=
    map_sum ((RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _))
      (fun j => adeleExtension (𝓞 K) K (𝓞 L) L (A i j) * algebraMap L (AdeleRing (𝓞 L) L) (y j)) _
  simp only [Matrix.adelicHeight_def, h1, h2]

end extension

section tower

variable {K L L' : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field L']
  [NumberField L'] [Algebra K L]
variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The height of a vector with coordinates in `L` is the same in every finite extension `L'` of
`L`. -/
theorem adelicHeight_algebraMap_tower [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) (y : ι → L) :
    Matrix.adelicHeight A (algebraMap L L' ∘ y) = Matrix.adelicHeight A y := by
  have h (i : ι') : ∑ j, adeleExtension (𝓞 K) K (𝓞 L') L' (A i j) *
      algebraMap L' (AdeleRing (𝓞 L') L') ((algebraMap L L' ∘ y) j) =
      adeleExtension (𝓞 L) L (𝓞 L') L' (∑ j, adeleExtension (𝓞 K) K (𝓞 L) L (A i j) *
        algebraMap L (AdeleRing (𝓞 L) L) (y j)) := by
    simp only [map_sum, map_mul, adeleExtension_algebraMap, Function.comp_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← RingHom.congr_fun (adeleExtension_comp (𝓞 K) K (𝓞 L) L (𝓞 L') L') (A i j)]
    rfl
  rw [adelicHeight_eq_adele A y, adelicHeight_eq_adele A (algebraMap L L' ∘ y)]
  simp only [h]
  rw [prod_infinite_adeleExtension, finprod_finite_adeleExtension]

/-- The height of a vector does not change under a homomorphism of extensions of `K`. -/
theorem adelicHeight_comp_algHom [Algebra K L'] (A : Matrix ι' ι (AdeleRing (𝓞 K) K))
    (f : L →ₐ[K] L') (y : ι → L) :
    Matrix.adelicHeight A (f ∘ y) = Matrix.adelicHeight A y := by
  let _ : Algebra L L' := f.toRingHom.toAlgebra
  have : IsScalarTower K L L' := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  exact adelicHeight_algebraMap_tower A y

variable (L) in
/-- The invertible matrix over the adeles of a finite extension `L` of `K` that is given by an
invertible matrix over the adeles of `K`. -/
noncomputable def baseChange [DecidableEq ι] (A : GL ι (AdeleRing (𝓞 K) K)) :
    GL ι (AdeleRing (𝓞 L) L) :=
  Matrix.GeneralLinearGroup.map (adeleExtension (𝓞 K) K (𝓞 L) L) A

/-- The heights of the vectors do not change if the bundle is defined over a finite extension. -/
theorem adelicHeight_baseChange [DecidableEq ι] [Algebra L L'] [Algebra K L']
    [IsScalarTower K L L'] (A : GL ι (AdeleRing (𝓞 K) K)) (y : ι → L') :
    Matrix.adelicHeight (baseChange L A : Matrix ι ι (AdeleRing (𝓞 L) L)) y =
      Matrix.adelicHeight (A : Matrix ι ι (AdeleRing (𝓞 K) K)) y := by
  have h (a : AdeleRing (𝓞 K) K) : adeleExtension (𝓞 L) L (𝓞 L') L'
      (adeleExtension (𝓞 K) K (𝓞 L) L a) = adeleExtension (𝓞 K) K (𝓞 L') L' a :=
    RingHom.congr_fun (adeleExtension_comp (𝓞 K) K (𝓞 L) L (𝓞 L') L') a
  simp only [Matrix.adelicHeight_def, baseChange, Matrix.GeneralLinearGroup.map_apply, h]

/-- The height of the bundle does not change if the bundle is defined over a finite extension. -/
theorem ideleNorm_det_baseChange [DecidableEq ι] (A : GL ι (AdeleRing (𝓞 K) K)) :
    (GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det (baseChange L A)) : ℝ) ^
        ((finrank ℚ L : ℝ)⁻¹) =
      (GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det A) : ℝ) ^
        ((finrank ℚ K : ℝ)⁻¹) := by
  have h : Matrix.GeneralLinearGroup.det (baseChange L A) =
      GlobalNumberFields.ideleExtension K L (Matrix.GeneralLinearGroup.det A) := by
    refine Units.ext ?_
    rw [GlobalNumberFields.coe_ideleExtension, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]
    rfl
  have hK : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have hKL : (0 : ℝ) < finrank K L := Nat.cast_pos.2 finrank_pos
  rw [h, GlobalNumberFields.ideleNorm_ideleExtension, Units.val_pow_eq_pow_val, NNReal.coe_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _), ← finrank_mul_finrank ℚ K L,
    Nat.cast_mul, mul_inv, ← mul_assoc, mul_comm (finrank K L : ℝ), mul_assoc,
    mul_inv_cancel₀ hKL.ne', mul_one]

end tower

section algebraic

variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]
variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

instance (x : ι → Ω) : FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y

/-- The height of a vector with coordinates in an algebraic extension `Ω` of `K`: the height over
the number field that is generated by the coordinates. -/
noncomputable def algHeight (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) (x : ι → Ω) : ℝ :=
  Matrix.adelicHeight A
    (fun i => (⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin K (Set.range x)))

/-- The height of a vector with coordinates in `Ω` can be computed in every number field that
contains the coordinates. -/
theorem algHeight_comp_algHom {L : Type*} [Field L] [NumberField L] [Algebra K L]
    (A : Matrix ι' ι (AdeleRing (𝓞 K) K)) (f : L →ₐ[K] Ω) (y : ι → L) :
    algHeight A (f ∘ y) = Matrix.adelicHeight A y := by
  have hle : (IntermediateField.adjoin K (Set.range (f ∘ y))).toSubalgebra ≤ f.range := by
    have h : IntermediateField.adjoin K (Set.range (f ∘ y)) ≤ f.fieldRange := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨y i, rfl⟩
    exact h
  let g : IntermediateField.adjoin K (Set.range (f ∘ y)) →ₐ[K] L :=
    ((AlgEquiv.ofInjectiveField f).symm : f.range →ₐ[K] L).comp (Subalgebra.inclusion hle)
  have hg (i : ι) : g ⟨(f ∘ y) i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ = y i := by
    change (AlgEquiv.ofInjectiveField f).symm ((AlgEquiv.ofInjectiveField f) (y i)) = y i
    exact (AlgEquiv.ofInjectiveField f).symm_apply_apply (y i)
  rw [algHeight, ← adelicHeight_comp_algHom A g]
  exact congrArg _ (funext hg)

omit [NumberField K] in
/-- Finitely many elements of `Ω` lie in an intermediate field of finite degree over `K`. -/
theorem exists_intermediateField {κ : Type*} [Finite κ] (x : κ → Ω) :
    ∃ (E : IntermediateField K Ω) (_ : FiniteDimensional K E) (y : κ → E),
      x = fun i => (y i : Ω) :=
  ⟨IntermediateField.adjoin K (Set.range x),
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y,
    fun i => ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩, rfl⟩

/-- The height does not change if a vector is multiplied by a nonzero number. -/
theorem algHeight_smul [DecidableEq ι] (A : GL ι (AdeleRing (𝓞 K) K)) (x : ι → Ω) {a : Ω}
    (ha : a ≠ 0) : algHeight (A : Matrix ι ι (AdeleRing (𝓞 K) K)) (a • x) =
      algHeight (A : Matrix ι ι (AdeleRing (𝓞 K) K)) x := by
  obtain ⟨E, _, z, hz⟩ := exists_intermediateField (K := K) (Sum.elim x fun _ : Unit => a)
  have hx : x = E.val ∘ fun i => z (.inl i) := funext fun i => congrFun hz (.inl i)
  have ha' : a = E.val (z (.inr ())) := congrFun hz (.inr ())
  have h : a • x = E.val ∘ (z (.inr ()) • fun i => z (.inl i)) := by
    rw [hx, ha']
    rfl
  rw [h, algHeight_comp_algHom, hx, algHeight_comp_algHom]
  exact Matrix.GeneralLinearGroup.adelicHeight_smul A _ fun h0 => ha (by rw [ha', h0, map_zero])

/-- The heights of the vectors with coordinates in `Ω` do not change if the bundle is defined over
an intermediate field `E` of finite degree. -/
theorem algHeight_baseChange [DecidableEq ι] (E : IntermediateField K Ω) [FiniteDimensional K E]
    (A : GL ι (AdeleRing (𝓞 K) K)) (x : ι → Ω) :
    algHeight (baseChange E A : Matrix ι ι (AdeleRing (𝓞 E) E)) x =
      algHeight (A : Matrix ι ι (AdeleRing (𝓞 K) K)) x := by
  have h : x = ((IntermediateField.adjoin E (Set.range x)).val.restrictScalars K) ∘
      fun i => (⟨x i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩ :
        IntermediateField.adjoin E (Set.range x)) := rfl
  conv_rhs => rw [h, algHeight_comp_algHom]
  exact adelicHeight_baseChange A _

end algebraic

end P0102
