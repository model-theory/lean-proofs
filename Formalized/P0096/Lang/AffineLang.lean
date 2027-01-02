module

public import Formalized.P0096.Lang.IntrinsicCriterion
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# From points of affine spectra to polynomial specializations

Given a tuple a in a field extension of k, put A = k[a]. A specialization a'
determines a point of Spec A. Its residue field identifies over k with k(a'),
and D(f) tests the nonvanishing of a polynomial in a'. No algebraic closure
assumption is used for this construction.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

namespace P0096.RatioCriterion

variable (k : Type) [Field k] {E E' : Type} [Field E] [Field E']
  [Algebra k E] [Algebra k E'] {ι : Type} (a : ι → E) (a' : ι → E')

/-- Evaluate a polynomial in the subalgebra k[a]. -/
def coordEval : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (Set.range a) :=
  (aeval a).codRestrict _ fun p ↦ by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩

@[simp] theorem coordEval_coe (p : MvPolynomial ι k) :
    (coordEval k a p : E) = aeval a p := rfl

theorem coordEval_surjective : Function.Surjective (coordEval k a) := by
  rintro ⟨x, hx⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at hx
  obtain ⟨p, hp⟩ := hx
  exact ⟨p, Subtype.ext hp⟩

theorem coordEval_eq_zero (p : MvPolynomial ι k) :
    coordEval k a p = 0 ↔ aeval a p = 0 :=
  ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

theorem coordRing_finiteType [Finite ι] :
    Algebra.FiniteType k (Algebra.adjoin k (Set.range a)) :=
  .of_surjective _ (coordEval_surjective k a)

/-- The fraction field of k[a] is k(a), including the case of algebraic tuples. -/
def coordFractionEquiv :
    FractionRing (Algebra.adjoin k (Set.range a)) ≃ₐ[k]
      IntermediateField.adjoin k (Set.range a) :=
  IsFractionRing.algEquivOfAlgEquiv (AlgEquiv.refl : Algebra.adjoin k (Set.range a) ≃ₐ[k] _)

variable {k a a'}
  (h : ∀ p : MvPolynomial ι k, aeval a p = 0 → aeval a' p = 0)

/-- The polynomial equations allow evaluation at a' to descend to k[a]. -/
def specializeCoord : Algebra.adjoin k (Set.range a) →ₐ[k] Algebra.adjoin k (Set.range a') :=
  AlgHom.liftOfSurjective (coordEval k a) (coordEval_surjective k a) (coordEval k a')
    fun p hp ↦ (coordEval_eq_zero k a' p).mpr (h p ((coordEval_eq_zero k a p).mp hp))

@[simp] theorem specializeCoord_apply (p : MvPolynomial ι k) :
    specializeCoord h (coordEval k a p) = coordEval k a' p :=
  AlgHom.liftOfSurjective_apply ..

theorem specializeCoord_surjective : Function.Surjective (specializeCoord h) := by
  intro x
  obtain ⟨p, rfl⟩ := coordEval_surjective k a' x
  exact ⟨_, specializeCoord_apply h p⟩

def specializationPoint : PrimeSpectrum (Algebra.adjoin k (Set.range a)) :=
  ⟨RingHom.ker (specializeCoord h :
    Algebra.adjoin k (Set.range a) →+* Algebra.adjoin k (Set.range a')), RingHom.ker_isPrime _⟩

theorem specializationPoint_mem (p : MvPolynomial ι k) :
    specializationPoint h ∈ PrimeSpectrum.basicOpen (coordEval k a p) ↔ aeval a' p ≠ 0 := by
  change specializeCoord h (coordEval k a p) ≠ 0 ↔ _
  rw [specializeCoord_apply, ne_eq, coordEval_eq_zero]

theorem specializationPoint_ideal :
    (specializationPoint h).asIdeal = RingHom.ker (specializeCoord h :
      Algebra.adjoin k (Set.range a) →+* Algebra.adjoin k (Set.range a')) := rfl

section Quotient
variable {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (x : PrimeSpectrum A) (f : A →ₐ[k] B) (hf : Function.Surjective f)
  (hx : x.asIdeal = RingHom.ker (f : A →+* B))

def quotientAtEquiv : (A ⧸ x.asIdeal) ≃ₐ[k] B :=
  (Ideal.quotientEquivAlgOfEq k hx).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f) hf)

theorem quotientAtEquiv_mk (u : A) :
    quotientAtEquiv x f hf hx (Ideal.Quotient.mk _ u) = f u := by
  rw [quotientAtEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]
end Quotient

/-- The residue field at the point given by a' is k(a'). -/
def specializationResidueEquiv :
    (specializationPoint h).asIdeal.ResidueField ≃ₐ[k] IntermediateField.adjoin k (Set.range a') :=
  IsFractionRing.algEquivOfAlgEquiv
    (quotientAtEquiv _ _ (specializeCoord_surjective h) (specializationPoint_ideal h))

theorem specializationResidueEquiv_apply (p : MvPolynomial ι k) :
    (specializationResidueEquiv h (algebraMap _ _ (coordEval k a p)) : E') =
      aeval a' p := by
  rw [← Ideal.algebraMap_quotient_residueField_mk]
  unfold specializationResidueEquiv
  rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap, quotientAtEquiv_mk,
    specializeCoord_apply]
  rfl

/-- Every nonempty open contains a principal open defined by a polynomial
nonvanishing on the original tuple. -/
theorem exists_polynomial_basicOpen_subset
    {U : Set (PrimeSpectrum (Algebra.adjoin k (Set.range a)))} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ q : MvPolynomial ι k, aeval a q ≠ 0 ∧
      (PrimeSpectrum.basicOpen (coordEval k a q) : Set _) ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨_, ⟨u, rfl⟩, hxu, hu⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hU
  obtain ⟨q, rfl⟩ := coordEval_surjective k a u
  refine ⟨q, fun hq ↦ ?_, hu⟩
  exact (PrimeSpectrum.mem_basicOpen _ x).mp hxu
    ((coordEval_eq_zero k a q).mpr hq ▸ x.asIdeal.zero_mem)

/-- The geometric Lang assertion for affine integral varieties,
phrased directly in terms of all scheme points and their residue fields. -/
def AffineGeometricLang : Prop :=
  ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A], GeneralType k (FractionRing A) →
      ∃ U : Set (PrimeSpectrum A), IsOpen U ∧ U.Nonempty ∧
        ∀ x ∈ U, GeneralType k x.asIdeal.ResidueField

/-- Reduce the polynomial form of geometric Lang to its affine form.
The target field of a specialization need not be algebraically closed. -/
theorem geometricLang_of_affine (gl : AffineGeometricLang) : GeometricLang := by
  intro k E _ _ _ _ _ m a hgt
  have := coordRing_finiteType k a
  have hgen := (generalType_algEquiv (coordFractionEquiv k a)).mpr hgt
  obtain ⟨U, hU, hne, hpoints⟩ := gl k _ hgen
  obtain ⟨q, hq, hsub⟩ := exists_polynomial_basicOpen_subset hU hne
  refine ⟨q, hq, ?_⟩
  intro E' _ _ a' h hq'
  exact (generalType_algEquiv (specializationResidueEquiv h)).mp
    (hpoints _ (hsub ((specializationPoint_mem h q).mpr hq')))

end P0096.RatioCriterion
