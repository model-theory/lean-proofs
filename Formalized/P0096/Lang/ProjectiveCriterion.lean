module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Polynomial
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Two presentations of projectivity over an affine base

The geometric Lang statement asks for a closed immersion into a product
with a polynomial projective space over ℤ. TauCeti uses a relative Proj of a
symmetric algebra. Identify the two after changing scalars from ℤ.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace P0096.RatioCriterion

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The hypothesis on a morphism in OAI.NumberTheory.Vojta.Projective. -/
abbrev Projective {X Y : Scheme.{0}} (π : X ⟶ Y) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule ι ℤ)),
    IsClosedImmersion (prod.lift π g)

variable (k : Type) [CommRing k]

/-- Polynomial projective space commutes with scalar extension from ℤ.
The first projection is precisely the given structure map. -/
theorem exists_polynomialProj_iso_prod (σ : Type) :
    ∃ e : Proj (MvPolynomial.homogeneousSubmodule σ k) ≅
        Spec (.of k) ⨯ Proj (MvPolynomial.homogeneousSubmodule σ ℤ),
      e.hom ≫ prod.fst = Proj (MvPolynomial.homogeneousSubmodule σ k) ↘ Spec (.of k) := by
  let A := MvPolynomial.homogeneousSubmodule σ ℤ
  let B := MvPolynomial.homogeneousSubmodule σ k
  let φ : A →+*ᵍ B :=
    { MvPolynomial.map (σ := σ) (algebraMap ℤ k) with
      map_mem := fun h ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (((MvPolynomial.mem_homogeneousSubmodule _ _).mp h).map _) }
  have hφ (r : ℤ) : φ (algebraMap ℤ (MvPolynomial σ ℤ) r) =
      algebraMap ℤ (MvPolynomial σ k) r := by simp
  have hb := Proj.isPullback_map_of_isBaseChange A φ hφ (by
    refine IsBaseChange.of_equiv
      (MvPolynomial.algebraTensorAlgEquiv (σ := σ) ℤ k).toLinearEquiv fun p ↦ ?_
    change MvPolynomial.algebraTensorAlgEquiv ℤ k _ = MvPolynomial.map (algebraMap ℤ k) p
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul])
  have hp : IsPullback prod.fst prod.snd (Spec.map (CommRingCat.ofHom (algebraMap ℤ k)))
      (Proj.toSpecCoeff A) := by
    rw [specZIsTerminal.hom_ext (Spec.map _) (specZIsTerminal.from _),
      specZIsTerminal.hom_ext (Proj.toSpecCoeff A) (specZIsTerminal.from _)]
    exact IsPullback.of_is_product' (prodIsProd _ _) specZIsTerminal
  refine ⟨IsPullback.isoIsPullback _ _ hb.flip hp, ?_⟩
  rw [Proj.over_polynomial]
  exact IsPullback.isoIsPullback_hom_fst _ _ hb.flip hp

variable {X : Scheme.{0}}

/-- Equivalence with the standard relative notion, for any affine base. -/
theorem projective_iff_isProjectiveOver [X.Over (Spec (.of k))] :
    Projective (X ↘ Spec (.of k)) ↔ X.IsProjectiveOver k := by
  constructor
  · rintro ⟨σ, _, g, _⟩
    obtain ⟨e, he⟩ := exists_polynomialProj_iso_prod k σ
    let f := prod.lift (X ↘ Spec (.of k)) g
    have : (f ≫ e.inv).IsOver (Spec (.of k)) := by
      constructor
      rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, prod.lift_fst]
    exact Scheme.IsProjectiveOver.of_isClosedImmersion k (f ≫ e.inv)
  · intro h
    obtain ⟨σ, _, f, _, hf⟩ :=
      Scheme.IsProjectiveOver.exists_isClosedImmersion_polynomial k (X := X)
    obtain ⟨e, he⟩ := exists_polynomialProj_iso_prod k σ
    refine ⟨σ, inferInstance, f ≫ e.hom ≫ prod.snd, ?_⟩
    have hfg : prod.lift (X ↘ Spec (.of k)) (f ≫ e.hom ≫ prod.snd) = f ≫ e.hom := by
      apply prod.hom_ext
      · rw [prod.lift_fst, Category.assoc, he, hf.comp_over]
      · rw [prod.lift_snd, Category.assoc]
    rw [hfg]
    infer_instance

theorem isProper_of_projective (π : X ⟶ Spec (.of k)) (h : Projective π) :
    IsProper π := by
  let : X.Over (Spec (.of k)) := ⟨π⟩
  have : X.IsProjectiveOver k := (projective_iff_isProjectiveOver k).mp h
  exact Scheme.IsProjectiveOver.isProper k

end P0096.RatioCriterion
