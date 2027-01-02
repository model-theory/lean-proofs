module

public import Formalized.P0096.Lang.PointClosure
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.AffineModel
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# A projective integral model containing the given affine variety

Take a projective presentation of an affine scheme of finite type. The
scheme-theoretic image of the resulting immersion is integral when the
source is integral, and the map to the image is a dense open immersion.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace P0096.ProjectiveModel

variable (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- An integral affine variety embeds as a dense open in an integral
closed subscheme of a finite polynomial projective space. -/
theorem exists_projectiveEmbedding :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of k))) (_ : IsIntegral X)
      (_ : X.IsProjectiveOver k) (j : Spec (.of A) ⟶ X),
      IsOpenImmersion j ∧ IsDominant j ∧
      j ≫ X ↘ Spec (.of k) = Spec.map (CommRingCat.ofHom (algebraMap k A)) ∧
      ∃ (σ : Type) (_ : Finite σ) (e : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)),
        IsClosedImmersion e ∧ e.IsOver (Spec (.of k)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : LocallyOfFiniteType f :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr ‹_›)
  obtain ⟨σ, _, P, j, e, hj, he⟩ := TauCeti.exists_projectiveClosedModel f
  let Q := Proj (MvPolynomial.homogeneousSubmodule σ k)
  let i : Spec (.of A) ⟶ Q := j.left ≫ e.left
  have hi : i ≫ Q ↘ Spec (.of k) = f := by
    change (j.left ≫ e.left) ≫ (Over.mk
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k))).hom = f
    rw [Category.assoc, Over.w e, Over.w j]
    rfl
  have : IsImmersion i := by unfold i; infer_instance
  have : QuasiCompact (i ≫ Q ↘ Spec (.of k)) := by rw [hi]; infer_instance
  have : QuasiCompact i := QuasiCompact.of_comp i (Q ↘ Spec (.of k))
  let o : i.image.Over (Spec (.of k)) := ⟨i.imageι ≫ Q ↘ Spec (.of k)⟩
  have : i.imageι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : i.image.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k i.imageι
  refine ⟨i.image, o, inferInstance, inferInstance, i.toImage, inferInstance, inferInstance, ?_,
    σ, inferInstance, i.imageι, inferInstance, inferInstance⟩
  change i.toImage ≫ i.imageι ≫ Q ↘ Spec (.of k) = f
  rw [Scheme.Hom.toImage_imageι_assoc, hi]

/-- The embedding identifies the function field of its target with
the fraction field of the original coordinate ring over the base. -/
theorem exists_projectiveModel :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of k))) (_ : IsIntegral X)
      (_ : X.IsProjectiveOver k) (j : Spec (.of A) ⟶ X),
      IsOpenImmersion j ∧ IsDominant j ∧
      j ≫ X ↘ Spec (.of k) = Spec.map (CommRingCat.ofHom (algebraMap k A)) ∧
      Nonempty (X.functionField ≃ₐ[k] FractionRing A) := by
  obtain ⟨X, o, _, _, j, _, _, hj, -⟩ := exists_projectiveEmbedding k A
  exact ⟨X, o, inferInstance, inferInstance, j, inferInstance, inferInstance, hj,
    ⟨j.functionFieldAlgEquivOfIsOpenImmersion hj (FractionRing A)⟩⟩

end P0096.ProjectiveModel
