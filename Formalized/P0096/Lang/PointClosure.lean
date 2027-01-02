module

public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# Function fields of reduced point closures

The function field at the generic point of the reduced closure of a point
is the residue field of the original point, over the base field. The
description is compatible with restriction to an affine open chart.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace P0096.ProjectiveModel

variable (k : Type) [Field k] {X Y : Scheme.{0}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))]

/-- At the generic point the residue homomorphism is a base field isomorphism. -/
def genericResidueEquiv (X : Scheme.{0}) [X.Over (Spec (.of k))] [IsIntegral X] :
    X.functionField ≃ₐ[k] X.residueField (genericPoint X) :=
  AlgEquiv.ofCommutes
    (e := RingEquiv.ofBijective (X.residue (genericPoint X)).hom
      ⟨RingHom.injective _, X.residue_surjective _⟩) fun c ↦ by
    change X.residue (genericPoint X) (algebraMap k X.functionField c) = _
    rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply,
      Scheme.baseRingToStalk_apply, Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      Scheme.baseRingToFunctionField_apply]

/-- Residue-field pullback along an immersion, as a base algebra equivalence. -/
def immersionResidueEquiv (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsImmersion f] (y : Y) :
    X.residueField (f y) ≃ₐ[k] Y.residueField y :=
  AlgEquiv.ofCommutes (e := (asIso (f.residueFieldMap y)).commRingCatIsoToRingEquiv)
    (f.residueFieldMap_algebraMap k y)

/-- The ideal sheaf of the reduced closure of a point. -/
abbrev pointIdeal {X : Scheme.{0}} (x : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩

theorem pointIdeal_range {X : Scheme.{0}} (x : X) :
    Set.range (pointIdeal x).subschemeι = closure {x} := by
  rw [Scheme.IdealSheafData.range_subschemeι,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

/-- The reduced closure of a point has function field its residue field. -/
def pointClosureEquiv (x : X) :
    (pointIdeal x).subscheme.functionField ≃ₐ[k] X.residueField x := by
  let Z := (pointIdeal x).subscheme
  let i := (pointIdeal x).subschemeι
  have h : i (genericPoint Z) = x :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton x
  let e (u v : X) (hu : u = v) : X.residueField u ≃ₐ[k] X.residueField v := by
    subst v
    exact AlgEquiv.refl
  exact ((genericResidueEquiv k Z).trans (immersionResidueEquiv k i (genericPoint Z)).symm).trans
    (e _ _ h)


/-- Every point of a projective scheme is the image of the generic point of an
integral projective closed subscheme with its prescribed residue field. -/
theorem exists_pointClosure [X.IsProjectiveOver k] (x : X) :
    ∃ (Z : Scheme.{0}) (_ : Z.Over (Spec (.of k))) (_ : IsIntegral Z)
      (_ : Z.IsProjectiveOver k) (i : Z ⟶ X), IsClosedImmersion i ∧
        i.IsOver (Spec (.of k)) ∧ Set.range i = closure {x} ∧ i (genericPoint Z) = x ∧
        Nonempty (Z.functionField ≃ₐ[k] X.residueField x) :=
  ⟨(pointIdeal x).subscheme, inferInstance, inferInstance, inferInstance,
    (pointIdeal x).subschemeι, inferInstance, inferInstance, pointIdeal_range x,
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton x,
    ⟨pointClosureEquiv k x⟩⟩

variable {A : Type} [CommRing A] [Algebra k A]

/-- On an affine chart, the function field of the closure of any point is
the residue field of the corresponding prime of the coordinate ring. -/
def affinePointClosureEquiv (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ X ↘ Spec (.of k) = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (x : PrimeSpectrum A) :
    (pointIdeal (j x)).subscheme.functionField ≃ₐ[k] x.asIdeal.ResidueField :=
  (pointClosureEquiv k (j x)).trans <| by
    have e := j.residueFieldAlgEquivOfIsOpenImmersion (CommRingCat.ofHom (algebraMap k A)) hj.symm x
    have h : (CommRingCat.ofHom (algebraMap k A)).hom.toAlgebra = ‹Algebra k A› :=
      Algebra.algebra_ext _ _ fun _ ↦ rfl
    dsimp only at e
    rw [h] at e
    exact e

theorem exists_affinePointClosure [X.IsProjectiveOver k]
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ X ↘ Spec (.of k) = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (x : PrimeSpectrum A) :
    ∃ (Z : Scheme.{0}) (_ : Z.Over (Spec (.of k))) (_ : IsIntegral Z)
      (_ : Z.IsProjectiveOver k) (i : Z ⟶ X), IsClosedImmersion i ∧
        i.IsOver (Spec (.of k)) ∧ Set.range i = closure {j x} ∧ i (genericPoint Z) = j x ∧
        Nonempty (Z.functionField ≃ₐ[k] x.asIdeal.ResidueField) :=
  ⟨(pointIdeal (j x)).subscheme, inferInstance, inferInstance, inferInstance,
    (pointIdeal (j x)).subschemeι, inferInstance, inferInstance, pointIdeal_range (j x),
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton (j x),
    ⟨affinePointClosureEquiv k j hj x⟩⟩

end P0096.ProjectiveModel
