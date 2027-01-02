module

public import Formalized.P0096.Lang.DifferentialFrame
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField

/-!
# Valuative centers on a proper model

The stalk argument extends the proof for places of curves in
TauCeti.AlgebraicGeometry.Scheme.Place.Proper to arbitrary valuation
overrings of the base field, without any dimension restriction.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace P0096.RatioCriterion

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] [X.Over (Spec (.of k))]

theorem exists_center [UniversallyClosed (X ↘ Spec (.of k))]
    (V : ValuationSubring X.functionField)
    (hk : ∀ a : k, algebraMap k X.functionField a ∈ V) :
    ∃ x : X, ∀ (U : X.Opens) [Nonempty U], x ∈ U →
      ∀ s : Γ(X, U), X.germToFunctionField U s ∈ V := by
  let f : k →+* V := (algebraMap k X.functionField).codRestrict V hk
  let S : ValuativeCommSq (X ↘ Spec (.of k)) :=
    { R := V
      K := X.functionField
      i₁ := X.fromSpecStalk (genericPoint X)
      i₂ := Spec.map (CommRingCat.ofHom f)
      commSq := ⟨by
        rw [X.fromSpecStalk_genericPoint_comp_over (k := k), ← Spec.map_comp]
        rfl⟩ }
  have hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)) :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ (X ↘ Spec (.of k)) inferInstance).1
  obtain ⟨l, hl, -⟩ := (hex S).exists_lift.some
  let x : X := l (IsLocalRing.closedPoint V)
  refine ⟨x, fun U _ hx s ↦ ?_⟩
  have hg : Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
      X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
    X.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)
  have hmap : Scheme.stalkClosedPointTo l ≫ CommRingCat.ofHom (algebraMap V X.functionField) =
      CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField) := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk x), Spec.map_comp, Category.assoc, hg]
    dsimp only [x]
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact hl
  rw [← X.algebraMap_germ_eq_germToFunctionField hx]
  let a := X.presheaf.germ U x hx s
  have ha : algebraMap V X.functionField (Scheme.stalkClosedPointTo l a) =
      algebraMap (X.presheaf.stalk x) X.functionField a :=
    congrArg (fun g : X.presheaf.stalk x →+* X.functionField ↦ g a)
      (CommRingCat.hom_ext_iff.mp hmap)
  rw [← ha]
  exact (Scheme.stalkClosedPointTo l a).property

variable {I : Type} {d : ℕ}

theorem hasCenters_of_proper [UniversallyClosed (X ↘ Spec (.of k))]
    (C : I → Chart k X.functionField d)
    (U : I → X.Opens) [∀ i, Nonempty (U i)] (hU : ∀ x : X, ∃ i, x ∈ U i)
    (hring : ∀ i, (C i).ring = (X.germToFunctionField (U i)).hom.range) :
    HasCenters C := by
  intro V hV
  obtain ⟨x, hx⟩ := exists_center V hV.algebraMap_mem
  obtain ⟨i, hi⟩ := hU x
  refine ⟨i, ?_⟩
  rw [hring]
  rintro _ ⟨s, rfl⟩
  exact hx (U i) hi s

end P0096.RatioCriterion
