module

public import Formalized.P0096.Lang.LangExceptional
public import Formalized.P0096.Lang.LangSource

/-! # Geometric Lang in the function field formulation of P0096 -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry

namespace P0096.RatioCriterion

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
  [X.Over (Spec (.of k))]

/-- The comparison holds even for singular proper integral varieties. -/
theorem generalType_iff_logGeneral [IsProper (X ↘ Spec (.of k))] :
    GeneralType k X.functionField ↔ LogGeneral (X ↘ Spec (.of k)) ∅ :=
  generalType_iff_logGeneral_of_resolution (empty_resolution _)

theorem positiveProjectiveGeometricLang : ProjectiveModel.PositiveProjectiveGeometricLang := by
  intro K _ _ _ Z _ _ hZ hgen
  have := (isProjective_iff_isProjectiveOver K).mpr hZ
  have := IsProjective.isProper (Z ↘ Spec (.of K))
  obtain ⟨ho, hn⟩ := open_of_logGeneral (Z ↘ Spec (.of K))
    (generalType_iff_logGeneral.mp hgen)
  refine ⟨⟨_, ho⟩, hn, ?_⟩
  intro Y _ _ _ i _ _ hd hx
  obtain ⟨x, hi, hx⟩ := hx
  exact generalType_of_notMem_badUnion i hd hi hx

/-- Geometric Lang for tuples, including all specializations. -/
theorem geometricLang : P0096.GeometricLang :=
  ProjectiveModel.geometricLang_of_positive_projective positiveProjectiveGeometricLang

end P0096.RatioCriterion
