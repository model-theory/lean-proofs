module

public import Formalized.P0096.Lang.CanonicalBundle
public import Formalized.P0096.Lang.ModelResolution
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Logarithmic.BundleProperties
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Logarithmic.SimpleCrossings
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Exceptional.LogGeneralType

/-! # The empty-boundary comparison on a resolution -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry

namespace P0096.RatioCriterion

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
  [X.Over (Spec (.of k))]

/-- The two definitions agree on every resolution with empty boundary. -/
theorem generalType_iff_resolution {V : Scheme.{0}} {f : V ⟶ X}
    (h : Resolves (X ↘ Spec (.of k)) ∅ f) :
    GeneralType k X.functionField ↔ Big (logCanonical (f ≫ X ↘ Spec (.of k)) (f ⁻¹' ∅)) := by
  let π := X ↘ Spec (.of k)
  let : V.Over (Spec (.of k)) := ⟨f ≫ π⟩
  have := h.integral
  have := h.projective
  have : Smooth (V ↘ Spec (.of k)) := h.snc.smooth
  have : IsProper (V ↘ Spec (.of k)) := IsProjective.isProper (f ≫ π)
  refine (generalType_algEquiv (biratFunctionFieldEquivOver π f h.birat)).trans ?_
  refine (generalType_iff_big_canonical (k := k) (X := V)).trans ?_
  rw [Set.preimage_empty]
  exact (logMeaning (V ↘ Spec (.of k))).empty.2.big_iff.symm

theorem generalType_iff_logGeneral_of_resolution
    (hex : ∃ (V : Scheme.{0}) (f : V ⟶ X), Resolves (X ↘ Spec (.of k)) ∅ f) :
    GeneralType k X.functionField ↔ LogGeneral (X ↘ Spec (.of k)) ∅ := by
  constructor
  · obtain ⟨V, f, h⟩ := hex
    exact fun hx => ⟨V, f, h, (generalType_iff_resolution h).mp hx⟩
  · rintro ⟨V, f, h, hbig⟩
    exact (generalType_iff_resolution h).mpr hbig

end P0096.RatioCriterion
