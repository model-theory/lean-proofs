module

public import Formalized.P0096.Lang.ProjectiveCriterion
public import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-!
# Internal projectivity and projectivity over an affine base
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace P0096.RatioCriterion

variable (k : Type) [CommRing k] {X : Scheme.{0}} [X.Over (Spec (.of k))]

theorem isProjective_iff_isProjectiveOver :
    IsProjective (X ↘ Spec (.of k)) ↔ X.IsProjectiveOver k := by
  constructor
  · exact fun h ↦ (projective_iff_isProjectiveOver k).mp h.embedding
  · exact fun h ↦ ⟨(projective_iff_isProjectiveOver k).mpr h⟩

end P0096.RatioCriterion
