module

public import Formalized.P0096.Lang.BiratCriterion
public import Formalized.P0096.Lang.ProjectiveCriterion

/-!
# The model criterion for explicit structure morphisms

Fix the two base structures by the structure morphism of the target
and its composite with the birational morphism from the smooth model.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace P0096.RatioCriterion

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (π : Y ⟶ Spec (.of k)) (f : X ⟶ Y)

/-- Pullback with the structure maps given explicitly. -/
def biratFunctionFieldEquivOver (hb : Birat f) :
    letI : Y.Over (Spec (.of k)) := ⟨π⟩
    letI : X.Over (Spec (.of k)) := ⟨f ≫ π⟩
    Y.functionField ≃ₐ[k] X.functionField := by
  letI : Y.Over (Spec (.of k)) := ⟨π⟩
  letI : X.Over (Spec (.of k)) := ⟨f ≫ π⟩
  have : f.IsOver (Spec (.of k)) := ⟨rfl⟩
  exact biratFunctionFieldEquiv f k hb

variable [CharZero k]

theorem generalType_iff_of_proper_birat (hs : Smooth (f ≫ π))
    (hp : IsProper (f ≫ π)) (hb : Birat f) :
    letI : Y.Over (Spec (.of k)) := ⟨π⟩
    letI : X.Over (Spec (.of k)) := ⟨f ≫ π⟩
    GeneralType k Y.functionField ↔ ModelRatioCondition k X := by
  let : Y.Over (Spec (.of k)) := ⟨π⟩
  let : X.Over (Spec (.of k)) := ⟨f ≫ π⟩
  have : Smooth (X ↘ Spec (.of k)) := hs
  have : IsProper (X ↘ Spec (.of k)) := hp
  exact generalType_iff_of_model (biratFunctionFieldEquivOver π f hb)

theorem generalType_iff_of_projective_birat (hs : Smooth (f ≫ π))
    (hp : Projective (f ≫ π)) (hb : Birat f) :
    letI : Y.Over (Spec (.of k)) := ⟨π⟩
    letI : X.Over (Spec (.of k)) := ⟨f ≫ π⟩
    GeneralType k Y.functionField ↔ ModelRatioCondition k X :=
  generalType_iff_of_proper_birat π f hs (isProper_of_projective k _ hp) hb

end P0096.RatioCriterion
