module

public import Formalized.P0096.Lang.IntrinsicCriterion

/-!
# Birational morphisms and general type of the function field

Use the common dense open formulation of birationality in the statement
of the geometric Lang theorem. Properness is needed for the model criterion,
but the pullback of function fields is already an isomorphism without it.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace P0096.RatioCriterion

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

/-- The hypothesis on a morphism in OAI.NumberTheory.Vojta.Birat. -/
abbrev Birat (f : X ⟶ Y) : Prop :=
  ∃ (U : Scheme.{0}) (i : U ⟶ X),
    IsOpenImmersion i ∧ IsDominant i ∧ IsOpenImmersion (i ≫ f) ∧ IsDominant (i ≫ f)

/-- A dense open immersion is birational. -/
theorem birat_of_isOpenImmersion [IsOpenImmersion f] [IsDominant f] : Birat f :=
  ⟨X, 𝟙 X, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The usual stronger condition for modifications, an isomorphism over
a dense open with dense preimage, supplies the same input. -/
theorem birat_of_isIso_restrict (U : Y.Opens) (hU : Dense (U : Set Y))
    (hfU : Dense (f ⁻¹ᵁ U : Set X)) [IsIso (f ∣_ U)] : Birat f := by
  have := AlgebraicGeometry.Opens.isDominant_ι hU
  refine ⟨_, (f ⁻¹ᵁ U).ι, inferInstance, AlgebraicGeometry.Opens.isDominant_ι hfU, ?_, ?_⟩
  · rw [← morphismRestrict_ι]
    infer_instance
  · rw [← morphismRestrict_ι]
    infer_instance

theorem isDominant_of_birat (hf : Birat f) : IsDominant f := by
  obtain ⟨U, i, _, _, _, _⟩ := hf
  exact IsDominant.of_comp i f

variable [IsIntegral X] [IsIntegral Y]

/-- On the common open, both pullbacks are isomorphisms. Cancel the pullback
from the source to obtain the isomorphism for the original morphism. -/
theorem isIso_functionFieldMap_of_birat (hf : Birat f) [IsDominant f] :
    IsIso f.functionFieldMap := by
  obtain ⟨U, i, _, _, _, _⟩ := hf
  have : Nonempty U := i.denseRange.nonempty
  have : IsIntegral U := isIntegral_of_isOpenImmersion i
  exact IsIso.of_isIso_fac_right (i.functionFieldMap_comp f).symm

variable (k : Type) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [f.IsOver (Spec (.of k))]

/-- Pullback by a birational morphism, with its action on constants fixed by
the given structure maps. -/
def biratFunctionFieldEquiv (hf : Birat f) : Y.functionField ≃ₐ[k] X.functionField := by
  have := isDominant_of_birat f hf
  have := isIso_functionFieldMap_of_birat f hf
  refine AlgEquiv.ofCommutes f.functionFieldEquiv fun c ↦ ?_
  rw [f.functionFieldEquiv_apply]
  exact f.functionFieldMap_algebraMap k c

theorem biratFunctionFieldEquiv_apply (hf : Birat f) [IsDominant f]
    (a : Y.functionField) :
    biratFunctionFieldEquiv f k hf a = f.functionFieldMap a := by
  have := isIso_functionFieldMap_of_birat f hf
  exact f.functionFieldEquiv_apply a

theorem generalType_iff_birat [CharZero k] (hf : Birat f) :
    GeneralType k Y.functionField ↔ GeneralType k X.functionField :=
  generalType_algEquiv (biratFunctionFieldEquiv f k hf)

/-- The source of a resolution supplies the smooth proper model of the
target function field. The target itself may be singular. -/
theorem generalType_iff_birat_model [CharZero k] (hf : Birat f)
    [Smooth (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))] :
    GeneralType k Y.functionField ↔ ModelRatioCondition k X :=
  generalType_iff_of_model (biratFunctionFieldEquiv f k hf)

end P0096.RatioCriterion
