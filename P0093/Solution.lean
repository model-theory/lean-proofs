module

public import Formalized.P0093
public import Formalized.P0096

/-!
# A stable field that is not separably closed, from four theorems of algebraic geometry

The theorems of `P0093.Challenge` with their proofs. The definitions come from
`Formalized.Vendor.PaperLib.ModelTheory.Stability` and `Formalized.P0096.FunctionField`, and the
proofs from `Formalized.P0093`.
-/

@[expose] public section

namespace P0093

open FirstOrder P0096

theorem exists_stable_not_isSepClosed (h₁ : Additivity) (h₂ : GeometricLang)
    (h₃ : UniformPluricanonicalMaps) (h₄ : FiberedPowers) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsStable ∧ ¬ IsSepClosed K ∧
        {E : IntermediateField K (AlgebraicClosure K) | Module.finrank K E = 2}.Infinite :=
  exists_stable_field h₁ h₂ h₃ h₄

theorem not_forall_stable_isSepClosed (h₁ : Additivity) (h₂ : GeometricLang)
    (h₃ : UniformPluricanonicalMaps) (h₄ : FiberedPowers) :
    ¬ ∀ (K : Type) [Field K] [Infinite K],
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsStable → IsSepClosed K :=
  answer h₁ h₂ h₃ h₄

theorem generalType_iff_isAlgebraic {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] :
    GeneralType F E ↔ (⊤ : IntermediateField F E).FG ∧
      ∃ (d : ℕ) (c : Coordinates F E d) (m : ℕ), 0 < m ∧ Algebra.IsAlgebraic (c.formField m) E := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  exact generalType_iff_algebraic

theorem generalType_of_sq_eq {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] {x y : E}
    (hxy : y ^ 2 = x ^ 5 - 1) (hE : IntermediateField.adjoin F {x, y} = ⊤) : GeneralType F E :=
  generalType_curve hxy hE

theorem not_generalType_ratFunc (F : Type) [Field F] [CharZero F] :
    ¬ GeneralType F (RatFunc F) :=
  not_generalType_line F

end P0093
