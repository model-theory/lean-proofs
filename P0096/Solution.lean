module

public import Formalized.P0096

/-!
# Strictly `n`-dependent fields, from four theorems of algebraic geometry

The theorems of `P0096.Challenge` with their proofs. The definitions come from
`Formalized.P0096.Statement` and `Formalized.P0096.FunctionField`, and the proofs from
`Formalized.P0096`.
-/

@[expose] public section

namespace P0096

open FirstOrder

theorem exists_strictlyNDependent_field (h₁ : Additivity) (h₂ : GeometricLang)
    (h₃ : UniformPluricanonicalMaps) (h₄ : FiberedPowers) (n : ℕ) (hn : 2 ≤ n) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsNDependent n ∧
        ¬ (Language.ring.completeTheory K).IsNDependent (n - 1) :=
  main h₁ h₂ h₃ h₄ n hn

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

end P0096
