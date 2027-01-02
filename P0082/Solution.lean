module

public import Formalized.P0082

/-!
# A NIP field without a henselian valuation, from four theorems of algebraic geometry

The theorems of `P0082.Challenge` with their proofs. The definitions come from
`Formalized.Common.IndependenceProperty` and `Formalized.P0096.FunctionField`, and the proofs from
`Formalized.P0082`.
-/

@[expose] public section

namespace P0082

open FirstOrder P0096

theorem exists_nip_not_henselian (h₁ : Additivity) (h₂ : GeometricLang)
    (h₃ : UniformPluricanonicalMaps) (h₄ : FiberedPowers) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsNIP ∧ ¬ IsSepClosed K ∧ ¬ IsRealClosed K ∧
        ∀ O : ValuationSubring K, HenselianLocalRing O → O = ⊤ := by
  obtain ⟨K, i₁, i₂, i₃, -, hs, hK⟩ := exists_nip_field h₁ h₂ h₃ h₄
  exact ⟨K, i₁, i₂, i₃, hs, hK⟩

theorem not_forall_nip_henselian (h₁ : Additivity) (h₂ : GeometricLang)
    (h₃ : UniformPluricanonicalMaps) (h₄ : FiberedPowers) :
    ¬ ∀ (K : Type) [Field K] [Infinite K],
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsNIP → IsSepClosed K ∨ IsRealClosed K ∨
        ∃ O : ValuationSubring K, O ≠ ⊤ ∧ HenselianLocalRing O :=
  answer h₁ h₂ h₃ h₄

end P0082
