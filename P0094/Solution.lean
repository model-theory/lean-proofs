module

public import Formalized.P0094

/-!
# A simple field that is not pseudo-algebraically closed, from four theorems of algebraic geometry

The theorems of `P0094.Challenge` with their proofs. The definitions come from
`Formalized.Common.Forking`, `Formalized.P0089.Defs` and `Formalized.P0096.FunctionField`, and the
proofs from `Formalized.P0094`.
-/

@[expose] public section

namespace P0094

open FirstOrder P0096

theorem exists_simple_not_isPAC (h₁ : Additivity) (h₂ : GeometricLang)
    (h₃ : UniformPluricanonicalMaps) (h₄ : FiberedPowers) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsSimple ∧ ¬ P0089.IsPAC K := by
  obtain ⟨K, i₁, i₂, i₃, -, hs, hK⟩ := exists_simple_field h₁ h₂ h₃ h₄
  exact ⟨K, i₁, i₂, i₃, hs, hK⟩

theorem not_forall_simple_isPAC (h₁ : Additivity) (h₂ : GeometricLang)
    (h₃ : UniformPluricanonicalMaps) (h₄ : FiberedPowers) :
    ¬ ∀ (K : Type) [Field K] [Infinite K],
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsSimple → P0089.IsPAC K :=
  answer h₁ h₂ h₃ h₄

end P0094
