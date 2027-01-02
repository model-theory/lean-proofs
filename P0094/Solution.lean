module

public import Formalized.P0094

/-!
# A simple field that is not pseudo-algebraically closed

The theorems of `P0094.Challenge` with their proofs. The definitions come from
`Formalized.Common.Forking` and `Formalized.P0089.Defs`. The proofs come from `Formalized.P0094`.
-/

@[expose] public section

namespace P0094

open FirstOrder

theorem exists_simple_not_isPAC :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsSimple ∧ ¬ P0089.IsPAC K := by
  obtain ⟨K, i₁, i₂, i₃, -, hs, hK⟩ := exists_simple_field
  exact ⟨K, i₁, i₂, i₃, hs, hK⟩

theorem not_forall_simple_isPAC :
    ¬ ∀ (K : Type) [Field K] [Infinite K],
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsSimple → P0089.IsPAC K :=
  answer

end P0094
