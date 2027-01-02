module

public import Formalized.P0082

/-!
# A NIP field without a nontrivial henselian valuation

The theorems of `P0082.Challenge` with their proofs. The definitions come from
`Formalized.Common.IndependenceProperty`. The proofs come from `Formalized.P0082`.
-/

@[expose] public section

namespace P0082

open FirstOrder

theorem exists_nip_not_henselian :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsNIP ∧ ¬ IsSepClosed K ∧ ¬ IsRealClosed K ∧
        ∀ O : ValuationSubring K, HenselianLocalRing O → O = ⊤ := by
  obtain ⟨K, i₁, i₂, i₃, -, hs, hK⟩ := exists_nip_field
  exact ⟨K, i₁, i₂, i₃, hs, hK⟩

theorem not_forall_nip_henselian :
    ¬ ∀ (K : Type) [Field K] [Infinite K],
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsNIP → IsSepClosed K ∨ IsRealClosed K ∨
        ∃ O : ValuationSubring K, O ≠ ⊤ ∧ HenselianLocalRing O :=
  answer

end P0082
