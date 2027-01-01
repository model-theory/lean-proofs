module

public import Formalized.P0052

/-!
# VC-minimal theories have low VC-density

The theorems of `P0052.Challenge` with their proofs. The definitions come from
`Formalized.Common.VCMinimal`, and the proofs from `Formalized.P0052`. The comparison of the two
files checks that the definitions there and those in `P0052.Challenge` are the same.
-/

@[expose] public section

open FirstOrder

universe u v w u' v'

namespace P0052

theorem vcDensity_le_card_parameters {L : Language.{u, v}} {T : L.Theory} (hc : T.IsComplete)
    (hT : T.IsVCMinimal) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) :
    ∃ K : ℕ, ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Finset (Fin m → M)),
      A.Nonempty →
        {S : Set (Fin m → M) | ∃ b : Fin n → M, S = {a | a ∈ A ∧ φ.Realize (Sum.elim a b)}}.encard ≤
          K * A.card ^ n :=
  question_1_3 hc hT φ

theorem hasLowVCDensity {L : Language.{u, v}} {T : L.Theory} (hc : T.IsComplete)
    (hT : T.IsVCMinimal) : T.HasLowVCDensity :=
  hasLowVCDensity_of_isVCMinimal hc hT

theorem hasLowVCDensity_of_reduct {L : Language.{u, v}} {L' : Language.{u', v'}} (ι : L →ᴸ L')
    {T : L.Theory} {T' : L'.Theory} (hc : T.IsComplete)
    (h : ∀ σ : L.Sentence, T ⊨ᵇ σ ↔ T' ⊨ᵇ ι.onSentence σ) (hT' : T'.IsVCMinimal) :
    T.HasLowVCDensity :=
  hasLowVCDensity_of_isReduct hc h hT'

end P0052
