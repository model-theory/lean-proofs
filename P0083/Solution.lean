module

public import Formalized.P0083
public import Formalized.P0083.SourceSplitting

/-!
# Short limit models can be isomorphic without tameness

The theorems of `P0083.Challenge` with their proofs. The definitions come from
`Formalized.Common.AEC` and `Formalized.Common.AECSuperstable`, and the proofs from
`Formalized.P0083`. The comparison of the two files checks that the definitions there and those in
`P0083.Challenge` are the same.

The theorems do not need the modules `Formalized.P0083.Source` and
`Formalized.P0083.SourceSplitting`. These modules contain the definitions for Galois types, as they
stand in the articles of Beard and Mazari-Armida, of Boney and Vasey, and of Boney and VanDieren,
and proofs that the answers to the two questions do not change if they are used
(`P0083.Source.statement_iff`, `P0083.Source.isSuperstable_iff`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Cardinal Ordinal

universe u

namespace P0083

theorem exists_limitModels_all_isomorphic (μ κ : Cardinal.{u}) (hμ : μ.IsRegular) (h0 : ℵ₀ ≤ κ)
    (hκ : κ ^ μ = κ) :
    ∃ (L : Language.{u, u}) (K : L.AEC) (I : K.IndependenceRelation κ),
      K.LS = κ ∧ Nonempty (K.Model κ) ∧ I.SatisfiesH ∧ I.NonforkingAmalgamation ∧
      I.localCharacterCardinal = Order.succ μ ∧
      (∀ (M : K.Model κ) (δ : Ordinal.{u}), Order.IsSuccLimit δ → δ < (Order.succ κ).ord →
        ∃ (N : K.Model κ) (f : M ↪[L] N), K.IsLimitModelOver κ δ f) ∧
      K.UniqueLimitModels κ ∧
      (∀ (δ₁ δ₂ : Ordinal.{u}) (N₁ N₂ : Type u) [L.Structure N₁] [L.Structure N₂],
        Order.IsSuccLimit δ₁ → Order.IsSuccLimit δ₂ →
        K.IsLimitModel κ δ₁ N₁ → K.IsLimitModel κ δ₂ N₂ → Nonempty (N₁ ≃[L] N₂)) ∧
      ∀ θ < κ, ¬ K.IsTame θ :=
  exists_aec_of_isRegular μ κ hμ h0 hκ

theorem not_forall_short_limitModels_not_isomorphic :
    ¬ ∀ (κ : Cardinal.{u}) (L : Language.{u, u}) (K : L.AEC) (I : K.IndependenceRelation κ),
        K.LS ≤ κ → I.SatisfiesH →
        ∀ δ₁ δ₂ : Ordinal.{u}, Order.IsSuccLimit δ₁ → Order.IsSuccLimit δ₂ →
          δ₁ < (Order.succ κ).ord → δ₂ < (Order.succ κ).ord →
          δ₁.cof < I.localCharacterCardinal → δ₁.cof ≠ δ₂.cof →
          ∀ (N₁ N₂ : Type u) [L.Structure N₁] [L.Structure N₂],
            K.IsLimitModel κ δ₁ N₁ → K.IsLimitModel κ δ₂ N₂ → IsEmpty (N₁ ≃[L] N₂) :=
  problem_4_15

theorem power_eq_self_of_lt_localCharacterCardinal {L : Language.{u, u}} {K : L.AEC}
    {κ : Cardinal.{u}} {I : K.IndependenceRelation κ} (hI : I.SatisfiesH) {μ : Cardinal.{u}}
    (hμ : μ.IsRegular) (h : μ < I.localCharacterCardinal) : κ ^ μ = κ :=
  power_eq_self hI hμ h

theorem exists_isomorphic_short_limitModels_iff {κ : Cardinal.{u}} (h0 : ℵ₀ ≤ κ)
    {δ₁ δ₂ : Ordinal.{u}} (h₁ : Order.IsSuccLimit δ₁) (h₂ : Order.IsSuccLimit δ₂)
    (h₁' : δ₁ < (Order.succ κ).ord) (h₂' : δ₂ < (Order.succ κ).ord) :
    (∃ (L : Language.{u, u}) (K : L.AEC) (I : K.IndependenceRelation κ) (N₁ N₂ : K.Model κ),
      K.LS ≤ κ ∧ I.SatisfiesH ∧ δ₁.cof < I.localCharacterCardinal ∧
      K.IsLimitModel κ δ₁ N₁ ∧ K.IsLimitModel κ δ₂ N₂ ∧ Nonempty (N₁ ≃[L] N₂)) ↔
      κ ^ δ₁.cof = κ :=
  exists_isomorphic_limitModels_iff h0 h₁ h₂ h₁' h₂'

theorem exists_uniqueLimitModels_not_isSuperstable (μ κ : Cardinal.{u}) (hμ : μ.IsRegular)
    (h0 : ℵ₀ ≤ κ) (hκ : κ ^ μ = κ) :
    ∃ (L : Language.{u, u}) (K : L.AEC), K.LS = κ ∧ K.Stable κ ∧ Nonempty (K.Model κ) ∧
      K.Amalgamation κ ∧ K.JointEmbedding κ ∧ K.NoMaximalModels κ ∧
      (∀ (M : K.Model κ) (δ : Ordinal.{u}), Order.IsSuccLimit δ → δ < (Order.succ κ).ord →
        ∃ (N : K.Model κ) (f : M ↪[L] N), K.IsLimitModelOver κ δ f) ∧
      K.UniqueLimitModels κ ∧ ¬ K.IsSuperstable κ ∧
      (∀ α : Cardinal.{u}, α.IsRegular → α ≤ κ → ∀ N₁ N₂ : K.Model κ,
        K.IsLimitModel κ α.ord N₁ → K.IsLimitModel κ κ.ord N₂ → Nonempty (N₁ ≃[L] N₂)) ∧
      K.splittingCardinal κ = Order.succ μ :=
  exists_aec_not_isSuperstable μ κ hμ h0 hκ

theorem not_forall_uniqueLimitModels_iff_isSuperstable :
    ¬ ∀ (κ : Cardinal.{u}) (L : Language.{u, u}) (K : L.AEC), K.LS ≤ κ → Nonempty (K.Model κ) →
      K.Amalgamation κ → K.JointEmbedding κ → K.NoMaximalModels κ → K.Stable κ →
      (K.UniqueLimitModels κ ↔ K.IsSuperstable κ) :=
  question_2_3_4

end P0083
