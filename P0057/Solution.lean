module

public import Formalized.P0057

/-!
# The Ellis group of a definably amenable NIP group

The theorems of `P0057.Challenge` with their proofs. The definitions come from
`Formalized.Common.IndependenceProperty`, `Formalized.Common.Monster` and `Formalized.P0057.Defs`,
that of saturated structures comes from TauCeti, and the proofs come from `Formalized.P0057`. The
comparison of the two files checks that the definitions there and those in `P0057.Challenge` are the
same.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language Set

namespace P0057

universe u v w

variable {L : Language.{u, v}} {T : L.Theory} {κ : Cardinal.{w}} {U : Type w} [L.Structure U]
  {n : ℕ} {X : Set (Fin n → U)} [Group X] {M : L.ElementarySubstructure U}

theorem ellisGroup_isomorphic (hT : T.IsNIP) [Nonempty U] [U ⊨ T] (hκ : κ.IsStrongLimit)
    (hκ' : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ) (hU : L.IsMonster κ U) (hM : #M < κ)
    (hX : IsDefinableGroup L X (M : Set U)) (hX' : IsDefinablyAmenable L X)
    {F : Set (ExternalType X M)} (hF : IsMinimalFlow F) {e : ExternalType X M} (he : e ∈ F)
    (hee : IsProduct e e e) :
    ∃ _ : (connectedComponent L X κ).Normal, ∃ π : ellisGroup F e ≃ X ⧸ connectedComponent L X κ,
      (∀ p g, Realizes g p.1 → π p = g) ∧
        ∀ p q r, IsProduct p.1 q.1 r.1 → π r = π p * π q :=
  answer hT hκ hκ' hL hU hM hX hX' hF he hee

theorem realization_and_product (hκ : ℵ₀ ≤ κ) (hU : L.IsSaturated κ U) (hM : #M < κ)
    (hX : IsDefinableGroup L X (M : Set U)) (p q : ExternalType X M) :
    (∃ g, Realizes g p) ∧ ∃ r, IsProduct p q r ∧ (∀ r', IsProduct p q r' → r' = r) ∧
      ∀ F : Set (ExternalType X M), IsMinimalFlow F → ∀ e, p ∈ ellisGroup F e →
        q ∈ ellisGroup F e → r ∈ ellisGroup F e :=
  exists_realizes_and_isProduct hκ hU hM hX p q

theorem minimalFlow_and_idempotent (hκ : ℵ₀ ≤ κ) (hU : L.IsSaturated κ U) (hM : #M < κ)
    (hX : IsDefinableGroup L X (M : Set U)) :
    (∃ F : Set (ExternalType X M), IsMinimalFlow F) ∧
      ∀ F : Set (ExternalType X M), IsMinimalFlow F → ∃ e ∈ F, IsProduct e e e :=
  exists_isMinimalFlow_and_isProduct_self hκ hU hM hX

theorem smallest_subgroup (hT : T.IsNIP) [Nonempty U] [U ⊨ T] (hκ : κ.IsStrongLimit) (hκ' : ℵ₀ < κ)
    (hL : lift.{w} L.card < lift.{max u v} κ) (hU : L.IsMonster κ U) (hM : #M < κ)
    (hX : IsDefinableGroup L X (M : Set U)) (hX' : IsDefinablyAmenable L X) :
    IsTypeDefinable L X κ (connectedComponent L X κ : Set X) ∧
      #(X ⧸ connectedComponent L X κ) < κ :=
  isTypeDefinable_connectedComponent hT hκ hκ' hL hU hM hX hX'

end P0057
