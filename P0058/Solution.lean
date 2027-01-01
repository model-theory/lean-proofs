module

public import Formalized.P0058
import Formalized.Common.Rounded.Simple
import Formalized.Common.SimpleNSOP1

/-!
# A simple theory without stable Kim-forking over models

The theorems of `P0058.Challenge` with their proofs. The definitions come from
`Formalized.Common.SameType`, `Formalized.Common.Forking`, `Formalized.Common.InvariantTypes`,
`Formalized.Common.KimForking` and `Formalized.Common.Monster`, and from the library TauCeti
(saturated structures). The proofs come from `Formalized.P0058`. The comparison of the two files
checks that the definitions there and those in `P0058.Challenge` are the same.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe w

namespace P0058

theorem not_forall_nsop1_hasStableKimForking (κ : Cardinal.{0}) (hκ : ℵ₀ < κ) :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card < κ → T.IsComplete → T.IsNSOP1 →
      ∀ (𝕄 : Type) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T], L.IsMonster κ 𝕄 →
        L.HasStableKimForkingIn 𝕄 κ :=
  not_conjecture hκ

theorem exists_simple_not_hasStableKimForking :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsSimple ∧ T.IsNSOP1 ∧
      ∀ κ : Cardinal.{w}, ℵ₀ < κ →
        (∃ (𝕄 : Type w) (_ : L.Structure 𝕄) (_ : Nonempty 𝕄) (_ : 𝕄 ⊨ T), L.IsMonster κ 𝕄) ∧
        ∀ (𝕄 : Type w) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T], L.IsMonster κ 𝕄 →
          ¬ L.HasStableKimForkingIn 𝕄 κ := by
  refine ⟨_, Rounded.line.theory, Rounded.line.card_lang_le, Rounded.line.isComplete_theory,
    Rounded.line.isSimple_theory, Rounded.line.isSimple_theory.isNSOP1, fun κ hκ => ⟨?_, ?_⟩⟩
  · obtain ⟨𝕄, h⟩ := exists_isMonster κ
    exact ⟨𝕄, inferInstance, inferInstance, inferInstance, h⟩
  · exact fun 𝕄 _ _ _ h => not_hasStableKimForkingIn hκ h.isSaturated

theorem exists_simple_two_types_over_every_model :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsSimple ∧
      ∀ (κ : Cardinal.{w}) (𝕄 : Type w) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T], ℵ₀ < κ →
        L.IsMonster κ 𝕄 → ∀ M : L.ElementarySubstructure 𝕄, #M < κ →
          ∃ a a' b : Fin 1 → 𝕄,
            L.TypeKimForks a (M ∪ Set.range b) M ∧ ¬ L.TypeKimForks a' (M ∪ Set.range b) M ∧
            ∀ (n l : ℕ) (φ : L.Formula (Fin 1 ⊕ (Fin n ⊕ Fin l))) (d : Fin n → 𝕄) (c : Fin l → 𝕄),
              (∀ i, d i ∈ (M ∪ Set.range b : Set 𝕄)) → (∀ i, c i ∈ M) → φ.IsStableAt c →
                (φ.Realize (Sum.elim a (Sum.elim d c)) ↔
                  φ.Realize (Sum.elim a' (Sum.elim d c))) :=
  ⟨_, Rounded.line.theory, Rounded.line.card_lang_le, Rounded.line.isComplete_theory,
    Rounded.line.isSimple_theory, fun _ _ _ _ _ hκ h M hM => exists_points h.isSaturated hκ M hM⟩

end P0058
