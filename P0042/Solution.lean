module

public import Formalized.P0042

/-!
# A simple theory without dependent dividing

The theorems of `P0042.Challenge` with their proofs. The definitions come from
`Formalized.Common.SameType`, `Formalized.Common.Forking`,
`Formalized.Common.IndependenceProperty` and `Formalized.P0042`, and the proofs from
`Formalized.P0042`. The comparison of the two files checks that the definitions there and those in
`P0042.Challenge` are the same.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe w

namespace P0042

theorem not_forall_ntp2_hasDependentDividing :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsNTP2 → HasDependentDividing T :=
  not_forall_isNTP2_hasDependentDividing

theorem exists_simple_not_hasDependentDividing :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsSimple ∧
      ¬ HasDependentDividing T :=
  ⟨_, Rounded.line.theory, Rounded.line.card_lang_le, Rounded.line.isComplete_theory,
    Rounded.line.isSimple_theory, not_hasDependentDividing⟩

theorem exists_simple_two_types_over_every_model :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsSimple ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T],
        ∃ (U : Type w) (_ : L.Structure U) (i : M ↪ₑ[L] U) (N : L.ElementarySubstructure U)
          (a a' : Fin 1 → U), Set.range i ⊆ N ∧
            L.TypeDivides a (N : Set U) (Set.range i) ∧
            ¬ L.TypeDivides a' (N : Set U) (Set.range i) ∧
            ∀ (n l : ℕ) (φ : L.Formula (Fin 1 ⊕ (Fin n ⊕ Fin l))) (c : Fin n → U) (d : Fin l → M),
              (∀ j, c j ∈ N) → ¬ HasIndependencePropertyOver φ d →
                (φ.Realize (Sum.elim a (Sum.elim c (i ∘ d))) ↔
                  φ.Realize (Sum.elim a' (Sum.elim c (i ∘ d)))) := by
  refine ⟨_, Rounded.line.theory, Rounded.line.card_lang_le, Rounded.line.isComplete_theory,
    Rounded.line.isSimple_theory, fun M _ _ _ => ?_⟩
  obtain ⟨U, _, i, N, a, a', hN, ha, ha', h⟩ := exists_two_types.{w, 0, 0} M
  exact ⟨U, inferInstance, i, N, fun _ => a, fun _ => a', hN, ha, ha',
    fun n l φ c d => h (Fin n) (Fin l) φ c d⟩

end P0042
