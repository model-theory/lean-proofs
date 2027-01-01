module

public import Formalized.P0110

/-!
# A countably categorical supersimple theory without stable forking

The theorems of `P0110.Challenge` with their proofs. The definitions come from
`Formalized.Common.SameType`, `Formalized.Common.Forking`, `Formalized.Common.Supersimple`,
`Formalized.Common.StableForking` and `Formalized.Vendor.PaperLib.ModelTheory.Stability`, and the
proofs from `Formalized.P0110`. The comparison of the two files checks that the definitions there
and those in `P0110.Challenge` are the same.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

namespace P0110

/-- A language without function symbols and with finitely many relation symbols has finitely many
symbols. -/
private theorem finite_symbols {L : Language.{0, 0}} (h₁ : L.IsRelational)
    (h₂ : Finite (Σ n, L.Relations n)) : Finite L.Symbols := by
  have (n : ℕ) : IsEmpty (L.Functions n) := h₁ n
  exact inferInstanceAs (Finite ((Σ n, L.Functions n) ⊕ Σ n, L.Relations n))

theorem not_forall_finite_rank_hasStableForking :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsSupersimple →
      T.HasFiniteSURank → T.HasStableForking :=
  question_4_7.1

theorem not_forall_categorical_hasStableForking :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ → T.IsComplete →
      Cardinal.Categorical.{0, 0, 0} ℵ₀ T → T.IsSimple → T.HasStableForking :=
  question_4_7.2

theorem exists_categorical_finite_rank_not_hasStableForking :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.IsRelational ∧ Finite L.Symbols ∧ T.IsComplete ∧
      Cardinal.Categorical.{0, 0, 0} ℵ₀ T ∧ T.IsSupersimple ∧ T.HasFiniteSURank ∧
      ¬ T.HasStableForking := by
  obtain ⟨L, T, h₁, h₂, h₃, -, h₄, -, h₅, h₆, h₇⟩ := main
  exact ⟨L, T, h₁, finite_symbols h₁ h₂, h₃, h₄, h₅, h₆, h₇⟩

theorem exists_two_elements_without_stable_formula :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.IsRelational ∧ Finite L.Symbols ∧ T.IsComplete ∧
      Cardinal.Categorical.{0, 0, 0} ℵ₀ T ∧ T.IsSupersimple ∧
      (∀ (M : Type) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M) (C : Set M),
        ¬ L.SURankGE (200 * m + 1) a C) ∧
      ∃ (M : Type) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T) (a b : M),
        L.TypeForks (fun _ : Fin 1 => a) {b} ∅ ∧
        ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)),
          φ.Realize (Sum.elim (fun _ => a) fun _ => b) → φ.Forks (fun _ => b) ∅ →
            T.HasOrderProperty φ := by
  obtain ⟨L, T, h₁, h₂, h₃, -, h₄, h₅, -, h₆, h₇⟩ := exists_theory
  exact ⟨L, T, h₁, finite_symbols h₁ h₂, h₃, h₄, h₅, h₆, h₇⟩

end P0110
