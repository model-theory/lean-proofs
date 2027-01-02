module

public import Formalized.P0154

/-!
# Projective clone homomorphisms and countable binary tests

The definitions in P0154.Challenge occur in Formalized.P0154.Clone and
Formalized.P0154. The proof uses the example constructed in Formalized.P0154.
-/

@[expose] public section

namespace P0154

open FirstOrder FirstOrder.Language

variable {L : Language.{0, 0}} [L.Structure ℕ]

theorem projective_counterexample :
    ∃ (L : Language.{0, 0}) (M : L.Structure ℕ), letI := M
      L.IsRelational ∧ Countable L.Symbols ∧
      Cardinal.aleph0.{0}.Categorical (L.completeTheory ℕ) ∧
      (∀ k, IsClosed {f : Inputs k → ℕ | 0 < k ∧ Preserves L f}) ∧
      Nonempty (ProjectionHom L) ∧ ¬∃ h : ProjectionHom L, h.IsContinuous :=
  _root_.P0154.answer

end P0154
