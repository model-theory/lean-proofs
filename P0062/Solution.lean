module

public import Formalized.P0062

/-!
# An NSOP₁ theory without the existence axiom

The theorems of `P0062.Challenge` with their proofs. The definitions come from
`Formalized.Common.SameType`, `Formalized.Common.Forking` and `Formalized.Common.MorleySequence`,
and the proofs from `Formalized.P0062`. The comparison of the two files checks that the definitions
there and those in `P0062.Challenge` are the same.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

namespace P0062

theorem exists_nsop1_not_hasExistence :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNSOP1 ∧
      ¬ T.HasExistence :=
  exists_isNSOP1_not_hasExistence

theorem not_forall_nsop1_hasExistence :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsNSOP1 → T.HasExistence :=
  answer

theorem exists_nsop1_forall_typeForks :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNSOP1 ∧
      ∀ (M : Type) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M), 0 < m →
        L.TypeForks a ∅ ∅ :=
  exists_isNSOP1_forall_typeForks

end P0062
