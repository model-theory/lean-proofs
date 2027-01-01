module

public import Formalized.P0033

/-!
# An expansion of the standard model of arithmetic without conservative extensions

The theorems of `P0033.Challenge` with their proofs. The definitions come from
`Formalized.Common.PeanoMathlib.Defs`, `Formalized.Common.PeanoMathlib.SetLang` and
`Formalized.P0033.Defs`, and the proofs from `Formalized.P0033` and the files that it imports.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0033

open Cardinal

universe u

theorem exists_arithmeticallyClosed_forall_not_isConservative :
    ∃ S : Set (Set ℕ), PA.ArithmeticallyClosed S ∧ #S = ℵ₁ ∧
      ∀ (N : Type u) [(PA.lang.sum (PA.setLang S)).Structure N]
        (j : ℕ ↪ₑ[PA.lang.sum (PA.setLang S)] N),
        ¬ Function.Surjective j → ¬ PA.IsConservative j :=
  answer

theorem exists_forall_not_isConservative_of_le {κ : Cardinal.{0}} (h₁ : ℵ₁ ≤ κ) (hκ : κ ≤ 𝔠) :
    ∃ S : Set (Set ℕ), PA.ArithmeticallyClosed S ∧ #S = κ ∧
      ∀ (N : Type u) [(PA.lang.sum (PA.setLang S)).Structure N]
        (j : ℕ ↪ₑ[PA.lang.sum (PA.setLang S)] N),
        ¬ Function.Surjective j → ¬ PA.IsConservative j :=
  exists_forall_not_isConservative h₁ hκ

end P0033
