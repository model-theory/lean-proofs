module

public import Formalized.P0049

/-!
# Adler's conjecture on two-cardinal type-counting functions

The theorems of `P0049.Challenge` with their proofs. They are proved in `Formalized.P0049`. The
functions `f_T` are defined in `Formalized.P0049.Defs`, and simple theories, NIP theories and NTP₂
theories in `Formalized.Common.Forking` and in `Formalized.Common.IndependenceProperty`. The
comparison of the two files checks that the definitions there and those in `P0049.Challenge` are
the same.
-/

@[expose] public section

universe u v

open Cardinal FirstOrder FirstOrder.Language

namespace P0049

/-- **The first question**, Corollary 10.17 of Chernikov and Jiang. Under the generalized continuum
hypothesis there are only finitely many functions `f_T`, where `T` is a complete theory in a
countable language with infinite models. -/
theorem finitely_many_functions_of_gch
    (gch : ∀ c : Cardinal.{max u v}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) :
    {f : InfinitePairs.{max u v} → Cardinal.{max u v} | ∃ (L : Language.{u, v})
      (T : L.Theory), T.IsCountableComplete ∧ T.countingFunction = f}.Finite :=
  finite_setOf_countingFunction gch

/-- **The second question**, Corollary 10.18 of Chernikov and Jiang. There are complete theories
`T₁` and `T₂` in countable languages, with infinite models, such that `f_T₁ = f_T₂`, although `T₁`
is NTP₂ and `T₂` is not. -/
theorem exists_ntp2_not_ntp2_same_function :
    ∃ (L₁ L₂ : Language.{0, 0}) (T₁ : L₁.Theory) (T₂ : L₂.Theory),
      T₁.IsCountableComplete ∧ T₂.IsCountableComplete ∧ T₁.countingFunction = T₂.countingFunction ∧
        T₁.IsNTP2 ∧ ¬ T₂.IsNTP2 :=
  exists_countingFunction_eq

/-- **Theories that are neither simple nor NIP**, Proposition 10.15(7) of Chernikov and Jiang. For
such a theory `T` in a countable language, `f_T(κ, λ) = λ ^ κ` for all infinite cardinals
`κ ≤ λ`. -/
theorem function_eq_power {L : Language.{u, v}} {T : L.Theory} (hT : T.IsCountableComplete)
    (hS : ¬ T.IsSimple) (hN : ¬ T.IsNIP) : T.countingFunction = fun p => p.1.2 ^ p.1.1 :=
  countingFunction_eq_power hT hS hN

/-- **Simple theories.** If the theory `T` in a countable language is simple, then `f_T` is one of
the five functions in `P0049.fiveFunctions`. Proposition 10.15(1)–(5) of Chernikov and Jiang says
which of them it is. -/
theorem function_mem_fiveFunctions {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsCountableComplete) (hS : T.IsSimple) : T.countingFunction ∈ fiveFunctions :=
  countingFunction_mem_fiveFunctions hT hS

/-- **Theories that are not simple, under the generalized continuum hypothesis.** For such a theory
`T` in a countable language, `f_T(κ, λ) = λ ^ κ` for all infinite cardinals `κ ≤ λ`. This does not
need the assumption that `T` has the independence property. -/
theorem function_eq_power_of_gch
    (gch : ∀ c : Cardinal.{max u v}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) {L : Language.{u, v}}
    {T : L.Theory} (hT : T.IsCountableComplete) (hS : ¬ T.IsSimple) :
    T.countingFunction = fun p => p.1.2 ^ p.1.1 :=
  countingFunction_eq_power_of_gch gch hT hS

end P0049
