module

public import Formalized.P0151

/-!
# Defining multiplication from addition and primality

`Formalized.P0151.PrimeLanguage` gives the language and its interpretation.
`Formalized.P0151` proves the case of the prime predicate in Theorem 4 of
S. Z. Fazekas and F. Manea, *Which Skolem Relations Can Be Added to Addition?*,
using two runs of consecutive primes and Fourier estimates on finite cyclic groups.
-/

@[expose] public section

namespace P0151
namespace Statement

/-- The multiplication graph is definable with the empty set of parameters. -/
theorem answer :
    (∅ : Set ℕ).Definable primeLanguage {x : Fin 3 → ℕ | x 0 * x 1 = x 2} :=
  _root_.P0151.answer

/-- One formula in this language defines the graph on every triple of natural numbers. -/
theorem exists_formula :
    ∃ φ : primeLanguage.Formula (Fin 3),
      ∀ x : Fin 3 → ℕ, φ.Realize x ↔ x 0 * x 1 = x 2 :=
  _root_.P0151.exists_formula

end Statement
end P0151
