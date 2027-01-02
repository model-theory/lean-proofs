module

public import Formalized.P0151.PrimeLanguage
import Formalized.P0151.Definability
import Formalized.P0151.Patterns

/-!
# P0151. Defining multiplication from addition and primality

Can one define multiplication on the natural numbers by a first-order formula using addition
and the set of primes? The answer is yes. This is the case of the primes in Theorem 4 of
S. Z. Fazekas and F. Manea, *Which Skolem Relations Can Be Added to Addition?*,
<https://hexagonmath.org/abs/2612.13159>, v1. Here the domain includes zero.

The only symbols of `primeLanguage` are a binary function for addition and a unary relation
for primality. The empty parameter set in `answer` means that the formula names no particular
natural numbers. The statement `exists_formula` gives the same result in terms of realization.

The proof uses the authors' idea of finite sets of labels `i * (i + 1)`. The gap to the next
label determines the index, which lets a single formula recognize squares. To produce the
labels we find two runs of consecutive primes and test certain differences for primality.
The Maynard–Tao theorem supplies runs. Fourier estimates on finite cyclic groups let us choose
the two runs simultaneously.
-/

@[expose] public section

namespace P0151

/-- Multiplication is definable without parameters on ℕ with addition and primality. -/
theorem answer :
    (∅ : Set ℕ).Definable primeLanguage {x : Fin 3 → ℕ | x 0 * x 1 = x 2} :=
  Definability.multiplication_definable has_labels

/-- A formula with three free variables defines exactly the graph of multiplication. -/
theorem exists_formula :
    ∃ φ : primeLanguage.Formula (Fin 3),
      ∀ x : Fin 3 → ℕ, φ.Realize x ↔ x 0 * x 1 = x 2 := by
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp answer
  exact ⟨φ, fun x => (Set.ext_iff.mp hφ x).symm⟩

end P0151
