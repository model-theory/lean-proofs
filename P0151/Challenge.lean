module

public import Mathlib.ModelTheory.Definability
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Defining multiplication from addition and primality

J. Nieuwveld, *On Presburger Arithmetic Expanded with Prime Numbers*, Section 5,
discusses whether the predicate for the primes suffices to define multiplication over addition.
S. Z. Fazekas and F. Manea, *Which Skolem Relations Can Be Added to Addition?*, Theorem 4,
give a positive answer. We state the last sentence of that theorem on all natural numbers,
including zero.

The language has no constants. Multiplication occurs in the description of the graph
that the formula must define.
-/

@[expose] public section

namespace P0151
open FirstOrder FirstOrder.Language

/-- The single function symbol is binary addition. -/
inductive Fn : ℕ → Type
  | add : Fn 2

/-- The single relation symbol is unary primality. -/
inductive Pred : ℕ → Type
  | prime : Pred 1

/-- First-order language with addition and primality as its two symbols. -/
def primeLanguage : FirstOrder.Language.{0, 0} := ⟨Fn, Pred⟩

/-- Interpret the symbols by ordinary addition and `Nat.Prime` on the natural numbers. -/
instance : primeLanguage.Structure ℕ where
  funMap {n} f t := match n, f, t with
    | _, .add, x => x 0 + x 1
  RelMap {n} r t := match n, r, t with
    | _, .prime, x => (x 0).Prime

namespace Statement

/-- The multiplication graph is definable with the empty set of parameters. -/
theorem answer :
    (∅ : Set ℕ).Definable primeLanguage {x : Fin 3 → ℕ | x 0 * x 1 = x 2} := by
  sorry

/-- One formula in this language defines the graph on every triple of natural numbers. -/
theorem exists_formula :
    ∃ φ : primeLanguage.Formula (Fin 3),
      ∀ x : Fin 3 → ℕ, φ.Realize x ↔ x 0 * x 1 = x 2 := by
  sorry

end Statement

end P0151
