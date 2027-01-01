module

public import Formalized.P0147

/-!
# Proper sample compression schemes need exponential size

The theorems of `P0147.Challenge` with their proofs. The definitions come from
`Formalized.P0147.Defs` and the proofs from `Formalized.P0147`. The comparison of the two files
checks that the definitions there and those in `P0147.Challenge` are the same.
-/

@[expose] public section

open Filter Asymptotics

universe u v

namespace P0147

theorem no_polynomial_bound :
    ¬ ∃ q : Polynomial ℝ, ∀ d : ℕ, SizeSuffices.{u} d (q.eval (d : ℝ)) :=
  answer.1

theorem no_linear_bound :
    ¬ ∃ b : ℕ → ℝ, b =O[atTop] (fun d => (d : ℝ)) ∧ ∀ d, SizeSuffices.{u} d (b d) :=
  answer.2

theorem two_pow_le_totalSize : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, ∀ t : ℝ,
    SizeSuffices.{u} d t → (2 : ℝ) ^ (c * d) ≤ t :=
  two_pow_le_of_sizeSuffices

theorem exists_class : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∃ (X : Type u) (_ : Countable X) (C : Set (X → Bool)), C.Countable ∧ C.Nonempty ∧
      vcDim C = d ∧ ∀ (k : ℕ) (I : Type v) [Finite I] (σ : Scheme C k I), σ.IsProper →
        (2 : ℝ) ^ (c * d) ≤ k :=
  main

theorem theorem_one_i : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∃ (X : Type u) (_ : Countable X) (C : Set (X → Bool)), C.Countable ∧ vcDim C = d ∧
      ∀ (k : ℕ) (I : Type v) [Finite I] (κ : Finset (X × Bool) → List (X × Bool) × I)
        (ρ : List (X × Bool) → I → X → Bool),
        (∀ S, (∀ p ∈ S, p.2 = false) → (∃! f, f ∈ C ∧ Agrees f S) → CompressesProperly C k κ ρ S) →
          (2 : ℝ) ^ (c * d) ≤ k :=
  exists_countable_class

theorem theorem_one_ii : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, ∀ M : ℕ,
    ∃ (X : Type u) (_ : Finite X) (C : Set (X → Bool)), vcDim C = d ∧
      ∀ (k : ℕ) (I : Type v) [Finite I] (κ : Finset (X × Bool) → List (X × Bool) × I)
        (ρ : List (X × Bool) → I → X → Bool), Nat.card I ≤ M →
        (∀ S, (∀ p ∈ S, p.2 = false) → (∃! f, f ∈ C ∧ Agrees f S) → CompressesProperly C k κ ρ S) →
          (2 : ℝ) ^ (c * d) ≤ k :=
  exists_finite_class

end P0147
