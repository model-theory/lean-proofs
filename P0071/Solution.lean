module

public import Formalized.P0071

/-!
# A C-minimal group that is not abelian-by-finite

The theorems of `P0071.Challenge` with their proofs. The definitions come from
`Formalized.Common.CMinimal` and `Formalized.P0071.Defs`, and the proofs from `Formalized.P0071`.
The comparison of the two files checks that the definitions there and those in `P0071.Challenge` are
the same.
-/

@[expose] public section

open FirstOrder FirstOrder.Language IsLocalRing

universe u v w w'

namespace P0071

theorem exists_cMinimal_group :
    ∃ (G : Type) (_ : Group G) (C : G → G → G → Prop), IsCRelation C ∧
      (∀ g x y z : G, C x y z → C (g * x) (g * y) (g * z) ∧ C (x * g) (y * g) (z * g)) ∧
      (letI := cGroupStructure G C; IsCMinimal.{0, 0, 0, w} cFormula G) ∧
      ∀ A : Subgroup G, A.FiniteIndex → ¬ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a :=
  answer

theorem simonetta_example {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (V : ValuationSubring K) (t : V) (ht₀ : t ≠ 0) (ht : t ∈ maximalIdeal V) :
    ∃ (G : Type u) (_ : Group G) (e : G ≃ V ⧸ Ideal.span {t ^ 2}) (C : G → G → G → Prop),
      (∀ a b : G, e (a * b) = e a + e b + Ideal.Quotient.mk _ t * e a ^ p * e b) ∧
      (∀ x y z : G, C x y z ↔ ¬ e y - e z ∣ e x - e y) ∧
      IsCRelation C ∧
      (∀ g x y z : G, (C (g * x) (g * y) (g * z) ↔ C x y z) ∧
        (C (x * g) (y * g) (z * g) ↔ C x y z)) ∧
      (letI := cGroupStructure G C; IsCMinimal.{0, 0, u, w} cFormula G) ∧
      commutator G ≤ Subgroup.center G ∧
      ∀ A : Subgroup G, A.FiniteIndex → ¬ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a :=
  main V t ht₀ ht

end P0071
