module

public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# P0049: families of pairwise inconsistent partial types

Let `T` be a theory and let `κ` and `λ` be cardinals. We consider families of partial types in
finitely many variables, each of size at most `κ`, over a common set of `λ` parameters in a model of
`T`, such that any two of the types are inconsistent with each other. The supremum of the sizes of
such families is denoted by `f_T(κ, λ)`. See Definition 10.3 in A. Chernikov and C. Jiang,
*Fractional Helly property and combinatorics of forking in NTP₂ theories*, 2026, arXiv:2605.18123v1.

* `FirstOrder.Language.IsPartialType`: partial types over a set of parameters.
* `FirstOrder.Language.IsTypeFamily`: families of pairwise inconsistent partial types.
* `FirstOrder.Language.Theory.IsCountableComplete`: the theories that are considered.
* `FirstOrder.Language.Theory.typeCount`: the cardinal `f_T(κ, λ)`.
* `FirstOrder.Language.InfinitePairs`, `FirstOrder.Language.Theory.countingFunction`: the function
  `f_T` on the pairs of infinite cardinals `κ ≤ λ`.
-/

@[expose] public section

universe u v w

open Cardinal

namespace FirstOrder.Language

section Families

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- A **partial type** over the set `A` in the variables `x₀, …, xₙ₋₁`: a set `p` of formulas with
parameters from `A` such that any finitely many formulas in `p` have a common solution in `M`. -/
def IsPartialType (A : Set M) {n : ℕ} (p : Set (L[[A]].Formula (Fin n))) : Prop :=
  ∀ s : Finset (L[[A]].Formula (Fin n)), (s : Set (L[[A]].Formula (Fin n))) ⊆ p →
    ∃ x : Fin n → M, ∀ φ ∈ s, φ.Realize x

/-- A **family of pairwise inconsistent partial types** over the set `A`, each of size at most `κ`.
Two partial types are inconsistent with each other if their union is not a partial type. -/
structure IsTypeFamily (κ : Cardinal.{max u v w}) (A : Set M) {n : ℕ}
    (P : Set (Set (L[[A]].Formula (Fin n)))) : Prop where
  isPartialType : ∀ p ∈ P, IsPartialType A p
  card_le : ∀ p ∈ P, #p ≤ κ
  inconsistent : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ IsPartialType A (p ∪ q)

end Families

/-- The theories that are considered here: **complete theories in a countable language** that have
an infinite model. Since the theory is complete, all its models are infinite. -/
structure Theory.IsCountableComplete {L : Language.{u, v}} (T : L.Theory) : Prop where
  card_le : L.card ≤ ℵ₀
  isComplete : T.IsComplete
  exists_infinite : ∃ M : T.ModelType.{u, v, max u v}, Infinite M

/-- The cardinal `f_T(κ, λ)`: the supremum of the sizes of the families of pairwise inconsistent
partial types in finitely many variables, each of size at most `κ`, over a common set of `λ`
parameters in a model of `T`. -/
noncomputable def Theory.typeCount {L : Language.{u, v}} (T : L.Theory)
    (κ lam : Cardinal.{max u v}) : Cardinal.{max u v} :=
  sSup {c | ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T) (A : Set M)
    (n : ℕ) (P : Set (Set (L[[A]].Formula (Fin n)))), #A = lam ∧ IsTypeFamily κ A P ∧ #P = c}

/-- The pairs `(κ, λ)` of infinite cardinals such that `κ ≤ λ`. -/
abbrev InfinitePairs : Type (w + 1) :=
  {p : Cardinal.{w} × Cardinal.{w} // ℵ₀ ≤ p.1 ∧ p.1 ≤ p.2}

/-- The function `f_T`, which maps a pair of infinite cardinals `κ ≤ λ` to `f_T(κ, λ)`. -/
noncomputable def Theory.countingFunction {L : Language.{u, v}} (T : L.Theory) :
    InfinitePairs.{max u v} → Cardinal.{max u v} :=
  fun p => T.typeCount p.1.1 p.1.2

end FirstOrder.Language
