module

public import Mathlib.ModelTheory.Satisfiability

/-!
# The independence property

The usual definitions for a formula `φ(x; y)`, whose variables are divided into the tuples `x` and
`y`, and a theory `T`. For the relation with the order property and with stable theories see
`Formalized.Common.DividingLines`.

* `FirstOrder.Language.Theory.HasIndependenceProperty`: the formula `φ(x; y)` has the independence
  property in `T`: for every `n` there are tuples `b₁, …, bₙ` in a model of `T` such that every set
  of indices `i` is the set of all `i` for which `φ(a; bᵢ)` is true, for a suitable tuple `a`.
* `FirstOrder.Language.Theory.IsNIP`: no formula in finitely many variables has the independence
  property in `T`.
-/

@[expose] public section

universe u v u₁ u₂ w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

namespace Formula

variable (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]

/-- There are `n` tuples `b₁, …, bₙ` in `M` such that for every set `I` of indices some tuple `a`
satisfies `φ(a; bᵢ)` for the indices `i ∈ I` and for no others. -/
def HasIndependencePropertyAt (n : ℕ) : Prop :=
  ∃ b : Fin n → β → M, ∀ I : Set (Fin n), ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (b i)) ↔ i ∈ I

end Formula

namespace Theory

/-- The formula `φ(x; y)` has the **independence property** in the theory `T`: for every `n` there
are a model of `T` and tuples `b₁, …, bₙ` in it such that every set of indices is of the form
`{i | φ(a; bᵢ)}` for some tuple `a`. -/
def HasIndependenceProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ n : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasIndependencePropertyAt M n

/-- The theory `T` does not have the independence property: no formula `φ(x; y)` in finitely many
variables has it. -/
def IsNIP (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasIndependenceProperty φ

end Theory

end FirstOrder.Language
