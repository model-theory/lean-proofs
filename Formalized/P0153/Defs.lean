module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.ModelTheory.Bundled
public import Mathlib.ModelTheory.LanguageMap
public import TauCeti.ModelTheory.Complexity

/-!
# P0153: colours, monadically dependent classes, types over finite sets

This file contains the definitions of the question of Dreier, Mählmann and Toruńczyk that
`Formalized.P0153` answers.

* **Colours.** `P0153.colours κ` is the language that has one unary predicate for every `c : κ` and
  nothing else. If `L` is a language, then `L.sum (colours κ)` is the language `L` with these
  additional unary predicates. Subsets `σ c` of a structure `M` interpret them;
  `P0153.Evaluates φ σ x` says that the formula `φ` is then true for the values `x` of its
  variables.
* **Monadic dependence.** A class of structures is *monadically independent*
  (`P0153.MonadicallyIndependent`) if every finite graph can be obtained from some member of the
  class in three steps: colour the elements with a fixed finite number of colours, define the edges
  by a fixed first-order formula, and take an induced subgraph. Otherwise the class is *monadically
  dependent* (`P0153.MonadicallyDependent`). A class is a set of structures whose underlying types
  are in a fixed universe. The structures may be finite or infinite.
* **Types.** `P0153.typeOver q A b` is the type of quantifier rank `q` of the tuple `b` over the
  finite set `A`. It is the set of all formulas with parameters from `A` and of quantifier rank at
  most `q` that are true for `b`. The quantifier rank (`BoundedFormula.foRank`, from TauCeti) is the
  depth of nesting of the quantifiers. A formula with parameters from `A` is given as a formula
  whose free variables are the elements of `A` and the variables `x₁, …, x_k`.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

namespace P0153

/-! ### Colours -/

/-- The relation symbols of the language of colours: one unary symbol for every `c : κ`. -/
inductive ColourRel (κ : Type) : ℕ → Type
  /-- The unary predicate for the colour `c`. -/
  | colour (c : κ) : ColourRel κ 1

/-- The language of colours: one unary predicate for every `c : κ`, and nothing else. -/
def colours (κ : Type) : Language.{0, 0} := ⟨fun _ => Empty, ColourRel κ⟩

instance (κ : Type) : (colours κ).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- Sets `σ c ⊆ M` for `c : κ` make `M` a structure in the language of colours. The sets may
overlap, and they need not cover `M`. -/
@[reducible] def coloursStructure {κ : Type} {M : Type w} (σ : κ → Set M) :
    (colours κ).Structure M where
  RelMap | .colour c => fun xs => xs 0 ∈ σ c

variable {L : Language.{u, v}}

/-- The formula `φ` in the language `L` and the colours `κ` is true for the values `x` of its
variables if the colours are interpreted by the sets `σ c`. -/
def Evaluates {κ : Type} {α : Type*} {M : Type w} [L.Structure M]
    (φ : (L.sum (colours κ)).Formula α) (σ : κ → Set M) (x : α → M) : Prop :=
  letI := coloursStructure σ
  φ.Realize x

/-! ### Monadic dependence -/

/-- A class `C` of structures is **monadically independent** if there is a formula `θ(x, y)` in the
language and finitely many additional unary predicates such that every finite graph is an induced
subgraph of the graph that `θ` defines in some `M ∈ C` with some interpretation of the predicates.
In this graph two different elements `a` and `b` are adjacent if `θ(a, b)` or `θ(b, a)` is true. -/
def MonadicallyIndependent (C : Set (CategoryTheory.Bundled.{w} L.Structure)) : Prop :=
  ∃ (n : ℕ) (θ : (L.sum (colours (Fin n))).Formula (Fin 2)), ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    ∃ M ∈ C, ∃ (σ : Fin n → Set M) (f : Fin m ↪ M), ∀ i j, i ≠ j →
      (H.Adj i j ↔ Evaluates θ σ ![f i, f j] ∨ Evaluates θ σ ![f j, f i])

/-- A class of structures is **monadically dependent** if it is not monadically independent. -/
def MonadicallyDependent (C : Set (CategoryTheory.Bundled.{w} L.Structure)) : Prop :=
  ¬ MonadicallyIndependent C

/-! ### Types over finite sets -/

/-- The **type of quantifier rank `q`** of the tuple `b` over the finite set `A`: the set of all
formulas of quantifier rank at most `q` with parameters from `A` that are true for `b`. -/
def typeOver {M : Type w} [L.Structure M] {k : ℕ} (q : ℕ) (A : Finset M) (b : Fin k → M) :
    Set (L.Formula (A ⊕ Fin k)) :=
  {φ | φ.foRank ≤ q ∧ φ.Realize (Sum.elim (↑) b)}

end P0153
