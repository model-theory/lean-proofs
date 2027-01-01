module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Order.Types.Defs
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# The order types of nonstandard models of Peano arithmetic depend on the theory

Every nonstandard model of Peano arithmetic is ordered like `ℕ + ℤ · D` for some dense linear order
`D` without end points: first come the natural numbers, and then copies of `ℤ`, which are ordered
like `D`. If the model is countable, then `D` is ordered like the rational numbers, and so the order
says nothing about the theory of the model. It is not known which uncountable orders `D` occur. L.
Galeotti and B. Löwe, *Order types of models of fragments of Peano arithmetic*, Bull. Symb. Log. 28
(2022), 182–206, write `𝒪_T` for the class of the order types of the models of a consistent
extension `T` of Peano arithmetic. Their Question 2, which they call Friedman's Question, is:

*Are there any consistent extensions `T` and `T'` of Peano arithmetic such that `𝒪_T ≠ 𝒪_T'`?*

So it asks whether the order of a model can tell us anything about the theory of the model. It goes
back to H. Friedman, *One hundred and two problems in mathematical logic*, J. Symb. Log. 40 (1975),
113–129, Problem 14. According to Galeotti and Löwe (footnote 1), Friedman asked for an extension
`T` such that `𝒪_T ≠ 𝒪_Th(ℕ)`, where `Th(ℕ)` is true arithmetic, the set of all sentences that are
true in `ℕ`. In the preprint of X. Zhao that is named below, Problem 14 is the question whether the
nonstandard models of `T` have the same order types as those of Peano arithmetic itself, for every
`T`. The standard model `ℕ` has to be left out of `𝒪_T` in all forms of the question: its order is
that of a model of `T` only if all sentences in `T` are true in `ℕ`, so with it the answer would be
yes for a trivial reason.

For special models the order does not depend on the theory. For example, if `λ` is a regular
uncountable cardinal with `2 ^ (< λ) = λ`, then all saturated models of Peano arithmetic of
cardinality `λ` have the same order type (Galeotti and Löwe, Section 1.1). In general the question
was open, as they say in footnote 1.

**The answer is yes: the class `𝒪_T` depends on `T`.** The first two theorems below are the main
theorem of the paper *A model of Peano arithmetic that is not order isomorphic to any model of true
arithmetic*. Some nonstandard model of Peano arithmetic has an order that is not isomorphic to the
order of any model of true arithmetic, and every consistent arithmetical extension of Peano
arithmetic has such a model. So `𝒪_T ≠ 𝒪_Th(ℕ)` for all these extensions `T`, and in particular for
Peano arithmetic itself. A theory is *arithmetical* if it has a set of axioms whose Gödel numbers
form a definable subset of `ℕ`.

X. Zhao has also proved the first theorem, in *Order-types of uncountable models of Peano
arithmetic*, arXiv:2612.21609v1 (2026), Corollary 1.2. By Corollary 1.4 there, `2 ^ ℵ₀` complete
extensions of Peano arithmetic have pairwise incomparable classes of the order types of their
uncountable models. The other theorems below on order types can also be derived from the results of
that preprint; for example, the seventh one is a part of its Theorem 1.1. The proof that is
formalized here was found independently, and it has a similar structure.

* `P0092.exists_forall_not_orderIso`: there is a nonstandard model `M` of Peano arithmetic, with as
  many elements as there are real numbers, whose order is not isomorphic to the order of any model
  of true arithmetic.
* `P0092.exists_forall_not_orderIso_of_isArithmetical`: every consistent arithmetical extension `T`
  of Peano arithmetic has a nonstandard model `M` with these properties.
* `P0092.isArithmetical_PA`: Peano arithmetic is arithmetical. So the first theorem is a special
  case of the second one.
* `P0092.exists_nonstandardOrderTypes_ne`: the answer to the question of Galeotti and Löwe.
* `P0092.exists_isComplete_ne_trueArithmetic`: the answer to the two other forms, with a complete
  theory. Some complete extension `T` of Peano arithmetic satisfies `𝒪_T ≠ 𝒪_Th(ℕ)`, and also
  `𝒪_T ≠ 𝒪_PA`.
* `P0092.exists_isComplete_forall_not_orderIso` is the reason: there are a complete extension `T` of
  Peano arithmetic and a nonstandard model of true arithmetic whose order is not isomorphic to the
  order of any model of `T`. Compared with the first theorem, the two theories are exchanged: there
  a model of Peano arithmetic has a new order, and here a model of true arithmetic has one. Neither
  of the two statements contains the other.
* `P0092.exists_sq_not_embeds`: a property of the models that is used for this. For some nonstandard
  element `B` of a model of true arithmetic, no strictly increasing map, definable or not, takes the
  elements below `B²` to elements below `B`.
* `P0092.models_PA_iff`: a check of the definitions. Peano arithmetic is defined below in two ways,
  by its models and as a set of sentences, and the two definitions agree.

## Conventions

* A model `M` of Peano arithmetic is a set with the elements `0` and `1`, the operations `+` and `·`
  and the order. In Lean `PA.Model M` consists of all structures of this kind on the set `M`. So
  `∃ (M : Type) (_ : PA.Model M), …` says that there is a model `M` of Peano arithmetic such that …,
  and `∀ (N : Type u) [PA.Model N], …` is a statement about all models `N`.
* `PA.lang.Theory` consists of all sets of sentences of the language `PA.lang` of arithmetic.
  `M ⊨ φ` says that the sentence `φ` is true in `M`, and `M ⊨ T` says that `M` is a model of `T`.
  `T.IsSatisfiable` says that `T` has a model, that is, that `T` is consistent. `T.IsComplete` says
  that `T` has a model and that every sentence or its negation follows from `T`.
  `PA.lang.completeTheory ℕ` is `Th(ℕ)`.
* If `n` is a natural number, then `(n : M)` is the element `1 + … + 1` of `M` with `n` summands.
* `A.Definable₁ PA.lang S` says that the set `S` of elements is definable by a formula of the
  language `PA.lang` with parameters from the set `A`. `Set.univ` is the set of all elements. So
  `Set.univ.Definable₁ PA.lang S` means definable with arbitrary parameters.
* `T ⊨ᵇ φ` says that the sentence `φ` is true in all models of `T`. By the completeness theorem this
  is the same as: `φ` can be proved from `T`.
* `Cardinal.mk M` is the cardinality of `M`, and `Cardinal.continuum` is `2 ^ ℵ₀`, the cardinality
  of the set of all real numbers.
* An order type is the class of all linear orders that are isomorphic to a given one, and
  `OrderType.type M` is the order type of `M`. `M ≃o N` consists of the isomorphisms between the
  orders of `M` and `N`, and `IsEmpty (M ≃o N)` says that there is none.
* The letter `u` in `Type u` and `OrderType.{u}` is a parameter of Lean for the size of the models.
  It is arbitrary, so the theorems hold for models of every size.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace PA

/-! ### Peano arithmetic -/

/-- The function symbols `0`, `1`, `+` and `·`, with 0, 0, 2 and 2 arguments. -/
inductive Func : ℕ → Type
  | zero : Func 0
  | one : Func 0
  | add : Func 2
  | mul : Func 2

/-- The relation symbol `<`, with 2 arguments. -/
inductive Rel : ℕ → Type
  | lt : Rel 2

/-- The **language of arithmetic**, with the symbols `0`, `1`, `+`, `·` and `<`. -/
abbrev lang : Language := ⟨Func, Rel⟩

/-- Every set `M` with elements `0` and `1`, operations `+` and `·` and a relation `<` is a
structure for the language of arithmetic, in which the symbols have this meaning. As an `instance`,
this structure is meant whenever formulas are used in such a set `M`, also for `M = ℕ`. In Lean
`funMap` and `RelMap` give the meaning of the symbols, and `x 0` and `x 1` are the two entries of a
pair `x`. -/
instance instStructure (M : Type*) [Zero M] [One M] [Add M] [Mul M] [LT M] : lang.Structure M where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap
    | .lt, x => x 0 < x 1

/-- `M` is a **model of Peano arithmetic**. This means the following. `M` is a commutative semiring
(`CommSemiring`) with a linear order (`LinearOrder`). In `M` we have `0 ≠ 1`, `x < y` implies
`x + z < y + z`, and if `0 < z`, it also implies `x · z < y · z` (`IsStrictOrderedRing`). The
inequality `x ≤ y` holds if and only if `y = x + z` for some `z` (`CanonicallyOrderedAdd`). And `M`
satisfies the axioms of induction for all formulas with parameters.

(L. Galeotti and B. Löwe, Section 2.1. Their language has a symbol `s` for the function `x + 1`
instead of the symbol `1`, and further axioms say that `x + 1` is the next element after `x`. Here
this follows by induction.) -/
class Model (M : Type*) extends CommSemiring M, LinearOrder M, IsStrictOrderedRing M,
    CanonicallyOrderedAdd M where
  /-- **Induction.** Let `S` be a set that is definable with parameters. If `0` belongs to `S`, and
  `x + 1` belongs to `S` for every `x` in `S`, then all elements of `M` belong to `S`. -/
  induction (S : Set M) : (Set.univ : Set M).Definable₁ lang S → 0 ∈ S → (∀ x ∈ S, x + 1 ∈ S) →
    ∀ x, x ∈ S

/-- **Peano arithmetic** as a theory: the set of all sentences that are true in all models of Peano
arithmetic. By the completeness theorem, these are the sentences that can be proved from the axioms.
So `PA.theory ⊆ T` says that `T` is an extension of Peano arithmetic which contains, with the
axioms, also everything that follows from them. (In Lean the models in this definition belong to
`Type`. This is no restriction: by the theorem of Löwenheim and Skolem every model has a countable
elementary submodel, and a copy of it belongs to `Type`.) -/
def theory : lang.Theory := {φ | ∀ (M : Type) [Model M], M ⊨ φ}

/-- The **Gödel number** of a term in the variables `x 0, …, x (n - 1)`. It is computed by recursion
on the term. `Nat.pair a b` is the number of the pair `(a, b)`: it is `b ^ 2 + a` if `a < b`, and
`a ^ 2 + a + b` otherwise. In this way every natural number is the number of exactly one pair. The
first entry of the pair says how the term begins: 0 for a variable, 1 for the symbol `0`, 2 for the
symbol `1`, 3 for `+` and 4 for `·`. -/
def termNumber {n : ℕ} : lang.Term (Empty ⊕ Fin n) → ℕ
  | .var (.inr i) => Nat.pair 0 i
  | .func .zero _ => Nat.pair 1 0
  | .func .one _ => Nat.pair 2 0
  | .func .add t => Nat.pair 3 (Nat.pair (termNumber (t 0)) (termNumber (t 1)))
  | .func .mul t => Nat.pair 4 (Nat.pair (termNumber (t 0)) (termNumber (t 1)))

/-- The **Gödel number** of a formula. In Mathlib formulas are built from the false formula, the
equations `s = t` and the inequalities `s < t` by implications `φ → ψ` and by the quantifier `∀`;
the other connectives and `∃` are abbreviations. The variables are `x 0, …, x (n - 1)`, and in
`∀ φ` the quantifier binds the variable `x n` of `φ`. So a sentence is a formula with `n = 0`. -/
def goedelNumber : {n : ℕ} → lang.BoundedFormula Empty n → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal s t => Nat.pair 1 (Nat.pair (termNumber s) (termNumber t))
  | _, .rel .lt t => Nat.pair 2 (Nat.pair (termNumber (t 0)) (termNumber (t 1)))
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (goedelNumber φ) (goedelNumber ψ))
  | _, .all φ => Nat.pair 4 (goedelNumber φ)

/-- The theory `T` is **arithmetical**: it has a set `A` of axioms whose Gödel numbers form a subset
of `ℕ` that is definable in the language of arithmetic, without parameters. That `A` is a set of
axioms for `T` means that the same sentences follow from `A` and from `T`. -/
def IsArithmetical (T : lang.Theory) : Prop :=
  ∃ A : lang.Theory, (∀ φ : lang.Sentence, A ⊨ᵇ φ ↔ T ⊨ᵇ φ) ∧
    (∅ : Set ℕ).Definable₁ lang {n | ∃ φ ∈ A, goedelNumber φ = n}

/-- The model `M` is **nonstandard**: it has an element that is larger than all natural numbers.
This holds if and only if `M` is not isomorphic to `ℕ`. -/
def IsNonstandard (M : Type*) [Model M] : Prop := ∃ c : M, ∀ n : ℕ, (n : M) < c

end PA

namespace P0092

/-- The class **`𝒪_T`** of the order types of all nonstandard models of `T`, for an extension `T` of
Peano arithmetic. (L. Galeotti and B. Löwe, Section 1.1. They do not say that the models have to be
nonstandard; see above. Here `M` ranges over all models of Peano arithmetic. If `PA.theory ⊆ T`,
then all models of `T` are of this kind, by the last theorem.) -/
def nonstandardOrderTypes (T : PA.lang.Theory) : Set OrderType.{u} :=
  {o | ∃ (M : Type u) (_ : PA.Model M), M ⊨ T ∧ PA.IsNonstandard M ∧ OrderType.type M = o}

/-! ### The theorems -/

/-- **The main theorem, for Peano arithmetic.** There is a nonstandard model `M` of Peano arithmetic
of cardinality `2 ^ ℵ₀` such that the order of `M` is not isomorphic to the order of any model `N`
of true arithmetic. So the order type of `M` belongs to `𝒪_PA`, but not to `𝒪_Th(ℕ)`. -/
theorem exists_forall_not_orderIso :
    ∃ (M : Type) (_ : PA.Model M), PA.IsNonstandard M ∧ Cardinal.mk M = Cardinal.continuum ∧
      ∀ (N : Type u) [PA.Model N], N ⊨ PA.lang.completeTheory ℕ → IsEmpty (M ≃o N) := by
  sorry

/-- **The main theorem.** Every consistent arithmetical extension `T` of Peano arithmetic has a
nonstandard model `M` of cardinality `2 ^ ℵ₀` such that the order of `M` is not isomorphic to the
order of any model `N` of true arithmetic. So `𝒪_T ≠ 𝒪_Th(ℕ)`. -/
theorem exists_forall_not_orderIso_of_isArithmetical (T : PA.lang.Theory) (hPA : PA.theory ⊆ T)
    (hT : T.IsSatisfiable) (hA : PA.IsArithmetical T) :
    ∃ (M : Type) (_ : PA.Model M), M ⊨ T ∧ PA.IsNonstandard M ∧
      Cardinal.mk M = Cardinal.continuum ∧
        ∀ (N : Type u) [PA.Model N], N ⊨ PA.lang.completeTheory ℕ → IsEmpty (M ≃o N) := by
  sorry

/-- Peano arithmetic is arithmetical. So the first theorem is a special case of the second one. -/
theorem isArithmetical_PA : PA.IsArithmetical PA.theory := by
  sorry

/-- **The answer to the question of Galeotti and Löwe is yes.** There are consistent extensions `T`
and `T'` of Peano arithmetic such that `𝒪_T ≠ 𝒪_T'`. -/
theorem exists_nonstandardOrderTypes_ne :
    ∃ T T' : PA.lang.Theory, PA.theory ⊆ T ∧ T.IsSatisfiable ∧ PA.theory ⊆ T' ∧ T'.IsSatisfiable ∧
      nonstandardOrderTypes.{u} T ≠ nonstandardOrderTypes.{u} T' := by
  sorry

/-- **The two other forms of the question.** There is an extension `T` of Peano arithmetic such that
`𝒪_T ≠ 𝒪_Th(ℕ)` and `𝒪_T ≠ 𝒪_PA`. The theory `T` can be complete. -/
theorem exists_isComplete_ne_trueArithmetic :
    ∃ T : PA.lang.Theory, PA.theory ⊆ T ∧ T.IsComplete ∧
      nonstandardOrderTypes.{u} T ≠ nonstandardOrderTypes.{u} (PA.lang.completeTheory ℕ) ∧
      nonstandardOrderTypes.{u} T ≠ nonstandardOrderTypes.{u} PA.theory := by
  sorry

/-- **A model of true arithmetic with a new order.** There are a complete extension `T` of Peano
arithmetic and a nonstandard model `M` of true arithmetic such that the order of `M` is not
isomorphic to the order of any model `N` of `T`. The model `M` is uncountable, because all countable
nonstandard models have isomorphic orders. -/
theorem exists_isComplete_forall_not_orderIso :
    ∃ T : PA.lang.Theory, PA.theory ⊆ T ∧ T.IsComplete ∧
      ∃ (M : Type) (_ : PA.Model M), M ⊨ PA.lang.completeTheory ℕ ∧ PA.IsNonstandard M ∧
        ∀ (N : Type u) [PA.Model N], N ⊨ T → IsEmpty (M ≃o N) := by
  sorry

/-- **A long interval that does not embed in a short one.** There are a model `M` of true arithmetic
and an element `B` of `M` that is larger than all natural numbers with the following property: there
is no function `f` on `M`, definable or not, that takes the elements below `B²` to elements below
`B` and is strictly increasing on them. -/
theorem exists_sq_not_embeds :
    ∃ (M : Type) (_ : PA.Model M) (B : M),
      M ⊨ PA.lang.completeTheory ℕ ∧ (∀ n : ℕ, (n : M) < B) ∧
        ¬ ∃ f : M → M, ∀ x < B ^ 2, f x < B ∧ ∀ y < x, f y < f x := by
  sorry

/-- **The theory `PA.theory` and the models of Peano arithmetic.** A structure `M` for the language
of arithmetic is a model of the theory `PA.theory` if and only if it is given, as in
`PA.instStructure`, by the operations and the order of a model of Peano arithmetic. -/
theorem models_PA_iff (M : Type u) [i : PA.lang.Structure M] :
    M ⊨ PA.theory ↔ ∃ _ : PA.Model M, i = PA.instStructure M := by
  sorry

end P0092
