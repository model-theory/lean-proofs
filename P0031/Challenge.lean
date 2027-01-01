module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Computability.RE
public import Mathlib.Data.Finset.Basic
public import Mathlib.ModelTheory.Definability

/-!
# Recursively saturated models of Peano arithmetic and their automorphism groups

How much of a countable model `M` of Peano arithmetic can be recovered from its automorphism group
`Aut(M)`? In general the group says little about the model. For example, the prime models of the
different completions of Peano arithmetic have no automorphisms except the identity. This file is
about countable models with many automorphisms, the *recursively saturated* ones. Such a model
satisfies the following for every recursive set of formulas in one variable with finitely many
parameters from `M`: if every finite part of the set is satisfied by an element of `M`, then one
element of `M` satisfies all formulas in it.

H. Kotlarski, *On elementary cuts in recursively saturated models of Peano arithmetic*, Fund. Math.
120 (1984), 205–222, Problem 5.1, asked what the structure of the group `Aut(M)` is for a countable
recursively saturated model `M`, and whether it depends on `M`. J. H. Schmerl, *Automorphism groups
of countable arithmetically saturated models of Peano arithmetic*, J. Symb. Log. 80 (2015),
1411–1434, Question 7, asked whether the group determines the model:

*Are there countable, recursively saturated models `M`, `N` of PA such that `M ≇ N` and
`Aut(M) ≅ Aut(N)`?*

Schmerl says that the analogous question for countable arithmetically saturated models is also open;
these models are recursively saturated by definition. For two arithmetically saturated models with
the same theory the answer was known: R. Kossak and J. H. Schmerl showed in 1995 that they are
isomorphic if their automorphism groups are.

**There are no such models.** If the automorphism groups of two countable recursively saturated
models of Peano arithmetic are isomorphic as abstract groups, then the models are isomorphic.

* `P0031.existsUnique_conj`: every isomorphism of abstract groups from `Aut(M)` to `Aut(N)` is
  conjugation with exactly one isomorphism from `M` to `N`. Nothing is assumed about the theories of
  `M` and `N`.
* `P0031.nonempty_ringEquiv`: the answer to Schmerl's question, which follows.
* `P0031.exists_countable_model`: a check of the hypotheses. Every completion of Peano arithmetic
  has a countable recursively saturated model, and its automorphism group is infinite.

**The small index property.** The proof uses another theorem on these models: every subgroup of
`Aut(M)` whose index is less than the continuum is open in the topology of pointwise convergence. It
has an entry of its own, in the folder `P0032` of this repository, and it is proved there and here
from the same files, so nothing is assumed. The small index property alone shows that every
isomorphism from `Aut(M)` to `Aut(N)` is a homeomorphism. It does not say that such an isomorphism
comes from an isomorphism of the models. This is what the first theorem of this file adds.

## Conventions

* A model `M` of Peano arithmetic is a set with the elements `0` and `1`, the operations `+` and `·`
  and the order. `[PA.Model M]` says that `M` is such a model. The axioms are those in L. Galeotti
  and B. Löwe, *Order types of models of fragments of Peano arithmetic*, Bull. Symb. Log. 28 (2022),
  182–206, Section 2.1.
* `M ≃+* N` consists of all bijections from `M` to `N` that preserve `+` and `·`. They also preserve
  `0`, `1` and the order, because `x ≤ y` holds if and only if `y = x + z` for some `z`. So they are
  the isomorphisms from `M` to `N`, and `r.symm` is the inverse of the isomorphism `r`.
* `RingAut M` is the group of all these bijections from `M` to `M`, with composition. So it is the
  automorphism group `Aut(M)` of the model.
* `RingAut M ≃* RingAut N` consists of all isomorphisms between the two groups as abstract groups,
  that is, of all bijections `α` with `α (g h) = α(g) α(h)`. Nothing is assumed about a topology.
* `Nonempty X` says that the set `X` has an element. `∃! r, …` says that there is exactly one `r`
  such that ….
* `A : Finset M` is a finite subset of `M`, and `1 : RingAut M` is the identity.
* `Fin m` is the set `{0, …, m - 1}`, so `a : Fin m → M` is an `m`-tuple of elements of `M`.
  `PA.lang.BoundedFormula (Fin m) 1` consists of the formulas of the language of arithmetic whose
  free variables are among `v₀, …, vₘ₋₁` and `x₀`. For such a formula `φ`, `φ.Realize a ![x]` says
  that `φ` is true in `M` if the value of `vᵢ` is `a i` and the value of `x₀` is `x`.
* `ComputablePred` says that a property of natural numbers can be decided by an algorithm, that is,
  that the set of all numbers with this property is recursive.
* `A.Definable₁ PA.lang S` says that the set `S` of elements is definable by a formula of the
  language `PA.lang` with parameters from the set `A`. `Set.univ` is the set of all elements. So
  `Set.univ.Definable₁ PA.lang S` means definable with arbitrary parameters.
* `K ≅[PA.lang] M` says that the models `K` and `M` satisfy the same sentences.
* The models in the theorems belong to `Type`. This is no restriction, because every countable model
  is isomorphic to one that belongs to `Type`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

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

/-! ### Recursive saturation -/

/-- The Gödel number of a term in the variables `v₀, …, vₘ₋₁` and `x₀, …, xₙ₋₁`. Here `Nat.pair` is
a bijection from `ℕ × ℕ` to `ℕ`. -/
def termCode {m n : ℕ} : lang.Term (Fin m ⊕ Fin n) → ℕ
  | .var (.inl i) => Nat.pair 0 i
  | .var (.inr i) => Nat.pair 1 i
  | .func .zero _ => Nat.pair 2 0
  | .func .one _ => Nat.pair 3 0
  | .func .add t => Nat.pair 4 (Nat.pair (termCode (t 0)) (termCode (t 1)))
  | .func .mul t => Nat.pair 5 (Nat.pair (termCode (t 0)) (termCode (t 1)))

/-- The **Gödel number** of a formula with the free variables `v₀, …, vₘ₋₁` and `x₀, …, xₙ₋₁`. In
Mathlib formulas are built from `⊥`, equations and relations with `→` and `∀`. (Every other
effective numbering of the formulas gives the same recursive sets of formulas.) -/
def code {m : ℕ} : {n : ℕ} → lang.BoundedFormula (Fin m) n → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal t₁ t₂ => Nat.pair 1 (Nat.pair (termCode t₁) (termCode t₂))
  | _, .rel .lt t => Nat.pair 2 (Nat.pair (termCode (t 0)) (termCode (t 1)))
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (code φ) (code ψ))
  | _, .all φ => Nat.pair 4 (code φ)

/-- The structure `M` is **recursively saturated**. Let `a` be a finite tuple of elements of `M`,
and let `p` be a recursive set of formulas `φ(v, x)`; this means that the set of the Gödel numbers
of the formulas in `p` is computable. If for every finite subset `s` of `p` some element `x` of `M`
satisfies `φ(a, x)` for all `φ` in `s`, then some element `x` of `M` satisfies `φ(a, x)` for all `φ`
in `p`. (H. Kotlarski, *Automorphisms of countable recursively saturated models of PA: a survey*,
Notre Dame J. Formal Logic 36 (1995), 505–518, Definition 2. Kotlarski has a recursive sequence of
formulas in the place of a recursive set. This gives the same notion.) -/
def IsRecursivelySaturated (M : Type*) [lang.Structure M] : Prop :=
  ∀ (m : ℕ) (a : Fin m → M) (p : Set (lang.BoundedFormula (Fin m) 1)),
    ComputablePred (fun c : ℕ => ∃ φ ∈ p, code φ = c) →
    (∀ s : Finset (lang.BoundedFormula (Fin m) 1), ↑s ⊆ p → ∃ x : M, ∀ φ ∈ s, φ.Realize a ![x]) →
    ∃ x : M, ∀ φ ∈ p, φ.Realize a ![x]

end PA

namespace P0031

/-- **The group determines the model.** Let `M` and `N` be countable recursively saturated models of
Peano arithmetic, and let `α` be an isomorphism from the abstract group `Aut(M)` to `Aut(N)`. Then
there is exactly one isomorphism `r` from `M` to `N` such that `α(g) = r ∘ g ∘ r⁻¹` for all
automorphisms `g` of `M`. -/
theorem existsUnique_conj {M N : Type} [PA.Model M] [PA.Model N] [Countable M] [Countable N]
    (hM : PA.IsRecursivelySaturated M) (hN : PA.IsRecursivelySaturated N)
    (α : RingAut M ≃* RingAut N) :
    ∃! r : M ≃+* N, ∀ (g : RingAut M) (x : N), α g x = r (g (r.symm x)) := by
  sorry

/-- **The answer to Schmerl's question.** Let `M` and `N` be countable recursively saturated models
of Peano arithmetic. If their automorphism groups are isomorphic as abstract groups, then `M` and
`N` are isomorphic. -/
theorem nonempty_ringEquiv {M N : Type} [PA.Model M] [PA.Model N] [Countable M] [Countable N]
    (hM : PA.IsRecursivelySaturated M) (hN : PA.IsRecursivelySaturated N)
    (h : Nonempty (RingAut M ≃* RingAut N)) : Nonempty (M ≃+* N) := by
  sorry

/-- **The hypotheses can be satisfied.** For every model `K` of Peano arithmetic there is a
countable recursively saturated model `M` that satisfies the same sentences. Moreover, for every
finite subset `A` of `M` some automorphism of `M` that is not the identity fixes every element of
`A`. So the group `Aut(M)` is infinite, and the first theorem is not trivial. -/
theorem exists_countable_model (K : Type) [PA.Model K] :
    ∃ (M : Type) (_ : PA.Model M), Countable M ∧ PA.IsRecursivelySaturated M ∧ (K ≅[PA.lang] M) ∧
      ∀ A : Finset M, ∃ g : RingAut M, (∀ a ∈ A, g a = a) ∧ g ≠ 1 := by
  sorry

end P0031
