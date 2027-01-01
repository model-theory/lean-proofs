module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Lofty models of Peano arithmetic without recursively saturated simple extensions

Let `M` be a nonstandard model of Peano arithmetic, and consider the recursive sets `p` of formulas
in one variable with finitely many parameters from `M` such that every finite part of `p` is
satisfied by an element of `M`. The model `M` is *recursively saturated* if for every such `p` one
element of `M` satisfies all formulas in `p`. M. Kaufmann and J. H. Schmerl, *Saturation and simple
extensions of models of Peano arithmetic*, Ann. Pure Appl. Logic 27 (1984), 109–136, introduced a
weaker property, in which a small set takes the place of the single element. The model `M` is
*`e`-lofty*, for an element `e` of `M`, if for every such `p` there is a definable set `R` with
exactly `e` elements in the sense of `M` such that every finite part of `p` is satisfied by an
element of `R`. It is *lofty* if it is `e`-lofty for some `e`.

An elementary extension of `M` is *simple* if it is generated over `M` by one element. Kaufmann and
Schmerl proved that every model with a recursively saturated simple elementary extension is lofty,
and that the converse is true for countable models. Two questions were open:

1. Does every lofty model have a simple elementary extension that is recursively saturated? (M.
Kaufmann and J. H. Schmerl, *Remarks on weak notions of saturation in models of Peano arithmetic*,
J. Symb. Log. 52 (1987), 129–148; the question goes back to the article of 1984.)

2. Is there an `ω₁`-like lofty model that is not recursively saturated? (R. Kossak and J. H.
Schmerl, *The Structure of Models of Peano Arithmetic*, 2006, Chapter 12, Question 16.) A model is
*`ω₁`-like* if it has `ℵ₁` elements, but only countably many elements below every element.

The two questions belong together. Kaufmann and Schmerl showed the following. If there is a lofty
model without a recursively saturated simple elementary extension, then there is also an `ω₁`-like
one, and such models are not recursively saturated. So a negative answer to the first question gives
a positive answer to the second one.

The questions and the results are quoted here after J. H. Schmerl, *Lofty models of Peano
arithmetic*, arXiv:2002.06639v1, page 1, cited below as [S], and after the paper on the theorems of
this file. The preprint [S] announced the opposite answers to both questions, in its Corollary 2 and
Theorem 1. Its author has withdrawn it.

**The answer to the first question is no, and the answer to the second one is yes.**

* `P0028.exists_omegaOneLike`: the main theorem. Every completion of Peano arithmetic has an
  `ω₁`-like model that is `e`-lofty for every nonstandard `e`, but is not recursively saturated and
  has no recursively saturated simple elementary extension.
* `P0028.exists_isLofty_forall_not_isRecursivelySaturated`: the answer to the first question.
* `P0028.exists_isOmegaOneLike_isLofty_not_isRecursivelySaturated`: the answer to the second
  question.
* `P0028.exists_isNonstandard_forall_not_isLofty`: a check of the definition. Some nonstandard
  models are not lofty, so loftiness is a proper condition.

## Conventions

* A model `M` of Peano arithmetic is a set with the elements `0` and `1`, the operations `+` and `·`
  and the order. `[PA.Model M]` says that `M` is such a model. The axioms are those in L. Galeotti
  and B. Löwe, *Order types of models of fragments of Peano arithmetic*, Bull. Symb. Log. 28 (2022),
  182–206, Section 2.1.
* `Fin m` is the set `{0, …, m - 1}`, so `a : Fin m → M` is an `m`-tuple of elements of `M`.
  `PA.lang.BoundedFormula (Fin m) 1` consists of the formulas of the language of arithmetic whose
  free variables are among `v₀, …, vₘ₋₁` and `x₀`. For such a formula `φ`, `φ.Realize a ![x]` says
  that `φ` is true in `M` if the value of `vᵢ` is `a i` and the value of `x₀` is `x`.
* `ComputablePred` says that a property of natural numbers can be decided by an algorithm, that is,
  that the set of all numbers with this property is recursive.
* `A.Definable₁ PA.lang S` says that the set `S` of elements is definable by a formula of the
  language `PA.lang` with parameters from the set `A`, and `A.Definable₂ PA.lang S` says the same
  for a set `S` of pairs. `Set.univ` is the set of all elements. So
  `Set.univ.Definable₂ PA.lang {p | f p.1 = p.2}` says that the function `f` is definable with
  arbitrary parameters.
* `Set.BijOn f A B` says that `f` maps the set `A` bijectively onto the set `B`.
* `M ↪ₑ[PA.lang] N` consists of the elementary embeddings from `M` to `N`, that is, of the maps
  `j : M → N` such that every tuple of elements of `M` satisfies the same formulas in `M` as its
  image in `N`. So `N` is an elementary extension of `M`, if `M` is identified with the image
  `Set.range j`.
* `PA.lang.ElementarySubstructure N` consists of the elementary submodels of `N`. If `A` is one of
  them, then `(A : Set N)` is the set of its elements.
* `#M` is the cardinality of `M`, and `ℵ₁` is the first uncountable cardinal.
* If `n` is a natural number, then `(n : M)` is the element `1 + … + 1` of `M` with `n` summands. So
  `∀ n : ℕ, (n : M) < e` says that `e` is nonstandard.
* `K ≅[PA.lang] M` says that the models `K` and `M` satisfy the same sentences. The completions of
  Peano arithmetic are the sets of all sentences that are true in a model `K`. So a theorem on every
  model `K` as the first one is a theorem on every completion.
* The models belong to `Type`. A simple extension of `M` has as many elements as `M`, so this is no
  restriction for the extensions `N`.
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

/-- The model `M` is **nonstandard**: it has an element that is larger than all natural numbers.
This holds if and only if `M` is not isomorphic to `ℕ`. -/
def IsNonstandard (M : Type*) [Model M] : Prop := ∃ c : M, ∀ n : ℕ, (n : M) < c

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

/-! ### Lofty models and simple extensions -/

section

open Cardinal

/-- The model `M` is **`ω₁`-like**: it has `ℵ₁` elements, but for every `a` in `M` there are only
countably many elements below `a`. (R. Kossak, *63 years of the MacDowell–Specker theorem*,
arXiv:2208.03156v2, page 2, for every cardinal.) -/
def IsOmegaOneLike (M : Type) [LT M] : Prop :=
  #M = ℵ₁ ∧ ∀ a : M, {x | x < a}.Countable

variable {M : Type} [Model M]

/-- The set `R` has **exactly `e` elements in the sense of `M`**: there is a function, definable
with parameters, that maps the set of all `i < e` bijectively onto `R`. ([S], Definition 3, where
this is written `M ⊨ |R| = e`.) -/
def HasCard (R : Set M) (e : M) : Prop :=
  ∃ f : M → M, (Set.univ : Set M).Definable₂ lang {p | f p.1 = p.2} ∧ Set.BijOn f {i | i < e} R

/-- The model `M` is **`e`-lofty**. Let `a` be a finite tuple of elements of `M`, and let `p` be a
recursive set of formulas `φ(v, x)` such that for every finite subset `s` of `p` some element `x` of
`M` satisfies `φ(a, x)` for all `φ` in `s`. Then there is a set `R` with exactly `e` elements in the
sense of `M` such that for every finite subset `s` of `p` some element `x` of `R` satisfies
`φ(a, x)` for all `φ` in `s`. ([S], Definition 3, which is Definition 1.4 of Kaufmann and Schmerl.
There `M` has to be nonstandard. The standard model is not `e`-lofty for any `e`.) -/
def IsLofty (e : M) : Prop :=
  ∀ (m : ℕ) (a : Fin m → M) (p : Set (lang.BoundedFormula (Fin m) 1)),
    ComputablePred (fun c : ℕ => ∃ φ ∈ p, code φ = c) →
    (∀ s : Finset (lang.BoundedFormula (Fin m) 1), ↑s ⊆ p → ∃ x : M, ∀ φ ∈ s, φ.Realize a ![x]) →
    ∃ R : Set M, HasCard R e ∧
      ∀ s : Finset (lang.BoundedFormula (Fin m) 1), ↑s ⊆ p → ∃ x ∈ R, ∀ φ ∈ s, φ.Realize a ![x]

/-- The elementary extension `N` of `M` that is given by `j` is **simple**: it is generated over `M`
by one element `w`. In other words, no proper elementary submodel of `N` contains `M` and `w`. The
case `N = M` is allowed. ([S], page 2.) -/
def IsSimpleExtension {N : Type} [Model N] (j : M ↪ₑ[lang] N) : Prop :=
  ∃ w : N, ∀ A : lang.ElementarySubstructure N, Set.range j ⊆ A → w ∈ A → (A : Set N) = Set.univ

end

end PA

namespace P0028

/-- **The main theorem.** For every model `K` of Peano arithmetic there is an `ω₁`-like model `M`
that satisfies the same sentences and has the following properties. It is `e`-lofty for every
nonstandard element `e`. It is not recursively saturated. And no simple elementary extension `N` of
`M` is recursively saturated. -/
theorem exists_omegaOneLike (K : Type) [PA.Model K] :
    ∃ (M : Type) (_ : PA.Model M), (K ≅[PA.lang] M) ∧ PA.IsOmegaOneLike M ∧
      (∀ e : M, (∀ n : ℕ, (n : M) < e) → PA.IsLofty e) ∧ ¬ PA.IsRecursivelySaturated M ∧
      ∀ (N : Type) [PA.Model N] (j : M ↪ₑ[PA.lang] N), PA.IsSimpleExtension j →
        ¬ PA.IsRecursivelySaturated N := by
  sorry

/-- **The answer to the question of Kaufmann and Schmerl is no.** There is a nonstandard lofty model
`M` of Peano arithmetic that has no recursively saturated simple elementary extension. -/
theorem exists_isLofty_forall_not_isRecursivelySaturated :
    ∃ (M : Type) (_ : PA.Model M), PA.IsNonstandard M ∧ (∃ e : M, PA.IsLofty e) ∧
      ¬ ∃ (N : Type) (_ : PA.Model N) (j : M ↪ₑ[PA.lang] N), PA.IsSimpleExtension j ∧
        PA.IsRecursivelySaturated N := by
  sorry

/-- **The answer to the question of Kossak and Schmerl is yes.** There is an `ω₁`-like lofty model
of Peano arithmetic that is not recursively saturated. -/
theorem exists_isOmegaOneLike_isLofty_not_isRecursivelySaturated :
    ∃ (M : Type) (_ : PA.Model M), PA.IsOmegaOneLike M ∧ (∃ e : M, PA.IsLofty e) ∧
      ¬ PA.IsRecursivelySaturated M := by
  sorry

/-- **Some nonstandard models are not lofty.** There is a nonstandard model `M` of Peano arithmetic
that is not `e`-lofty for any `e`. -/
theorem exists_isNonstandard_forall_not_isLofty :
    ∃ (M : Type) (_ : PA.Model M), PA.IsNonstandard M ∧ ∀ e : M, ¬ PA.IsLofty e := by
  sorry

end P0028
