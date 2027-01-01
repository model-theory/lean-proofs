module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Recursively saturated models of Peano arithmetic without full satisfaction classes

Let `M` be a model of Peano arithmetic. Formulas can be coded by numbers, and the definition of the
codes makes sense in `M`, too. So `M` has its own formulas and sentences. If `M` is nonstandard,
then some of them have nonstandard length. A *full satisfaction class* on `M` is a set of sentences
in the sense of `M`, with names for the elements of `M`, that satisfies Tarski's inductive
conditions for truth for all such sentences.

The model `M` is *recursively saturated* if the following holds for every recursive set of formulas
in one variable with finitely many parameters from `M`: if every finite part of it is satisfied by
an element of `M`, then one element of `M` satisfies all formulas in it. Every nonstandard model
with a full satisfaction class is recursively saturated (A. H. Lachlan, 1981). Is the converse true?
For countable models it is.

**The question** (H. Kotlarski, S. Krajewski and A. H. Lachlan, *Construction of satisfaction
classes for nonstandard models*, Canad. Math. Bull. 24 (1981), 283–293, page 284). Is there an
uncountable recursively saturated model of Peano arithmetic that has no full satisfaction class?

**The answer** is yes. It is due to S. T. Smith, *Nonstandard definability*, Ann. Pure Appl. Logic
42 (1989), 21–43. Theorem 2.10 of this paper says that every model with a full satisfaction class
has an undefinable class. This is an undefinable set `X` such that for every element `b` the set of
all `x < b` in `X` is definable. And some uncountable recursively saturated models have no
undefinable class. This is a theorem of M. Kaufmann, *A rather classless model*, Proc. Amer. Math.
Soc. 62 (1977), 330–333, who assumes Jensen's principle `◇`, and of S. Shelah, *Models with second
order properties. II. Trees with no undefined branches*, Ann. Math. Logic 14 (1978), 73–87, without
this assumption.

* `P0029.exists_model_without_satisfactionClass`: the answer to the question.
* `P0029.exists_endExtension_without_satisfactionClass`: every countable recursively saturated model
  has an elementary end extension that is recursively saturated, has `ℵ₁` elements and has no full
  satisfaction class.
* `P0029.exists_satisfactionClass_of_countable`: the theorem of Kotlarski, Krajewski and Lachlan for
  countable models. So "uncountable" cannot be omitted in the question.
* `P0029.exists_undefinable_class_of_satisfactionClass`: the theorem of Smith.

The theorems of Kaufmann and Shelah are not among them.

## Conventions

* A model `M` of Peano arithmetic is a set with the elements `0` and `1`, the operations `+` and `·`
  and the order. `[PA.Model M]` says that `M` is such a model, and `∃ (N : Type) (_ : PA.Model N)`
  says that there is such a model `N`. The axioms are those in L. Galeotti and B. Löwe, *Order types
  of models of fragments of Peano arithmetic*, Bull. Symb. Log. 28 (2022), 182–206, Section 2.1.
* `Fin m` is the set `{0, …, m - 1}`, so `a : Fin m → M` is an `m`-tuple of elements of `M`.
  `PA.lang.BoundedFormula (Fin m) 1` consists of the formulas of the language of arithmetic whose
  free variables are among `v₀, …, vₘ₋₁` and `x₀`. For such a formula `φ`, `φ.Realize a ![x]` says
  that `φ` is true in `M` if the value of `vᵢ` is `a i` and the value of `x₀` is `x`.
* `ComputablePred` says that a property of natural numbers can be decided by an algorithm, that is,
  that the set of all numbers with this property is recursive.
* `Set.univ.Definable₁ PA.lang X` says that the set `X` of elements is definable by a formula with
  parameters from `M`, and `Set.univ.Definable₂ PA.lang X` says the same of a set `X` of pairs.
  `X ∩ Set.Iio b` is the set of all `x < b` in `X`.
* `M ↪ₑ[PA.lang] N` consists of the elementary embeddings of `M` into `N`, and `Set.range j` is the
  image of the embedding `j`. `#N` is the number of elements of `N`.
* The models in the first three theorems belong to `Type`. This is no restriction: every countable
  model and every model with `ℵ₁` elements is isomorphic to one that belongs to `Type`.
-/

@[expose] public section

open FirstOrder
open scoped Cardinal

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
this structure is meant whenever formulas are used in such a set `M`. In Lean `funMap` and `RelMap`
give the meaning of the symbols, and `x 0` and `x 1` are the two entries of a pair `x`. -/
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
Notre Dame J. Formal Logic 36 (1995), 505–518, Definition 2. There the formulas form a recursive
sequence instead of a recursive set. This gives the same notion.) -/
def IsRecursivelySaturated (M : Type*) [lang.Structure M] : Prop :=
  ∀ (m : ℕ) (a : Fin m → M) (p : Set (lang.BoundedFormula (Fin m) 1)),
    ComputablePred (fun c : ℕ => ∃ φ ∈ p, code φ = c) →
    (∀ s : Finset (lang.BoundedFormula (Fin m) 1), ↑s ⊆ p → ∃ x : M, ∀ φ ∈ s, φ.Realize a ![x]) →
    ∃ x : M, ∀ φ ∈ p, φ.Realize a ![x]

/-! ### The formulas in the sense of a model

These formulas are elements of `M`. As in the paper of Kotlarski, Krajewski and Lachlan, the
language has no function symbols, and the logical symbols are `¬`, `∨` and `∃`. -/

variable {M : Type*} [Model M]

/-- The **pair** of two elements `x` and `y` of `M`, as an element of `M`. This is a bijection from
`M × M` to `M`. For `M = ℕ` it is the function `Nat.pair`. -/
def pair (x y : M) : M := if x < y then y * y + x else x * x + x + y

namespace Syntax

/-- The variable `vᵢ`. There is one variable for every element `i` of `M`. -/
def var (i : M) : M := pair 0 i

/-- The name of the element `a` of `M`. -/
def name (a : M) : M := pair 1 a

/-- The atomic formula `s = t`. -/
def eq (s t : M) : M := pair 0 (pair s t)

/-- The atomic formula `s + t = u`. -/
def add (s t u : M) : M := pair 1 (pair s (pair t u))

/-- The atomic formula `s · t = u`. -/
def mul (s t u : M) : M := pair 2 (pair s (pair t u))

/-- The formula `¬φ`. -/
def neg (φ : M) : M := pair 3 φ

/-- The formula `φ ∨ ψ`. -/
def or (φ ψ : M) : M := pair 4 (pair φ ψ)

/-- The formula `∃ vᵢ φ`. -/
def ex (i φ : M) : M := pair 5 (pair i φ)

end Syntax

open Syntax

/-- The **terms** are the variables and the names. -/
def IsTerm (t : M) : Prop := (∃ i, t = var i) ∨ ∃ a, t = name a

/-- The set `D` contains all atomic formulas, and with the formulas `φ` and `ψ` it contains `¬φ`,
`φ ∨ ψ` and `∃ vᵢ φ` for every variable `vᵢ`. -/
structure ContainsFormulas (D : Set M) : Prop where
  eq {s t : M} : IsTerm s → IsTerm t → eq s t ∈ D
  add {s t u : M} : IsTerm s → IsTerm t → IsTerm u → add s t u ∈ D
  mul {s t u : M} : IsTerm s → IsTerm t → IsTerm u → mul s t u ∈ D
  neg {φ : M} : φ ∈ D → neg φ ∈ D
  or {φ ψ : M} : φ ∈ D → ψ ∈ D → or φ ψ ∈ D
  ex {φ : M} (i : M) : φ ∈ D → ex i φ ∈ D

/-- The element `φ` is a **formula in the sense of `M`**, with names for elements of `M`: it belongs
to every set with the property `PA.ContainsFormulas` that is definable in `M` with parameters.

This is the same as the arithmetical definition of formulas, applied in `M`. Indeed, the latter
defines a set with this property, and by induction in `M` it is contained in every other definable
set with this property. -/
def IsFormula (φ : M) : Prop :=
  ∀ D : Set M, (Set.univ : Set M).Definable₁ lang D → ContainsFormulas D → φ ∈ D

/-- The term `t` after the **substitution** of the name of `a` for the variable `vᵢ`. -/
def substTerm (i a t : M) : M := if t = var i then name a else t

/-- The function `σ` maps every formula `φ` to the formula that arises from `φ` by the
**substitution** of the name of `a` for all free occurrences of the variable `vᵢ`.

These are the recursive equations for this substitution. By recursion in `M` there is a definable
function with these equations, and by induction in `M` two such functions have the same values for
all formulas in the sense of `M`. -/
structure IsSubstitution (i a : M) (σ : M → M) : Prop where
  definable : (Set.univ : Set M).Definable₂ lang {p | σ p.1 = p.2}
  eq (s t : M) : σ (eq s t) = eq (substTerm i a s) (substTerm i a t)
  add (s t u : M) : σ (add s t u) = add (substTerm i a s) (substTerm i a t) (substTerm i a u)
  mul (s t u : M) : σ (mul s t u) = mul (substTerm i a s) (substTerm i a t) (substTerm i a u)
  neg (φ : M) : σ (neg φ) = neg (σ φ)
  or (φ ψ : M) : σ (or φ ψ) = or (σ φ) (σ ψ)
  ex (j φ : M) : σ (ex j φ) = if j = i then ex j φ else ex j (σ φ)

/-- The element `φ` is a **sentence in the sense of `M`**, with names for elements of `M`: it is a
formula without free variables. In other words, if we substitute a name for a variable in `φ`, then
`φ` does not change. -/
def IsSentence (φ : M) : Prop :=
  IsFormula φ ∧ ∀ i a : M, ∃ σ : M → M, IsSubstitution i a σ ∧ σ φ = φ

/-- The set `S` is a **full satisfaction class** on `M`. It is a set of sentences in the sense of
`M`, with names for the elements of `M`. It contains exactly the true ones among the sentences
`a = b`, `a + b = c` and `a · b = c`. For all sentences in the sense of `M`, including those of
nonstandard length, it satisfies the conditions of Tarski for `¬`, `∨` and `∃`: for example,
`∃ vᵢ φ` belongs to `S` if and only if for some element `a` of `M` the sentence `φ(a)` belongs to
`S`, where `φ(a)` arises from `φ` by the substitution of the name of `a` for `vᵢ`. Induction for
formulas that mention the set `S` is not required. (Kotlarski, Krajewski and Lachlan, page 283.) -/
structure IsFullSatisfactionClass (S : Set M) : Prop where
  isSentence {φ : M} : φ ∈ S → IsSentence φ
  eq_mem_iff (a b : M) : eq (name a) (name b) ∈ S ↔ a = b
  add_mem_iff (a b c : M) : add (name a) (name b) (name c) ∈ S ↔ a + b = c
  mul_mem_iff (a b c : M) : mul (name a) (name b) (name c) ∈ S ↔ a * b = c
  neg_mem_iff {φ : M} : IsSentence φ → (neg φ ∈ S ↔ φ ∉ S)
  or_mem_iff {φ ψ : M} : IsSentence φ → IsSentence ψ → (or φ ψ ∈ S ↔ φ ∈ S ∨ ψ ∈ S)
  ex_mem_iff {i φ : M} : IsSentence (ex i φ) →
    (ex i φ ∈ S ↔ ∃ (a : M) (σ : M → M), IsSubstitution i a σ ∧ σ φ ∈ S)

end PA

namespace P0029

/-- **The answer to the question of Kotlarski, Krajewski and Lachlan** (S. T. Smith). There is an
uncountable recursively saturated model of Peano arithmetic that has no full satisfaction class. It
has `ℵ₁` elements. -/
theorem exists_model_without_satisfactionClass :
    ∃ (N : Type) (_ : PA.Model N), PA.IsRecursivelySaturated N ∧ #N = ℵ₁ ∧
      ¬∃ S : Set N, PA.IsFullSatisfactionClass S := by
  sorry

/-- **Every countable recursively saturated model** `M` of Peano arithmetic has an elementary end
extension `N` that is recursively saturated, has `ℵ₁` elements and has no full satisfaction class.
Here "end extension" means that the image of `M` is an initial segment of `N`. Moreover, every
element of `N` has only countably many predecessors. -/
theorem exists_endExtension_without_satisfactionClass (M : Type) [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) :
    ∃ (N : Type) (_ : PA.Model N) (j : M ↪ₑ[PA.lang] N), (∀ x y, y < j x → y ∈ Set.range j) ∧
      (∀ a : N, (Set.Iio a).Countable) ∧ PA.IsRecursivelySaturated N ∧ #N = ℵ₁ ∧
        ¬∃ S : Set N, PA.IsFullSatisfactionClass S := by
  sorry

/-- **The theorem of Kotlarski, Krajewski and Lachlan.** Every countable recursively saturated model
of Peano arithmetic has a full satisfaction class. -/
theorem exists_satisfactionClass_of_countable (M : Type) [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) : ∃ S : Set M, PA.IsFullSatisfactionClass S := by
  sorry

/-- **The theorem of Smith** (*Nonstandard definability*, Theorem 2.10). Every model `M` of Peano
arithmetic with a full satisfaction class has an undefinable class. This is a set `X` of elements of
`M` that is not definable with parameters, although for every `b` in `M` the set of all `x < b` in
`X` is definable with parameters. -/
theorem exists_undefinable_class_of_satisfactionClass {M : Type*} [PA.Model M] {S : Set M}
    (hS : PA.IsFullSatisfactionClass S) :
    ∃ X : Set M, (∀ b : M, (Set.univ : Set M).Definable₁ PA.lang (X ∩ Set.Iio b)) ∧
      ¬(Set.univ : Set M).Definable₁ PA.lang X := by
  sorry

end P0029
