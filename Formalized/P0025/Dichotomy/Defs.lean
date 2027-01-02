module

public import Formalized.P0025.Language
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Computability.RE
public import Mathlib.Computability.TuringDegree
public import Mathlib.ModelTheory.Substructures

/-!
# P0025: models of weak theories of arithmetic

This file contains the definitions for the theorems of the paper on P0025, *A dichotomy for
nonstandard models of weak arithmetic, and a problem of Kaye*. The language `{0, S, +, ·, <}`, its
structure on `ℕ`, the `E₁` formulas and the theory `∀E₁(ℕ)` are defined in
`Formalized.P0025.Language`.

* `P0025.Question.IsStandard x`: the element `x` of a structure is the value of a term `S(…S(0)…)`.
  A structure is *nonstandard* (`P0025.Question.IsNonstandard`) if it has other elements.
* `P0025.Question.IsModelPAMinus M`: the structure `M` is a model of the theory `PA⁻`.
* `P0025.Question.SatisfiesInduction M φ`: the axiom of induction for `φ`, with parameters, is true
  in `M`. With this notion we define the models of Peano arithmetic
  (`P0025.Question.IsModelPA`) and of the theory `IE₁⁻` of induction for `E₁` formulas without
  parameters (`P0025.Question.IsModelIE₁Minus`).
* `P0025.Question.HasPASegment M`: the structure `M` has a nonstandard initial segment that
  satisfies Peano arithmetic.
* `P0025.Question.IsDelta0`: the `Δ₀` formulas, all of whose quantifiers are bounded.
* `P0025.Question.IsPADegree B` and `P0025.Question.IsPADegreeOver B K`: the set `B` of natural
  numbers is of PA degree, and of PA degree over the set `K`.
* `P0025.Question.IsRecursivelySaturated A`: recursive saturation, for structures with one binary
  operation.

An axiom of a theory is written as a condition on the structure `M`. In all these conditions the
variables range over the elements of `M`, as in the definition of truth.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

namespace P0025.Question

/-! ### The operations of a structure -/

section Operations

variable {M : Type u} [lang.Structure M]

/-- The sum of two elements of a structure for the language of arithmetic. -/
abbrev opAdd (x y : M) : M := funMap addSymb ![x, y]

/-- The product of two elements of a structure for the language of arithmetic. -/
abbrev opMul (x y : M) : M := funMap mulSymb ![x, y]

/-- The successor `S(x)` of an element of a structure for the language of arithmetic. -/
abbrev opSucc (x : M) : M := funMap succSymb ![x]

/-- The order of a structure for the language of arithmetic. -/
abbrev opLt (x y : M) : Prop := RelMap ltSymb ![x, y]

variable (M) in
/-- The element `0` of a structure for the language of arithmetic. -/
abbrev opZero : M := funMap zeroSymb ![]

@[inherit_doc] scoped infixl:65 " +ₘ " => opAdd
@[inherit_doc] scoped infixl:70 " ·ₘ " => opMul
@[inherit_doc] scoped infix:50 " <ₘ " => opLt

variable (M) in
/-- The value of the term `S(…S(0)…)` with `n` symbols `S`. -/
def num : ℕ → M
  | 0 => opZero M
  | n + 1 => opSucc (num n)

/-- An element of a structure is **standard** if it is the value of a term `S(…S(0)…)`. -/
def IsStandard (x : M) : Prop := ∃ n : ℕ, num M n = x

variable (M) in
/-- A structure is **nonstandard** if it has an element that is not standard. -/
def IsNonstandard : Prop := ∃ x : M, ¬ IsStandard x

end Operations

/-! ### Theories -/

section Theories

variable (M : Type u) [lang.Structure M]

/-- `M` is a model of the theory **`PA⁻`**. These are its axioms. They say that `M` is the
nonnegative part of a commutative discretely ordered ring in which `S(0)` is the least positive
element, and that `S(x)` is `x + S(0)`. (R. Kaye, *Models of Peano arithmetic*, Oxford University
Press, 1991, Section 2.1, with the symbol `1` instead of `S`.) -/
structure IsModelPAMinus : Prop where
  add_assoc (x y z : M) : x +ₘ y +ₘ z = x +ₘ (y +ₘ z)
  add_comm (x y : M) : x +ₘ y = y +ₘ x
  mul_assoc (x y z : M) : x ·ₘ y ·ₘ z = x ·ₘ (y ·ₘ z)
  mul_comm (x y : M) : x ·ₘ y = y ·ₘ x
  mul_add (x y z : M) : x ·ₘ (y +ₘ z) = x ·ₘ y +ₘ x ·ₘ z
  add_zero (x : M) : x +ₘ opZero M = x
  mul_zero (x : M) : x ·ₘ opZero M = opZero M
  mul_one (x : M) : x ·ₘ opSucc (opZero M) = x
  succ_eq (x : M) : opSucc x = x +ₘ opSucc (opZero M)
  lt_irrefl (x : M) : ¬ x <ₘ x
  lt_trans (x y z : M) : x <ₘ y → y <ₘ z → x <ₘ z
  lt_trichotomy (x y : M) : x <ₘ y ∨ x = y ∨ y <ₘ x
  add_lt_add (x y z : M) : x <ₘ y → x +ₘ z <ₘ y +ₘ z
  mul_lt_mul (x y z : M) : opZero M <ₘ z → x <ₘ y → x ·ₘ z <ₘ y ·ₘ z
  exists_add_eq (x y : M) : x <ₘ y → ∃ z, x +ₘ z = y
  zero_le (x : M) : opZero M <ₘ x ∨ opZero M = x
  zero_lt_one : opZero M <ₘ opSucc (opZero M)
  one_le (x : M) : opZero M <ₘ x → opSucc (opZero M) <ₘ x ∨ opSucc (opZero M) = x

/-- `M` satisfies the axiom of **induction** for the formula `φ(x₀, …, xₙ₋₁, y)`: for all parameters
`a₀, …, aₙ₋₁`, if `φ(a₀, …, aₙ₋₁, 0)` is true, and if `φ(a₀, …, aₙ₋₁, y)` implies
`φ(a₀, …, aₙ₋₁, S(y))` for every `y`, then `φ(a₀, …, aₙ₋₁, y)` is true for every `y`. Here
`Fin.snoc a y` is the tuple `(a₀, …, aₙ₋₁, y)`, and `φ.Realize default v` says that `φ` is true for
the tuple `v`. -/
def SatisfiesInduction {n : ℕ} (φ : lang.BoundedFormula Empty (n + 1)) : Prop :=
  ∀ a : Fin n → M, φ.Realize default (Fin.snoc a (opZero M) : Fin (n + 1) → M) →
    (∀ y : M, φ.Realize default (Fin.snoc a y : Fin (n + 1) → M) →
      φ.Realize default (Fin.snoc a (opSucc y) : Fin (n + 1) → M)) →
    ∀ y : M, φ.Realize default (Fin.snoc a y : Fin (n + 1) → M)

/-- `M` is a model of **Peano arithmetic**: a model of `PA⁻` that satisfies induction for all
formulas. -/
structure IsModelPA : Prop where
  paMinus : IsModelPAMinus M
  induction {n : ℕ} (φ : lang.BoundedFormula Empty (n + 1)) : SatisfiesInduction M φ

/-- `M` is a model of the theory **`IE₁⁻`**: a model of `PA⁻` that satisfies induction for all `E₁`
formulas without parameters, that is, with a single free variable. -/
structure IsModelIE₁Minus : Prop where
  paMinus : IsModelPAMinus M
  induction (φ : lang.BoundedFormula Empty (0 + 1)) : IsE₁ φ → SatisfiesInduction M φ

/-- `M` has a nonstandard **initial segment that satisfies Peano arithmetic**: a subset `J` that is
closed under the operations, contains with each element all smaller ones, has an element that is not
standard, and is a model of Peano arithmetic with the operations and the order of `M`. -/
def HasPASegment : Prop :=
  ∃ J : lang.Substructure M, (∀ x ∈ J, ∀ y : M, y <ₘ x → y ∈ J) ∧ (∃ x ∈ J, ¬ IsStandard x) ∧
    IsModelPA J

end Theories

/-! ### Bounded quantifiers -/

/-- The formula `∀ xₙ, xₙ < t → φ`, that is, `∀ xₙ < t, φ`. Here `t` is a term in the variables
`x₀, …, xₙ₋₁`, and `φ` is a formula with the free variables `x₀, …, xₙ`. -/
def allLt {n : ℕ} (t : lang.Term (Empty ⊕ Fin n)) (φ : lang.BoundedFormula Empty (n + 1)) :
    lang.BoundedFormula Empty n :=
  (ltSymb.boundedFormula₂ (.var (.inr (Fin.last n))) (t.relabel (Sum.map id Fin.castSucc))).imp φ
    |>.all

/-- The **`Δ₀` formulas**: the formulas that are built from quantifier-free formulas with
implications (so also with negations, conjunctions and disjunctions) and bounded quantifiers. -/
inductive IsDelta0 : ∀ {n : ℕ}, lang.BoundedFormula Empty n → Prop
  /-- Every quantifier-free formula is a `Δ₀` formula. -/
  | of_isQF {n : ℕ} {φ : lang.BoundedFormula Empty n} (h : φ.IsQF) : IsDelta0 φ
  /-- If `φ` and `ψ` are `Δ₀` formulas, then `φ → ψ` is a `Δ₀` formula. -/
  | imp {n : ℕ} {φ ψ : lang.BoundedFormula Empty n} (h : IsDelta0 φ) (h' : IsDelta0 ψ) :
      IsDelta0 (φ.imp ψ)
  /-- If `φ` is a `Δ₀` formula, then `∃ x < t, φ` is a `Δ₀` formula. -/
  | exLt {n : ℕ} (t : lang.Term (Empty ⊕ Fin n)) {φ : lang.BoundedFormula Empty (n + 1)}
      (h : IsDelta0 φ) : IsDelta0 (exLt t φ)
  /-- If `φ` is a `Δ₀` formula, then `∀ x < t, φ` is a `Δ₀` formula. -/
  | allLt {n : ℕ} (t : lang.Term (Empty ⊕ Fin n)) {φ : lang.BoundedFormula Empty (n + 1)}
      (h : IsDelta0 φ) : IsDelta0 (allLt t φ)

/-- The formula `φ(y)` **defines `ℕ` in `M`**: an element of `M` satisfies it if and only if it is
standard. -/
def DefinesStandard (φ : lang.BoundedFormula Empty 1) (M : Type u) [lang.Structure M] : Prop :=
  ∀ y : M, φ.Realize default ![y] ↔ IsStandard y

/-! ### Oracles, trees and PA degrees -/

/-- The set `B` of natural numbers as an oracle: the function on `ℕ` with the value `1` on `B` and
the value `0` elsewhere. -/
noncomputable def oracle (B : Set ℕ) : Set (ℕ →. ℕ) := {((B.indicator 1 : ℕ → ℕ) : ℕ →. ℕ)}

/-- A **binary tree** is a set of finite sequences of zeros and ones that contains all initial
segments of its members. -/
def IsBinaryTree (D : Set (List Bool)) : Prop := ∀ s t : List Bool, s <+: t → t ∈ D → s ∈ D

/-- The infinite sequence `f` is a **path** of `D`: all finite initial segments `f(0), …, f(n - 1)`
belong to `D`. -/
def IsPath (D : Set (List Bool)) (f : ℕ → Bool) : Prop := ∀ n : ℕ, (List.range n).map f ∈ D

/-- The set `B` is of **PA degree over** the set `K`: every infinite binary tree that is computable
from `K` has an infinite path that is computable from `B`. -/
def IsPADegreeOver (B K : Set ℕ) : Prop :=
  ∀ D : Set (List Bool), IsBinaryTree D → D.Infinite →
    ComputableIn (oracle K) (D.indicator 1 : List Bool → ℕ) →
    ∃ f : ℕ → Bool, IsPath D f ∧ ComputableIn (oracle B) f

/-- The set `B` is of **PA degree**: every infinite computable binary tree has an infinite path that
is computable from `B`. -/
def IsPADegree (B : Set ℕ) : Prop :=
  ∀ D : Set (List Bool), IsBinaryTree D → D.Infinite →
    Computable (D.indicator 1 : List Bool → ℕ) →
    ∃ f : ℕ → Bool, IsPath D f ∧ ComputableIn (oracle B) f

section Computable

variable {M : Type} [lang.Structure M]

/-- The addition of `M` is computable from `B`. Here the universe of `M` is identified with the set
`ℕ` by means of the bijection `e`. -/
def AddComputableFrom (e : M ≃ ℕ) (B : Set ℕ) : Prop :=
  ComputableIn₂ (oracle B) fun m n : ℕ => e (e.symm m +ₘ e.symm n)

/-- The multiplication of `M` is computable from `B`. Here the universe of `M` is identified with
the set `ℕ` by means of the bijection `e`. -/
def MulComputableFrom (e : M ≃ ℕ) (B : Set ℕ) : Prop :=
  ComputableIn₂ (oracle B) fun m n : ℕ => e (e.symm m ·ₘ e.symm n)

/-- All operations and the order of `M` are computable from `B`. Here the universe of `M` is
identified with the set `ℕ` by means of the bijection `e`. -/
structure ComputableFrom (e : M ≃ ℕ) (B : Set ℕ) : Prop where
  succ : ComputableIn (oracle B) fun m : ℕ => e (opSucc (e.symm m))
  add : AddComputableFrom e B
  mul : MulComputableFrom e B
  lt : ComputableIn₂ (oracle B) fun m n : ℕ => ({k : ℕ | e.symm k <ₘ e.symm n}.indicator 1 m : ℕ)

end Computable

/-! ### Recursive saturation of the addition -/

/-- The symbol `+`, with 2 arguments. -/
inductive AddFunc : ℕ → Type
  | add : AddFunc 2

/-- The language with the single symbol `+`. -/
abbrev addLang : Language := ⟨AddFunc, fun _ => Empty⟩

/-- The structure `(M, +)`. -/
@[instance_reducible]
def addStructure (M : Type u) [lang.Structure M] : addLang.Structure M where
  funMap
    | .add, v => v 0 +ₘ v 1

/-- The Gödel number of a term in the variables `y₀, …, yₘ₋₁` and `x₀, …, xₙ₋₁`. Here `Nat.pair` is
a bijection from `ℕ × ℕ` to `ℕ`. -/
def termCode {m n : ℕ} : addLang.Term (Fin m ⊕ Fin n) → ℕ
  | .var (.inl i) => Nat.pair 0 i
  | .var (.inr i) => Nat.pair 1 i
  | .func .add t => Nat.pair 2 (Nat.pair (termCode (t 0)) (termCode (t 1)))

/-- The Gödel number of a formula with the free variables `y₀, …, yₘ₋₁` and `x₀, …, xₙ₋₁`. In
Mathlib formulas are built from `⊥`, equations and relations with `→` and `∀`. -/
def formulaCode {m : ℕ} : {n : ℕ} → addLang.BoundedFormula (Fin m) n → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal t₁ t₂ => Nat.pair 1 (Nat.pair (termCode t₁) (termCode t₂))
  | _, .rel R _ => nomatch R
  | _, .imp φ ψ => Nat.pair 2 (Nat.pair (formulaCode φ) (formulaCode ψ))
  | _, .all φ => Nat.pair 3 (formulaCode φ)

/-- The structure `A` with one binary operation is **recursively saturated**. Let `b` be a finite
tuple of elements of `A`, and let `p` be a computable set of formulas `φ(y, x)`; this means that the
set of the Gödel numbers of the formulas in `p` is computable. If for every finite subset `s` of `p`
some element `x` of `A` satisfies `φ(b, x)` for all `φ` in `s`, then some element `x` of `A`
satisfies `φ(b, x)` for all `φ` in `p`. -/
def IsRecursivelySaturated (A : Type u) [addLang.Structure A] : Prop :=
  ∀ (m : ℕ) (b : Fin m → A) (p : Set (addLang.BoundedFormula (Fin m) 1)),
    ComputablePred (fun c : ℕ => ∃ φ ∈ p, formulaCode φ = c) →
    (∀ s : Finset (addLang.BoundedFormula (Fin m) 1), ↑s ⊆ p →
      ∃ x : A, ∀ φ ∈ s, φ.Realize b ![x]) →
    ∃ x : A, ∀ φ ∈ p, φ.Realize b ![x]

end P0025.Question
