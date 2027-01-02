module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Computability.RE
public import Mathlib.Computability.TuringDegree
public import Mathlib.Data.List.TFAE
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Substructures

/-!
# The theory `∀E₁(ℕ)` has no nonstandard computable model

S. Tennenbaum proved in 1959 that Peano arithmetic has no nonstandard computable model. How weak can
a theory of arithmetic be so that this remains true? A formula of the language `{0, S, +, ·, <}` is
*bounded existential*, or an `E₁` formula, if it consists of quantifiers `∃ x < t`, where the term
`t` does not contain `x`, in front of a quantifier-free formula. The theory `∀E₁(ℕ)` is the set of
all sentences `∀ x₁ … xₙ, φ(x₁, …, xₙ)` with an `E₁` formula `φ` that are true in `ℕ`. R. Kaye,
*Diophantine induction*, Ann. Pure Appl. Logic 46 (1990), Problem 6.6, asked:

*Are there any nonstandard recursive models of `∀E₁(ℕ)`?*

By results of Kaye, this is equivalent to the same question for the theory `IE₁⁻` of parameter-free
induction for `E₁` formulas (P. D'Aquino, *Toward the limits of the Tennenbaum phenomenon*, Notre
Dame J. Formal Logic 38 (1997), Theorem 1.2). The following was known. The theory of induction for
`E₁` formulas with parameters has no nonstandard computable model, by theorems of G. Wilmers and J.
Paris. The theory of induction for quantifier-free formulas has one, by a theorem of J. Shepherdson.
For `∀E₁(ℕ)`, Kaye reduced the question to the existence of a certain slowly growing function whose
graph is defined by an `E₁` formula (Proposition 6.7, with a sketch of the proof). D'Aquino proved
that the answer is no for the analogous theory in a language with one more function symbol.

**The answer is no.** The theorems below are those of the introduction of the paper *A dichotomy for
nonstandard models of weak arithmetic, and a problem of Kaye*, and its Proposition 2.3, in the order
of the paper. They are about the nonstandard models of the theory `PA⁻`, whose axioms say that the
model is the nonnegative part of a discretely ordered ring, and of the two stronger theories
`∀E₁(ℕ)` and `IE₁⁻`.

* `P0025.exists_formula_dichotomy` (Theorem 1.2): a nonstandard model of `PA⁻` either has a
  nonstandard initial segment that satisfies Peano arithmetic, or it defines its standard part, and
  always by the same formula.
* `P0025.exists_sentence_hasPASegment`, `P0025.hasPASegment_of_models_trueForallE₁`,
  `P0025.not_exists_nonstandard_computable_model` (Theorem 1.3): one sentence of `∀E₁(ℕ)` excludes
  the second case; so `∀E₁(ℕ)` excludes it, and this gives the answer to the question.
* `P0025.hasPASegment_of_models_IE₁Minus`, `P0025.not_exists_nonstandard_computable_model_IE₁Minus`
  (Corollary 1.4): the same for `IE₁⁻`.
* `P0025.tfae_oracle_trueForallE₁`, `P0025.tfae_oracle_IE₁Minus` (Corollary 1.5): the oracles from
  which a nonstandard model of `∀E₁(ℕ)` or of `IE₁⁻` can be computed.
  `P0025.haltingSet_turingReducible_add_and_mul` is a consequence: the halting problem can be
  computed from the addition, and also from the multiplication, of a nonstandard model of `∀E₁(ℕ)`.
* `P0025.isRecursivelySaturated_add` (Corollary 1.6): if `M` is a nonstandard model of `∀E₁(ℕ)` or
  of `IE₁⁻`, then the structure `(M, +)` is recursively saturated.
* `P0025.exists_E₁_function` (Theorem 1.7): a slowly growing function with an `E₁` definition.
* `P0025.not_computable_add_and_mul` (Proposition 2.3): Tennenbaum's argument for models with a
  nonstandard initial segment that satisfies Peano arithmetic.
* `P0025.isNonstandard_iff_isEmpty_equiv`, `P0025.isModelIE₁Minus_of_models_trueForallE₁`,
  `P0025.exists_nonstandard_model_equiv_nat` are checks of the definitions: a model of `PA⁻` is
  nonstandard if and only if it is not isomorphic to `ℕ`; all models of `∀E₁(ℕ)` are models of
  `IE₁⁻`; and `∀E₁(ℕ)` has nonstandard models with the universe `ℕ`. So the theorems on nonstandard
  models are not true for the reason that there are no such models.

## Conventions

* *Models with the universe `ℕ`.* The set `ℕ` with its usual operations is the standard model. In
  order to speak of another model with the universe `ℕ`, we take a model `M` on any set together
  with a bijection `e : M ≃ ℕ`. So every element `x` of `M` has a number `e x`, and `e.symm m` is
  the element with the number `m`. A function or a relation on `M` is computable if the
  corresponding function or relation for the numbers of the elements is computable.
* From Mathlib: `L.Structure M` is the set of the structures on `M` for the language `L`, and
  `funMap f x` and `RelMap R x` are the value of the function symbol `f` and the truth value of the
  relation symbol `R` at the tuple `x` in a structure. `![x]` and `![x, y]` are tuples of length 1
  and 2, and `v 0`, `v 1` are the entries of a tuple `v`. `M ⊨ σ` says that the sentence `σ` is true
  in `M`, and `M ⊨ T` says that `M` is a model of `T`.
* The elements of `lang.BoundedFormula Empty n` are the formulas with the free variables
  `x₀, …, xₙ₋₁`, and `φ.IsQF` says that `φ` has no quantifiers. `φ.Realize default v` says that `φ`
  is true for the tuple `v` of length `n`. `φ.alls` is the sentence `∀ x₀ … xₙ₋₁, φ`. If `φ` has the
  free variables `x₀, …, xₙ`, then `φ.ex` and `φ.all` are the formulas `∃ xₙ, φ` and `∀ xₙ, φ`.
  `⊓` is the conjunction, and `φ.imp ψ` is `φ → ψ`.
* `Computable f` and `Computable₂ f` say that the function `f` of one variable or of two variables
  is computable, and `ComputablePred R` says that the relation `R` is decidable. `ComputableIn O f`
  and `ComputableIn₂ O f` say the same of `f` if the functions in the set `O` can be used as
  oracles. `A.indicator 1` is the function with the value `1` on the set `A` and `0` elsewhere.
* `M : Type u` says that `M` is a set. The letter `u` is a parameter of Lean for the size of sets.
  It is arbitrary, and the formula in Theorem 1.2 and the sentence in Theorem 1.3 do not depend on
  it: in the proof they are given by definitions in which `u` does not occur.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

namespace P0025

namespace Question

/-! ### The language of arithmetic -/

/-- The function symbols `0`, `S`, `+` and `·`, with 0, 1, 2 and 2 arguments. -/
inductive Func : ℕ → Type
  | zero : Func 0
  | succ : Func 1
  | add : Func 2
  | mul : Func 2

/-- The relation symbol `<`, with 2 arguments. -/
inductive Rel : ℕ → Type
  | lt : Rel 2

/-- The language `{0, S, +, ·, <}` of arithmetic. -/
abbrev lang : Language := ⟨Func, Rel⟩

/-- The symbol `0`. -/
abbrev zeroSymb : lang.Functions 0 := Func.zero

/-- The symbol `S`. -/
abbrev succSymb : lang.Functions 1 := Func.succ

/-- The symbol `+`. -/
abbrev addSymb : lang.Functions 2 := Func.add

/-- The symbol `·`. -/
abbrev mulSymb : lang.Functions 2 := Func.mul

/-- The symbol `<`. -/
abbrev ltSymb : lang.Relations 2 := Rel.lt

/-- The standard model `ℕ`: the symbols have their usual meaning. As an `instance`, it is meant
whenever `ℕ` is used as a structure below. -/
instance instStructureNat : lang.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .succ, v => v 0 + 1
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap
    | .lt, v => v 0 < v 1

section Operations

variable {M : Type u} [lang.Structure M]

/-- The sum of two elements of a structure `M` for the language of arithmetic, written `x +ₘ y`. -/
abbrev opAdd (x y : M) : M := funMap addSymb ![x, y]

/-- The product of two elements of `M`, written `x ·ₘ y`. -/
abbrev opMul (x y : M) : M := funMap mulSymb ![x, y]

/-- The successor `S(x)` of an element of `M`. -/
abbrev opSucc (x : M) : M := funMap succSymb ![x]

/-- The order of `M`, written `x <ₘ y`. -/
abbrev opLt (x y : M) : Prop := RelMap ltSymb ![x, y]

variable (M) in
/-- The element `0` of `M`. -/
abbrev opZero : M := funMap zeroSymb ![]

/-- `x +ₘ y` is the sum `opAdd x y`. -/
scoped infixl:65 " +ₘ " => opAdd

/-- `x ·ₘ y` is the product `opMul x y`. -/
scoped infixl:70 " ·ₘ " => opMul

/-- `x <ₘ y` is the order `opLt x y`. -/
scoped infix:50 " <ₘ " => opLt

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

/-! ### Bounded quantifiers, and the theory `∀E₁(ℕ)` -/

/-- The formula `∃ xₙ, xₙ < t ∧ φ`, that is, `∃ xₙ < t, φ`. Here `t` is a term in the variables
`x₀, …, xₙ₋₁`, and `φ` is a formula with the free variables `x₀, …, xₙ`. In Lean, `xₙ` is
`.var (.inr (Fin.last n))`, and `relabel` turns `t` into a term in the variables `x₀, …, xₙ`. -/
def exLt {n : ℕ} (t : lang.Term (Empty ⊕ Fin n)) (φ : lang.BoundedFormula Empty (n + 1)) :
    lang.BoundedFormula Empty n :=
  (ltSymb.boundedFormula₂ (.var (.inr (Fin.last n))) (t.relabel (Sum.map id Fin.castSucc)) ⊓ φ).ex

/-- The formula `∀ xₙ, xₙ < t → φ`, that is, `∀ xₙ < t, φ`. -/
def allLt {n : ℕ} (t : lang.Term (Empty ⊕ Fin n)) (φ : lang.BoundedFormula Empty (n + 1)) :
    lang.BoundedFormula Empty n :=
  (ltSymb.boundedFormula₂ (.var (.inr (Fin.last n))) (t.relabel (Sum.map id Fin.castSucc))).imp φ
    |>.all

/-- The **`E₁` formulas**, or bounded existential formulas: a finite number of bounded existential
quantifiers, possibly none, in front of a quantifier-free formula. (R. Kaye, page 1. There the bound
`t` contains no quantified variable. Here it may contain the variables that are quantified before.
The theory `∀E₁(ℕ)` is equivalent for both definitions.) -/
inductive IsE₁ : ∀ {n : ℕ}, lang.BoundedFormula Empty n → Prop
  /-- Every quantifier-free formula is an `E₁` formula. -/
  | of_isQF {n : ℕ} {φ : lang.BoundedFormula Empty n} (h : φ.IsQF) : IsE₁ φ
  /-- If `φ` is an `E₁` formula, then `∃ xₙ < t, φ` is an `E₁` formula. -/
  | exLt {n : ℕ} (t : lang.Term (Empty ⊕ Fin n)) {φ : lang.BoundedFormula Empty (n + 1)}
      (h : IsE₁ φ) : IsE₁ (exLt t φ)

/-- The **`Δ₀` formulas**, all of whose quantifiers are bounded: the formulas that are built from
quantifier-free formulas with implications and bounded quantifiers. (So also with negations,
conjunctions and disjunctions, because `⊥` is quantifier-free.) -/
inductive IsDelta0 : ∀ {n : ℕ}, lang.BoundedFormula Empty n → Prop
  /-- Every quantifier-free formula is a `Δ₀` formula. -/
  | of_isQF {n : ℕ} {φ : lang.BoundedFormula Empty n} (h : φ.IsQF) : IsDelta0 φ
  /-- If `φ` and `ψ` are `Δ₀` formulas, then `φ → ψ` is a `Δ₀` formula. -/
  | imp {n : ℕ} {φ ψ : lang.BoundedFormula Empty n} (h : IsDelta0 φ) (h' : IsDelta0 ψ) :
      IsDelta0 (φ.imp ψ)
  /-- If `φ` is a `Δ₀` formula, then `∃ xₙ < t, φ` is a `Δ₀` formula. -/
  | exLt {n : ℕ} (t : lang.Term (Empty ⊕ Fin n)) {φ : lang.BoundedFormula Empty (n + 1)}
      (h : IsDelta0 φ) : IsDelta0 (exLt t φ)
  /-- If `φ` is a `Δ₀` formula, then `∀ xₙ < t, φ` is a `Δ₀` formula. -/
  | allLt {n : ℕ} (t : lang.Term (Empty ⊕ Fin n)) {φ : lang.BoundedFormula Empty (n + 1)}
      (h : IsDelta0 φ) : IsDelta0 (allLt t φ)

/-- The theory **`∀E₁(ℕ)`**: all sentences `∀ x₀ … xₙ₋₁, φ` that are true in `ℕ` and in which `φ` is
an `E₁` formula with the free variables `x₀, …, xₙ₋₁`. (P. D'Aquino, page 81.) -/
def trueForallE₁ : lang.Theory :=
  {σ | ℕ ⊨ σ ∧ ∃ (n : ℕ) (φ : lang.BoundedFormula Empty n), IsE₁ φ ∧ σ = φ.alls}

/-! ### The theories `PA⁻`, `IE₁⁻` and Peano arithmetic -/

section Theories

variable (M : Type u) [lang.Structure M]

/-- `M` is a model of the theory **`PA⁻`**. The axioms say that `M` is the nonnegative part of a
commutative discretely ordered ring in which `S(0)` is the least positive element, and that `S(x)`
is `x + S(0)`. (R. Kaye, pages 1 and 2. The language there has the constant `1` instead of the
function `S`.) The axioms of this theory and of the theories below are written as conditions on `M`:
in them the variables range over the elements of `M`, as in the definition of truth. -/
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
`Fin.snoc a y` is the tuple `(a₀, …, aₙ₋₁, y)`. -/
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
formulas without parameters, that is, with a single free variable. (R. Kaye, page 2.) -/
structure IsModelIE₁Minus : Prop where
  paMinus : IsModelPAMinus M
  induction (φ : lang.BoundedFormula Empty (0 + 1)) : IsE₁ φ → SatisfiesInduction M φ

/-- `M` has a nonstandard **initial segment that satisfies Peano arithmetic**: a subset `J` that is
closed under the operations (`J : lang.Substructure M`), contains with each element all smaller
ones, has an element that is not standard, and is a model of Peano arithmetic with the operations
and the order of `M`. -/
def HasPASegment : Prop :=
  ∃ J : lang.Substructure M, (∀ x ∈ J, ∀ y : M, y <ₘ x → y ∈ J) ∧ (∃ x ∈ J, ¬ IsStandard x) ∧
    IsModelPA J

end Theories

/-- The formula `φ(y)`, which has no parameters, **defines `ℕ` in `M`**: an element of `M` satisfies
it if and only if it is standard. -/
def DefinesStandard (φ : lang.BoundedFormula Empty 1) (M : Type u) [lang.Structure M] : Prop :=
  ∀ y : M, φ.Realize default ![y] ↔ IsStandard y

end Question

open Question

/-- The model `M` is **computable** (or *recursive*): its elements can be numbered by a bijection
`e` with `ℕ` in such a way that the successor function, the addition and the multiplication of `M`
become computable functions on `ℕ`, and the order becomes a decidable relation on `ℕ`. (P. D'Aquino,
Definition 1.1, for the addition and the multiplication.) -/
def IsComputable (M : Type) [lang.Structure M] : Prop :=
  ∃ e : M ≃ ℕ,
    (Computable fun m : ℕ => e (opSucc (e.symm m))) ∧
    (Computable₂ fun m n : ℕ => e (e.symm m +ₘ e.symm n)) ∧
    (Computable₂ fun m n : ℕ => e (e.symm m ·ₘ e.symm n)) ∧
    ComputablePred fun p : ℕ × ℕ => e.symm p.1 <ₘ e.symm p.2

/-! ### Theorems 1.2 and 1.3, and Corollary 1.4 -/

/-- **Theorem 1.2, the dichotomy.** There is a `Δ₀` formula `Φ(y)` without parameters such that for
every nonstandard model `M` of `PA⁻` exactly one of the following two statements is true (`Xor`):
`M` has a nonstandard initial segment that satisfies Peano arithmetic; the formula `Φ` defines `ℕ`
in `M`. -/
theorem exists_formula_dichotomy : ∃ Φ : lang.BoundedFormula Empty 1, IsDelta0 Φ ∧
    ∀ (M : Type u) [lang.Structure M], IsModelPAMinus M → IsNonstandard M →
      Xor (HasPASegment M) (DefinesStandard Φ M) := by
  sorry

/-- **Theorem 1.3, a single sentence.** There is a true `∀E₁` sentence `τ` such that every
nonstandard model of `PA⁻` in which `τ` is true has a nonstandard initial segment that satisfies
Peano arithmetic. -/
theorem exists_sentence_hasPASegment : ∃ τ ∈ Question.trueForallE₁,
    ∀ (M : Type u) [lang.Structure M], IsModelPAMinus M → M ⊨ τ → IsNonstandard M →
      HasPASegment M := by
  sorry

/-- **Theorem 1.3, for the theory `∀E₁(ℕ)`.** Every nonstandard model of `∀E₁(ℕ)` has a nonstandard
initial segment that satisfies Peano arithmetic. -/
theorem hasPASegment_of_models_trueForallE₁ (M : Type u) [lang.Structure M]
    (hM : M ⊨ Question.trueForallE₁) (h : IsNonstandard M) : HasPASegment M := by
  sorry

/-- **Theorem 1.3, the answer to the question of Kaye.** The theory `∀E₁(ℕ)` has no nonstandard
computable model. -/
theorem not_exists_nonstandard_computable_model :
    ¬ ∃ (M : Type) (_ : lang.Structure M),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ IsComputable M := by
  sorry

/-- **Corollary 1.4.** Every nonstandard model of `IE₁⁻` has a nonstandard initial segment that
satisfies Peano arithmetic. -/
theorem hasPASegment_of_models_IE₁Minus (M : Type u) [lang.Structure M]
    (hM : IsModelIE₁Minus M) (h : IsNonstandard M) : HasPASegment M := by
  sorry

/-- **Corollary 1.4, computable models.** The theory `IE₁⁻` has no nonstandard computable model. -/
theorem not_exists_nonstandard_computable_model_IE₁Minus :
    ¬ ∃ (M : Type) (_ : lang.Structure M),
      IsModelIE₁Minus M ∧ IsNonstandard M ∧ IsComputable M := by
  sorry

/-! ### Corollary 1.5: oracles that compute a nonstandard model -/

/-- The **halting problem**: the set of all numbers `n` such that the program with the number `n`
stops on the input `n`. Here `Denumerable.ofNat Nat.Partrec.Code n` is the program with the number
`n` in Mathlib's list of programs for all partial computable functions. -/
def haltingSet : Set ℕ := {n | ((Denumerable.ofNat Nat.Partrec.Code n).eval n).Dom}

namespace Question

/-- The set `B` of natural numbers as an oracle: the function on `ℕ` with the value `1` on `B` and
the value `0` elsewhere. "Computable from `B`" means: computable with this function as an oracle. -/
noncomputable def oracle (B : Set ℕ) : Set (ℕ →. ℕ) := {((B.indicator 1 : ℕ → ℕ) : ℕ →. ℕ)}

/-- A **binary tree** is a set of finite sequences of zeros and ones that contains all initial
segments of its members. (`s <+: t` says that `s` is an initial segment of `t`.) -/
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

/-- The addition of `M` is computable from `B`, if the elements of `M` are given by their numbers.
The bijection `e` gives every element of `M` its number. -/
def AddComputableFrom (e : M ≃ ℕ) (B : Set ℕ) : Prop :=
  ComputableIn₂ (oracle B) fun m n : ℕ => e (e.symm m +ₘ e.symm n)

/-- The multiplication of `M` is computable from `B`, in the same sense. -/
def MulComputableFrom (e : M ≃ ℕ) (B : Set ℕ) : Prop :=
  ComputableIn₂ (oracle B) fun m n : ℕ => e (e.symm m ·ₘ e.symm n)

/-- All operations and the order of `M` are computable from `B`, in the same sense. -/
structure ComputableFrom (e : M ≃ ℕ) (B : Set ℕ) : Prop where
  succ : ComputableIn (oracle B) fun m : ℕ => e (opSucc (e.symm m))
  add : AddComputableFrom e B
  mul : MulComputableFrom e B
  lt : ComputableIn₂ (oracle B) fun m n : ℕ => ({k : ℕ | e.symm k <ₘ e.symm n}.indicator 1 m : ℕ)

end Computable

end Question

/-- **Corollary 1.5, for `∀E₁(ℕ)`.** Let `B` be a set of natural numbers. The following are
equivalent (`List.TFAE`): `B` is of PA degree over the halting problem; there is a nonstandard model
of `∀E₁(ℕ)` with the universe `ℕ` whose addition is computable from `B`; there is one whose
multiplication is computable from `B`; there is one such that all operations and the order are
computable from `B`. -/
theorem tfae_oracle_trueForallE₁ (B : Set ℕ) : List.TFAE [
    IsPADegreeOver B haltingSet,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ AddComputableFrom e B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ MulComputableFrom e B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ ComputableFrom e B] := by
  sorry

/-- **Corollary 1.5, for `IE₁⁻`.** Let `B` be a set of natural numbers. The following are
equivalent: `B` is of PA degree; there is a nonstandard model of `IE₁⁻` with the universe `ℕ` whose
addition is computable from `B`; there is one whose multiplication is computable from `B`; there is
one such that all operations and the order are computable from `B`. -/
theorem tfae_oracle_IE₁Minus (B : Set ℕ) : List.TFAE [
    IsPADegree B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      IsModelIE₁Minus M ∧ IsNonstandard M ∧ AddComputableFrom e B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      IsModelIE₁Minus M ∧ IsNonstandard M ∧ MulComputableFrom e B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      IsModelIE₁Minus M ∧ IsNonstandard M ∧ ComputableFrom e B] := by
  sorry

/-- **The halting problem**, a consequence of Corollary 1.5. Let `M` be a nonstandard model of
`∀E₁(ℕ)` with the universe `ℕ`; the bijection `e` gives every element of `M` its number. Then the
halting problem is computable with the addition of `M` as an oracle, and it is also computable with
the multiplication of `M` as an oracle. (`TuringReducible f g` says that the function `f` on `ℕ` is
computable with the oracle `g`. Pairs of numbers have numbers as codes, and
`(n.unpair.1, n.unpair.2)` is the pair with the code `n`. So a function of two variables can be used
as an oracle.) -/
theorem haltingSet_turingReducible_add_and_mul {M : Type} [lang.Structure M]
    (hM : M ⊨ Question.trueForallE₁) (h : IsNonstandard M) (e : M ≃ ℕ) :
    TuringReducible (haltingSet.indicator 1 : ℕ → ℕ)
        (fun n => e (e.symm n.unpair.1 +ₘ e.symm n.unpair.2) : ℕ → ℕ) ∧
      TuringReducible (haltingSet.indicator 1 : ℕ → ℕ)
        (fun n => e (e.symm n.unpair.1 ·ₘ e.symm n.unpair.2) : ℕ → ℕ) := by
  sorry

/-! ### Corollary 1.6: recursive saturation of the addition -/

namespace Question

/-- The symbol `+`, with 2 arguments. -/
inductive AddFunc : ℕ → Type
  | add : AddFunc 2

/-- The language with the single symbol `+`. -/
abbrev addLang : Language := ⟨AddFunc, fun _ => Empty⟩

/-- The **Gödel number** of a term in the variables `y₀, …, yₘ₋₁` and `x₀, …, xₙ₋₁`. It is computed
by recursion on the term. Here `Nat.pair` is a computable bijection from `ℕ × ℕ` to `ℕ`. The first
entry of the pair says how the term begins: 0 for a variable `yᵢ`, 1 for a variable `xᵢ`, and 2 for
a sum. -/
def termCode {m n : ℕ} : addLang.Term (Fin m ⊕ Fin n) → ℕ
  | .var (.inl i) => Nat.pair 0 i
  | .var (.inr i) => Nat.pair 1 i
  | .func .add t => Nat.pair 2 (Nat.pair (termCode (t 0)) (termCode (t 1)))

/-- The **Gödel number** of a formula with the free variables `y₀, …, yₘ₋₁` and `x₀, …, xₙ₋₁`. In
Mathlib formulas are built from the false formula and from equations by implications and by the
quantifier `∀`; the other connectives and `∃` are abbreviations. In `∀ φ` the quantifier binds the
variable `xₙ` of `φ`. -/
def formulaCode {m : ℕ} : {n : ℕ} → addLang.BoundedFormula (Fin m) n → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal t₁ t₂ => Nat.pair 1 (Nat.pair (termCode t₁) (termCode t₂))
  | _, .rel R _ => nomatch R
  | _, .imp φ ψ => Nat.pair 2 (Nat.pair (formulaCode φ) (formulaCode ψ))
  | _, .all φ => Nat.pair 3 (formulaCode φ)

/-- The structure `A` with one binary operation is **recursively saturated**. Let `b` be a finite
tuple of elements of `A`, and let `p` be a computable set of formulas `φ(y, x)`; this means that the
set of the Gödel numbers of the formulas in `p` is decidable. If for every finite subset `s` of `p`
some element `x` of `A` satisfies `φ(b, x)` for all `φ` in `s`, then some element `x` of `A`
satisfies `φ(b, x)` for all `φ` in `p`. -/
def IsRecursivelySaturated (A : Type u) [addLang.Structure A] : Prop :=
  ∀ (m : ℕ) (b : Fin m → A) (p : Set (addLang.BoundedFormula (Fin m) 1)),
    ComputablePred (fun c : ℕ => ∃ φ ∈ p, formulaCode φ = c) →
    (∀ s : Finset (addLang.BoundedFormula (Fin m) 1), ↑s ⊆ p →
      ∃ x : A, ∀ φ ∈ s, φ.Realize b ![x]) →
    ∃ x : A, ∀ φ ∈ p, φ.Realize b ![x]

end Question

/-- The structure `(M, +)`: the symbol `+` has the same meaning as in `M`. -/
@[instance_reducible]
def additiveStructure (M : Type u) [lang.Structure M] : addLang.Structure M where
  funMap
    | .add, v => funMap addSymb v

/-- **Corollary 1.6.** Let `M` be a nonstandard model of `∀E₁(ℕ)` or of `IE₁⁻`. Then the structure
`(M, +)` is recursively saturated. (In Lean `@` allows us to name the structure on `M` that is
meant.) -/
theorem isRecursivelySaturated_add (M : Type u) [lang.Structure M]
    (hM : M ⊨ Question.trueForallE₁ ∨ IsModelIE₁Minus M) (h : IsNonstandard M) :
    @IsRecursivelySaturated M (additiveStructure M) := by
  sorry

/-! ### Theorem 1.7 and Proposition 2.3 -/

/-- **Theorem 1.7.** There are a real number `γ > 0` and a function `g` on `ℕ` such that the
relation `u = g(x)` is defined in `ℕ` by an `E₁` formula, and `g(x) = γ √(log x) + O(1)`: for some
number `C` the difference is at most `C` for all `x ≥ 1`. Here `log` is the natural logarithm. -/
theorem exists_E₁_function : ∃ (γ : ℝ) (g : ℕ → ℕ) (C : ℝ), 0 < γ ∧
    (∃ φ : lang.BoundedFormula Empty 2, Question.IsE₁ φ ∧
      ∀ x u : ℕ, φ.Realize default ![x, u] ↔ u = g x) ∧
    ∀ x : ℕ, 1 ≤ x → |(g x : ℝ) - γ * √(Real.log x)| ≤ C := by
  sorry

/-- **Proposition 2.3**, Tennenbaum's argument. Let `M` be a model of `PA⁻` with the universe `ℕ`
that has a nonstandard initial segment that satisfies Peano arithmetic. Then neither the addition
nor the multiplication of `M` is computable. -/
theorem not_computable_add_and_mul {M : Type} [lang.Structure M] (hM : IsModelPAMinus M)
    (h : HasPASegment M) (e : M ≃ ℕ) :
    ¬ (Computable₂ fun m n : ℕ => e (e.symm m +ₘ e.symm n)) ∧
      ¬ (Computable₂ fun m n : ℕ => e (e.symm m ·ₘ e.symm n)) := by
  sorry

/-! ### Checks of the definitions -/

/-- A model of `PA⁻` is nonstandard if and only if it is not isomorphic to `ℕ`. The elements of
`ℕ ≃[lang] M` are the isomorphisms, and `IsEmpty` says that there is none. -/
theorem isNonstandard_iff_isEmpty_equiv {M : Type u} [lang.Structure M] (hM : IsModelPAMinus M) :
    IsNonstandard M ↔ IsEmpty (ℕ ≃[lang] M) := by
  sorry

/-- Every model of `∀E₁(ℕ)` is a model of `IE₁⁻`, and in particular of `PA⁻`. (R. Kaye, page 38.)
So the last two statements of Theorem 1.3 are special cases of Corollary 1.4. -/
theorem isModelIE₁Minus_of_models_trueForallE₁ (M : Type u) [lang.Structure M]
    (hM : M ⊨ Question.trueForallE₁) : IsModelIE₁Minus M := by
  sorry

/-- **There are nonstandard models.** The theory `∀E₁(ℕ)` has a nonstandard model with the universe
`ℕ`. This is well known. By the theorem before, it is also a model of `IE₁⁻`. -/
theorem exists_nonstandard_model_equiv_nat :
    ∃ (M : Type) (_ : lang.Structure M),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ Nonempty (M ≃ ℕ) := by
  sorry

end P0025
