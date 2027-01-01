module

public import Formalized.Common.PeanoMathlib.Defs

/-!
# P0029: full satisfaction classes

Let `M` be a model of Peano arithmetic. A full satisfaction class is a set of sentences in the sense
of `M`, with names for the elements of `M`, that satisfies the inductive conditions of Tarski for
truth. Here "in the sense of `M`" means that the sentences are elements of `M`: they belong to the
set that is defined in `M` by the arithmetical definition of sentences. If `M` is nonstandard, then
some of them have nonstandard length.

The definition of this file is the one by H. Kotlarski, S. Krajewski and A. H. Lachlan,
*Construction of satisfaction classes for nonstandard models*, Canad. Math. Bull. 24 (1981),
page 283. Their language is finite and has no function symbols, and the logical symbols are `¬`, `∨`
and `∃`. Our atomic formulas are `s = t`, `s + t = u` and `s · t = u`, where `s`, `t` and `u` are
variables or names.

* `PA.Syntax`: the elements of `M` that stand for variables, names and formulas.
* `PA.IsFormula φ`, `PA.IsSentence φ`: the element `φ` is a formula, or a sentence, in the sense of
  `M`.
* `PA.IsSubstitution i a σ`: the function `σ` puts the name of `a` in for the variable `vᵢ`.
* `PA.IsFullSatisfactionClass S`: the set `S` is a full satisfaction class.

The definitions use Mathlib only.
-/

@[expose] public section

namespace PA

variable {M : Type*} [Model M]

/-- The **pair** of two elements `x` and `y` of `M`, as an element of `M`. This is a bijection from
`M × M` to `M`. For `M = ℕ` it is the function `Nat.pair` of Mathlib. -/
def pair (x y : M) : M := if x < y then y * y + x else x * x + x + y

/-! ### Terms and formulas

Variables, names and formulas are elements of `M`. Each of them is a pair: the first entry shows
which kind of term or formula it is, and the second entry consists of its parts. -/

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

/-- The element `φ` is a **formula in the sense of `M`**, with names for elements of `M`.

The formulas are the smallest set with the property `PA.ContainsFormulas`, where "smallest" is meant
in the sense of `M`: the formula `φ` belongs to all sets with this property that are definable in
`M` with parameters. This is the same as the arithmetical definition of formulas, applied in `M`.
Indeed, the latter defines a set with this property, and by induction in `M` it is contained in
every other definable set with this property. -/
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
formulas that mention the set `S` is not required.

(H. Kotlarski, S. Krajewski and A. H. Lachlan, *Construction of satisfaction classes for nonstandard
models*, Canad. Math. Bull. 24 (1981), page 283.) -/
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
