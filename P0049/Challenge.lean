module

public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Adler's conjecture on two-cardinal type-counting functions

Let `T` be a complete theory. For infinite cardinals `κ ≤ λ` let `f_T(κ, λ)` be the supremum of the
cardinalities of families of pairwise inconsistent partial types in finitely many variables, each of
size at most `κ`, over a common set of `λ` parameters. These functions were introduced by S. Shelah,
*Simple unstable theories*, Ann. Math. Logic 19 (1980). H. Adler (*Combinatorics and geometry in an
unstable world*, slides, Banff 2009) conjectured that the answers to the following two questions are
positive.

1. *Are there only finitely many functions of the form `f_T` with `T` countable?*
2. *Can one tell from `f_T` whether `T` is NTP₂, that is, without the tree property of the second
   kind?*

A. Chernikov and C. Jiang, *Fractional Helly property and combinatorics of forking in NTP₂
theories*, arXiv:2605.18123v1, state this as Conjecture 10.6. They prove that the answer to the
first question is yes under the generalized continuum hypothesis (Corollary 10.17), and that the
answer to the second question is no (Corollary 10.18).

* `P0049.finitely_many_functions_of_gch`: Corollary 10.17, as an answer to the first question.
* `P0049.exists_ntp2_not_ntp2_same_function`: Corollary 10.18, the answer to the second question.
* `P0049.function_eq_power`: Proposition 10.15(7), from which Corollary 10.18 follows. If a
  countable complete theory `T` is neither simple nor NIP, then `f_T(κ, λ) = λ ^ κ` for all infinite
  cardinals `κ ≤ λ`. This is the largest possible value.
* `P0049.function_mem_fiveFunctions`: if a countable complete theory `T` is simple, then `f_T` is
  one of five functions. This is a part of Proposition 10.15(1)–(5), and it does not need the
  generalized continuum hypothesis. The functions `f_T` of simple theories were studied before by S.
  Shelah, by E. Casanovas, *The number of types in simple theories*, Ann. Pure Appl. Logic 98
  (1999), and by O. Lessmann, *Counting partial types in simple theories*, Colloq. Math. 83 (2000).
* `P0049.function_eq_power_of_gch`: under the generalized continuum hypothesis
  `f_T(κ, λ) = λ ^ κ` for all countable complete theories `T` that are not simple.

## Conventions

* `φ(x; y)` is a formula whose free variables are divided into two tuples `x` and `y`. In Lean it is
  a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is that of `y`.
  For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`. `Fin n` is the set
  `{0, …, n - 1}`, and a formula with the variables `Fin n` is one in the variables
  `x₀, …, xₙ₋₁`.
* `L[[A]]` is the language `L` with a new constant for each element of the set `A`. So a formula of
  this language is a formula with parameters from `A`. `#X` is the cardinality of `X`, and `sSup` is
  the supremum of a set of cardinals.
* `T.IsComplete` says that `T` has a model and that every sentence or its negation follows from `T`.
  `(M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]` stands for a nonempty model `M` of `T`, and
  `T.ModelType` is the type of all these models.
* A theory is *countable* if its language has at most countably many symbols (`L.card ≤ ℵ₀`). As in
  the paper, all theories have infinite models: otherwise there are no sets of `λ` parameters.
* The *generalized continuum hypothesis* says that `2 ^ c` is the successor `Order.succ c` of `c`,
  for every infinite cardinal `c`.
* The letters and numbers in `Language.{u, v}` and `Type (max u v)` are bounds of Lean for the size
  of the languages, of the models and of the cardinals. The cardinals `κ` and `λ`, the models and
  the values `f_T(κ, λ)` all belong to the same universe. The theorems hold for every universe.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

namespace FirstOrder.Language

/-! ### The functions `f_T` -/

section

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- A **partial type** over the set `A` in the variables `x₀, …, xₙ₋₁`: a set `p` of formulas with
parameters from `A` such that any finitely many formulas in `p` have a common solution in `M`. By
compactness this says that `p` is consistent with the complete theory of `M`, with constants for the
elements of `A`. -/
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

/-- The theories that are considered here: **complete theories in a countable language** that have
an infinite model. Since the theory is complete, all its models are infinite. -/
structure Theory.IsCountableComplete {L : Language.{u, v}} (T : L.Theory) : Prop where
  card_le : L.card ≤ ℵ₀
  isComplete : T.IsComplete
  exists_infinite : ∃ M : T.ModelType.{u, v, max u v}, Infinite M

/-- The cardinal `f_T(κ, λ)`: the supremum of the sizes of the families of pairwise inconsistent
partial types in finitely many variables, each of size at most `κ`, over a common set of `λ`
parameters in a model of `T`. (Chernikov and Jiang, Definition 10.3. In Lean the supremum of an
unbounded set of cardinals would be zero, but the sizes of these families are bounded.) -/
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

end

/-! ### Simple theories and NTP₂ theories -/

section

universe u v w u₁ u₂

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; y)` has the **tree property** in `M`: there are a number `k` and tuples `b s`
for all finite sequences `s` of natural numbers with the following two properties, where `s ++ [i]`
is the sequence `s` with one more entry `i`. For every `s`, no tuple `a` satisfies `k` of the
formulas `φ(x; b (s ++ [0]))`, `φ(x; b (s ++ [1]))`, … For every `s`, some tuple `a` satisfies the
formulas `φ(x; b t)` for all nonempty initial segments `t` of `s`. -/
def Formula.HasTreePropertyIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : List ℕ → β → M),
    (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
      ¬ ∃ a : α → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
    ∀ s : List ℕ, ∃ a : α → M, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim a (b t))

/-- The formula `φ(x; y)` has the tree property in some model of the theory `T`. -/
def Theory.HasTreeProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyIn M

/-- The theory `T` is **simple**: no formula `φ(x; y)` in finitely many variables has the tree
property. -/
def Theory.IsSimple (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreeProperty φ

/-- The formula `φ(x; y)` has the **tree property of the second kind** (TP₂) in `M`: there are a
number `k` and an array of tuples `b i j` with the following two properties. In every row `i`, no
tuple `a` satisfies `k` of the formulas `φ(x; b i 0)`, `φ(x; b i 1)`, `φ(x; b i 2)`, … For every
choice `f` of one column in each row and for every `m`, some tuple `a` satisfies the formulas
`φ(x; b i (f i))` for all `i < m`. (In some papers only `k = 2` is allowed. This gives the same NTP₂
theories.) -/
def Formula.HasTreePropertyTwoIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℕ → β → M),
    (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
    ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → M, ∀ i < m, φ.Realize (Sum.elim a (b i (f i)))

/-- The formula `φ(x; y)` has the tree property of the second kind in some model of `T`. -/
def Theory.HasTreePropertyTwo (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyTwoIn M

/-- The theory `T` is **NTP₂**: no formula `φ(x; y)` in finitely many variables has the tree
property of the second kind. -/
def Theory.IsNTP2 (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreePropertyTwo φ

end

/-! ### NIP theories -/

section

universe u v u₁ u₂ w

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- There are `n` tuples `b 0, …, b (n - 1)` in `M` such that for every set `I` of indices some
tuple `a` satisfies `φ(a; b i)` for the indices `i ∈ I` and for no others. -/
def Formula.HasIndependencePropertyAt (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (n : ℕ) :
    Prop :=
  ∃ b : Fin n → β → M, ∀ I : Set (Fin n), ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (b i)) ↔ i ∈ I

/-- The formula `φ(x; y)` has the **independence property** in the theory `T`: for every `n` there
are `n` such tuples in a model of `T`. -/
def Theory.HasIndependenceProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ n : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasIndependencePropertyAt M n

/-- The theory `T` is **NIP**, or does not have the independence property: no formula `φ(x; y)` in
finitely many variables has it. -/
def Theory.IsNIP (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasIndependenceProperty φ

end

end FirstOrder.Language

namespace P0049

universe u v

/-- Five functions on the pairs of infinite cardinals `κ ≤ λ`. They map the pair `(κ, λ)` to `λ`,
`λ + 2 ^ ℵ₀`, `λ ^ ℵ₀`, `λ + 2 ^ κ` and `λ ^ ℵ₀ + 2 ^ κ`. -/
noncomputable def fiveFunctions : Set (InfinitePairs.{u} → Cardinal.{u}) :=
  {fun p => p.1.2, fun p => p.1.2 + 2 ^ ℵ₀, fun p => p.1.2 ^ ℵ₀, fun p => p.1.2 + 2 ^ p.1.1,
    fun p => p.1.2 ^ ℵ₀ + 2 ^ p.1.1}

/-- **The first question**, Corollary 10.17 of Chernikov and Jiang. Under the generalized continuum
hypothesis there are only finitely many functions `f_T`, where `T` is a complete theory in a
countable language with infinite models. -/
theorem finitely_many_functions_of_gch
    (gch : ∀ c : Cardinal.{max u v}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) :
    {f : InfinitePairs.{max u v} → Cardinal.{max u v} | ∃ (L : Language.{u, v})
      (T : L.Theory), T.IsCountableComplete ∧ T.countingFunction = f}.Finite := by
  sorry

/-- **The second question**, Corollary 10.18 of Chernikov and Jiang. There are complete theories
`T₁` and `T₂` in countable languages, with infinite models, such that `f_T₁ = f_T₂`, although `T₁`
is NTP₂ and `T₂` is not. -/
theorem exists_ntp2_not_ntp2_same_function :
    ∃ (L₁ L₂ : Language.{0, 0}) (T₁ : L₁.Theory) (T₂ : L₂.Theory),
      T₁.IsCountableComplete ∧ T₂.IsCountableComplete ∧ T₁.countingFunction = T₂.countingFunction ∧
        T₁.IsNTP2 ∧ ¬ T₂.IsNTP2 := by
  sorry

/-- **Theories that are neither simple nor NIP**, Proposition 10.15(7) of Chernikov and Jiang. For
such a theory `T` in a countable language, `f_T(κ, λ) = λ ^ κ` for all infinite cardinals
`κ ≤ λ`. -/
theorem function_eq_power {L : Language.{u, v}} {T : L.Theory} (hT : T.IsCountableComplete)
    (hS : ¬ T.IsSimple) (hN : ¬ T.IsNIP) : T.countingFunction = fun p => p.1.2 ^ p.1.1 := by
  sorry

/-- **Simple theories.** If the theory `T` in a countable language is simple, then `f_T` is one of
the five functions in `P0049.fiveFunctions`. Proposition 10.15(1)–(5) of Chernikov and Jiang says
which of them it is. -/
theorem function_mem_fiveFunctions {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsCountableComplete) (hS : T.IsSimple) : T.countingFunction ∈ fiveFunctions := by
  sorry

/-- **Theories that are not simple, under the generalized continuum hypothesis.** For such a theory
`T` in a countable language, `f_T(κ, λ) = λ ^ κ` for all infinite cardinals `κ ≤ λ`. This does not
need the assumption that `T` has the independence property. -/
theorem function_eq_power_of_gch
    (gch : ∀ c : Cardinal.{max u v}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) {L : Language.{u, v}}
    {T : L.Theory} (hT : T.IsCountableComplete) (hS : ¬ T.IsSimple) :
    T.countingFunction = fun p => p.1.2 ^ p.1.1 := by
  sorry

end P0049
