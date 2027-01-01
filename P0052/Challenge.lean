module

public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Order.BooleanSubalgebra

/-!
# VC-minimal theories have low VC-density

V. Guingona, *On VC-density in VC-minimal theories*, Notre Dame J. Formal Logic 63 (2022),
arXiv:1409.8060v1, Open Question 1.3, asks:

*If `T` is VC-minimal and `φ(x; y)` is any formula, then does `φ` have VC-density `≤ |y|`?*

In other words, is there a constant `K` such that every finite nonempty set `A` of `x`-tuples has at
most `K * |A| ^ |y|` subsets of the form `{a ∈ A | φ(a; b)}`? Here `|y|` is the number of the
parameter variables. V. Guingona and M. C. Laskowski, *On VC-minimal theories and variants*, Arch.
Math. Logic 52 (2013), arXiv:1110.4274v1, Sections 3 and 4, had asked the same with other words:
does every VC-minimal theory have low VC-density? They attribute the question to M. Aschenbrenner,
A. Dolich, D. Haskell, D. Macpherson and S. Starchenko.

If a formula does not have the independence property, then the number of these subsets is bounded by
a polynomial in `|A|`, and the VC-density is the smallest exponent of such a bound. One would like
to bound it by the number of the parameters alone (Aschenbrenner et al., *Vapnik-Chervonenkis
density in some theories without the independence property, I*, arXiv:1109.5438v1, Section 1.4), and
`|y|` is the best bound that is possible for all formulas. The VC-minimal theories of H. Adler are a
natural class for this question. They include the strongly minimal and the weakly o-minimal theories
and the theories of algebraically closed valued fields.

The answer was known to be yes if `|y| ≤ 2` (Guingona, Theorem 1.4), and for all `y` in the
following theories: weakly o-minimal theories (Aschenbrenner et al., part I, Theorem 1.1), strongly
minimal theories (part II, arXiv:1109.5437v2, Section 3.4), fully VC-minimal theories (Guingona and
Laskowski, Theorem 3.14), and algebraically closed valued fields, for variables of the field sort
(S. Basu and D. Patel, arXiv:1804.06429v3, Corollary 1).

The answer is yes for all VC-minimal theories and all formulas.

* `P0052.vcDensity_le_card_parameters` is the answer to the question of Guingona. The constant `K`
  depends only on the theory and on the formula, and not on the model.
* `P0052.hasLowVCDensity` is the answer to the question of Guingona and Laskowski.
* `P0052.hasLowVCDensity_of_reduct`: also every complete theory that is the reduct of a VC-minimal
  theory has low VC-density. Such a theory need not be VC-minimal. An example is the theory of dense
  cyclic orders (Guingona and Laskowski, Example 1.3).

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`. An *instance* of `φ` is a formula
  `φ(x; b)`. The formula `φ` itself has no parameters.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin m ⊕ Fin n` has a tuple
  `x` of length `m` and a tuple `y` of length `n`. If the index set of `x` is `Fin 1`, then `x` is a
  single variable, and `![a]` is the tuple with the single entry `a`.
* `Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n)` is the set of all pairs of a number `n` and a formula
  `φ(x; y)`, where `x` is a single variable and `y` has length `n`. The two entries of such a pair
  `p` are `p.1` and `p.2`.
* `(Set.univ : Set M).Definable₁ L D` says that the set `D` of elements of `M` is definable by a
  formula of `L` with arbitrary parameters from `M`. `BooleanSubalgebra.closure 𝒜` is the set of all
  Boolean combinations of members of `𝒜`.
* `A : Finset X` is a finite subset of `X`, and `A.card` is the number of its elements. For any set
  `S`, `S.encard` is the number of its elements, and it is `∞` if `S` is infinite. `S.ncard` is the
  same number as a natural number, and `0` if `S` is infinite; it is used below only for a set that
  is always finite. `Set.range f` is the image of the function `f`.
* `T.IsComplete` says that `T` has a model and that every sentence or its negation follows from `T`;
  `M ⊨ T` says that `M` is a model of `T`; `T ⊨ᵇ σ` says that the sentence `σ` follows from `T`.
  All models are nonempty.
* The sources define VC-minimal theories and the VC-density in a monster model of a complete theory.
  Here all models of the theory have to satisfy the conditions. For complete theories this is the
  same, by the compactness theorem and the theorem of Löwenheim and Skolem.
  `Formalized/Common/VCMinimalMonster.lean` has a proof of this.
* In the definitions, `Type (max u v)` is a bound of Lean for the size of the models. By the theorem
  of Löwenheim and Skolem it is no restriction. The letters in `Language.{u, v}` and `Type w` are
  bounds of the same kind for the size of a language and of a model. They are arbitrary.
* If a complete theory has a finite model, then all its models have the same finite number of
  elements, and the theorems say nothing.
-/

@[expose] public section

open FirstOrder

universe u v w u' v'

/-! ### VC-minimal theories -/

namespace Set

variable {X : Type w}

/-- Two subsets `A` and `B` of a set **cross** each other, or are *independent*, if none of the four
sets `A ∩ B`, `A \ B`, `B \ A` and `(A ∪ B)ᶜ` is empty. So two sets do not cross each other if and
only if they are disjoint, or one of them contains the other, or their union is the whole set.
(H. Adler, *Theories controlled by formulas of Vapnik-Chervonenkis codimension 1*, preprint, 2008,
Remark 1; Aschenbrenner et al., Example 2.3.) -/
def Crosses (A B : Set X) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ (A ∪ B)ᶜ.Nonempty

end Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

namespace Formula

variable {α β : Type*} {M : Type w} [L.Structure M]

/-- The set `φ(M; b)` of all elements `a` of the structure `M` for which `φ(a; b)` is true. Here `x`
is a single variable. -/
def unarySet (φ : L.Formula (Fin 1 ⊕ β)) (b : β → M) : Set M := {a | φ.Realize (Sum.elim ![a] b)}

end Formula

namespace Theory

variable (T : L.Theory)

/-- The theory `T` is **VC-minimal**: there is a set `Φ` of formulas `φ(x; y)`, where `x` is a
single variable and the length of `y` depends on the formula, such that every model `M` of `T` has
the following two properties. No two sets `φ(M; b)` and `ψ(M; c)` with `φ` and `ψ` in `Φ` cross each
other. Every subset of `M` that is definable with parameters is a Boolean combination of sets
`φ(M; b)` with `φ` in `Φ`. (H. Adler, Definition 3; Guingona and Laskowski, Definition 1.1; with all
models instead of a monster model, as here, Aschenbrenner et al., Example 3.12.)

In Guingona, Definition 2.4, any two of the sets `φ(M; b)` have to be disjoint or nested. This is a
stronger condition, so the theorems below hold for this definition, too. -/
def IsVCMinimal : Prop :=
  ∃ Φ : Set (Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n)),
    ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T],
      (∀ φ ∈ Φ, ∀ ψ ∈ Φ, ∀ (b : Fin φ.1 → M) (c : Fin ψ.1 → M),
        ¬ (φ.2.unarySet b).Crosses (ψ.2.unarySet c)) ∧
      ∀ D : Set M, (Set.univ : Set M).Definable₁ L D →
        D ∈ BooleanSubalgebra.closure {A | ∃ φ ∈ Φ, ∃ b : Fin φ.1 → M, A = φ.2.unarySet b}

end Theory

/-! ### Low VC-density

Guingona and Laskowski count the types of `x`-tuples over a finite set of `y`-tuples, and the
exponent in their bound is the length of `x`. So the two tuples have the opposite roles as in the
question of Guingona. Since both questions are about all formulas, they are the same question. -/

namespace Formula

variable {α β : Type*} {M : Type w} [L.Structure M]

/-- The **type** of the tuple `a` over the set `B` in the formula `φ(x; y)`. It is given by the set
of all tuples `b` in `B` for which `φ(a; b)` is true. (Guingona and Laskowski, Section 1: a
"`φ`-type over `B`".) -/
def typeOver (φ : L.Formula (α ⊕ β)) (B : Set (β → M)) (a : α → M) : Set (β → M) :=
  {b ∈ B | φ.Realize (Sum.elim a b)}

end Formula

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has **VC-density at most `d`** in the theory `T`: there is a constant `K`
such that in every model of `T`, for every finite nonempty set `B` of `y`-tuples, there are at most
`K * |B| ^ d` types of `x`-tuples over `B` in the formula `φ`. (Guingona and Laskowski, Definition
2.7. We have added the word "nonempty", because there is one type over the empty set.)

The definition counts the types of the tuples in the model. These are all types over `B` in the
formula `φ`, because `B` is finite. Here the constant `K` belongs to the exponent `d` itself. For
Aschenbrenner et al. (Section 3.1) the VC-density is the infimum of the possible exponents. That it
is at most `d` is a weaker condition. -/
def HasVCDensityLE {α β : Type} (φ : L.Formula (α ⊕ β)) (d : ℕ) : Prop :=
  ∃ K : ℕ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (B : Finset (β → M)),
    B.Nonempty → (Set.range (φ.typeOver (M := M) B)).ncard ≤ K * B.card ^ d

/-- The theory `T` has **low VC-density**: the VC-density of every formula `φ(x; y)` is at most the
length of the tuple `x`. (Guingona and Laskowski, Section 3.) -/
def HasLowVCDensity : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.HasVCDensityLE φ m

end Theory

end FirstOrder.Language

/-! ### The theorems -/

namespace P0052

/-- **The answer to the question of Guingona is yes.** Let `T` be a complete VC-minimal theory, and
let `φ(x; y)` be a formula, where `x` has length `m` and `y` has length `n`. Then there is a
constant `K` such that, in every model `M` of `T`, every finite nonempty set `A` of `m`-tuples has
at most `K * |A| ^ n` different subsets of the form `{a ∈ A | φ(a; b)}`, where `b` is an `n`-tuple
of elements of `M`. -/
theorem vcDensity_le_card_parameters {L : Language.{u, v}} {T : L.Theory} (hc : T.IsComplete)
    (hT : T.IsVCMinimal) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) :
    ∃ K : ℕ, ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Finset (Fin m → M)),
      A.Nonempty →
        {S : Set (Fin m → M) | ∃ b : Fin n → M, S = {a | a ∈ A ∧ φ.Realize (Sum.elim a b)}}.encard ≤
          K * A.card ^ n := by
  sorry

/-- **The answer to the question of Guingona and Laskowski is yes.** Every complete VC-minimal
theory has low VC-density. -/
theorem hasLowVCDensity {L : Language.{u, v}} {T : L.Theory} (hc : T.IsComplete)
    (hT : T.IsVCMinimal) : T.HasLowVCDensity := by
  sorry

/-- **Reducts.** Let `T` be a complete theory in the language `L` that is the reduct of a VC-minimal
theory `T'` in the language `L'`. Then `T` has low VC-density. Here `ι` is a map from the symbols of
`L` to the symbols of `L'`, for example the inclusion if `L'` contains `L`, and `ι.onSentence σ` is
the sentence `σ` with the new symbols. That `T` is the *reduct* of `T'` means that a sentence of `L`
follows from `T` if and only if it follows from `T'`. The theory `T'` need not be complete.

For example, `L'` can consist of `L` and new constant symbols. So every complete theory that becomes
VC-minimal when constants are added to the language has low VC-density. -/
theorem hasLowVCDensity_of_reduct {L : Language.{u, v}} {L' : Language.{u', v'}} (ι : L →ᴸ L')
    {T : L.Theory} {T' : L'.Theory} (hc : T.IsComplete)
    (h : ∀ σ : L.Sentence, T ⊨ᵇ σ ↔ T' ⊨ᵇ ι.onSentence σ) (hT' : T'.IsVCMinimal) :
    T.HasLowVCDensity := by
  sorry

end P0052
