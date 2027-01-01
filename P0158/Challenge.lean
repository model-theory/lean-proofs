module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.ModelTheory.Satisfiability

/-!
# Dp-minimal theories have VC-density one

I. Kaplan, A. Onshuus and A. Usvyatsov, *Additivity of the dp-rank*, Trans. Amer. Math. Soc. 365
(2013), arXiv:1109.1601v2, Question 5.6, ask:

*Does every dp-minimal theory have VC\*-density 1?*

Let `φ(x; y)` be a first-order formula, where `x` and `y` are finite tuples of variables, and let
`B` be a finite set of `y`-tuples in a model of a theory `T`. The *type* of an `x`-tuple `a` over
`B` in the formula `φ` is given by the set `{b ∈ B : φ(a; b)}`. The *VC-density* of `φ` is the
infimum of all real numbers `r ≥ 0` for which there is a constant `C` such that there are at most
`C * |B| ^ r` types over `B` in the formula `φ`, for every finite nonempty set `B`. The star in the
question stands for this way of counting. Other authors count the sets `{a ∈ A : φ(a; b)}` for a
finite set `A` of `x`-tuples; this is the same with the two tuples exchanged. If `p(x)` is a partial
type, then one can count only the types that are consistent with `p`, and this gives the VC-density
of `φ` *with respect to `p`*.

The *dp-rank* of `p` is at most `1` if there are no formulas `φ₀(x; y₀)` and `φ₁(x; y₁)` and no
tuples `b₀ⱼ` and `b₁ⱼ`, for `j < ω`, such that for all `k` and `l` some realization of `p` satisfies
`φ₀(x; b₀ⱼ)` exactly for `j = k` and `φ₁(x; b₁ⱼ)` exactly for `j = l`. The theory `T` is
*dp-minimal* if the partial type `x = x`, for a single variable `x`, has dp-rank at most `1`.
Examples are the theories of dense linear orders, of the field of `p`-adic numbers and of
algebraically closed valued fields.

It was known that a theory is dp-minimal if every formula `φ(x; y)` with a single variable `x` has a
VC-density less than `2` (A. Dolich, J. Goodrick and D. Lippel; see M. Aschenbrenner, A. Dolich,
D. Haskell, D. Macpherson and S. Starchenko, *Vapnik–Chervonenkis density in some theories without
the independence property, I*, arXiv:1109.5438v1, Corollary 5.13). The question asks for a strong
form of the converse. The answer was known to be yes for several kinds of dp-minimal theories;
Section 1.3 of the paper has a list.

The answer is yes for all dp-minimal theories.

* `P0158.vcDensity_le_one_of_dpMinimal`: in a complete dp-minimal theory every formula `φ(x; y)`
  with a single variable `x` has VC-density at most `1`.
* `P0158.exists_card_types_le_of_dpMinimal`: the same for finitely many formulas together. This is
  the form in which Kaplan, Onshuus and Usvyatsov define the VC-density.
* `P0158.iSup_vcDensity_eq_one_of_dpMinimal`: if the theory has an infinite model, then `1` is the
  best bound.
* `P0158.vcDensity_le_one_of_dpRank_le_one`: in a complete theory without the independence property
  every formula has VC-density at most `1` with respect to every partial type `p(x)` of dp-rank at
  most `1`. Here `x` may be a tuple of any length. Dp-minimal theories do not have the independence
  property, so this contains the first theorem.
* `P0158.exists_finite_part_of_dpRank_le_one`: in this situation a finite part of `p` is enough for
  every exponent `r > 1`.

**The general question.** If `p(x)` has dp-rank at most `n` in a complete theory, does every formula
have VC-density at most `n` with respect to `p`? The answer is yes for every `n` and in every
complete theory: A. Chernikov, *Bounding VC density by dp-rank*, 2026, a proof in Lean,
https://github.com/archernikov/vc-density-dp-rank. The theorems here are another proof of the case
`n = 1` in theories without the independence property.

V. Guingona and C. D. Hill ask this with the bound `C * |B| ^ n` in the place of the infimum (*On
Vapnik–Chervonenkis density over indiscernible sequences*, Math. Log. Q. 60 (2014),
arXiv:1108.2554v4, Open Question 1.3). Then the answer is no, already for dp-minimal theories and
two single variables `x` and `y`; see the folder `P0050`. So the number `ε` in the second theorem
cannot be omitted.

The theorems are those of the paper https://model-theory.github.io/papers/P0158/. The paper writes
`F(x; w)` for the formula and counts the subsets of a finite set `V` of `x`-tuples that are cut out
by the parameters `w`. So its `w`, `x` and `V` are `x`, `y` and `B` here.

## Conventions

* `L` is a first-order language, `[L.Structure M]` says that `M` is a structure for `L`, `M ⊨ T`
  says that `M` is a model of `T`, and `T.IsComplete` says that `T` has a model and that every
  sentence or its negation follows from `T`. Mathlib allows empty structures, so `[Nonempty M]` is a
  condition in the definitions.
* In Lean a formula `φ(x; y)` is a formula with the variables `α ⊕ β`, where `α` is the index set of
  `x` and `β` is that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`,
  the condition `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin l ⊕ Fin m` has a tuple
  `x` of length `l` and a tuple `y` of length `m`, and `Fin 1` stands for a single variable.
* A partial type `p(x)` is a set of formulas `χ(x)` without parameters. The empty set `∅` stands for
  the partial type `x = x`. A partial type with parameters is a partial type without parameters in
  the language with new constants for the parameters, and the theory is still complete and without
  the independence property if it was so before. The paper also names the parameters by constants
  (Section 2.1).
* `B : Finset (β → M)` is a finite set of tuples, and `B.card` is the number of its elements.
  `S.ncard` is the number of elements of the set `S`. In Lean it is `0` if `S` is infinite. This
  plays no role here, because there are only finitely many types in one formula over a finite set.
  `Set.range f` is the image of the function `f`.
* `ℝ≥0` is the set of all real numbers `r ≥ 0`, and `ℝ≥0∞` contains `∞` in addition. `⨅` and `⨆` are
  the infimum and the supremum in `ℝ≥0∞`. The infimum of the empty set is `∞`.
* The paper and its sources use a monster model of a complete theory `T`. Here the conditions are
  about all models of `T` that are not too large: `Type (max u v)` is a bound of Lean for their
  size, and it depends on the size of the language, which is given by `u` and `v` in
  `Language.{u, v}`. For complete theories this is the same, by compactness and the theorem of
  Löwenheim and Skolem. `P0158/Solution.lean` has a proof.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped NNReal ENNReal

universe u v u₁ u₂ w

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-! ### Theories without the independence property -/

section

variable {α : Type u₁} {β : Type u₂}

/-- There are `n` tuples `b₀, …, bₙ₋₁` in `M` such that for every set `I` of indices some tuple `a`
satisfies `φ(a; bᵢ)` for the indices `i ∈ I` and for no others. -/
def Formula.HasIndependencePropertyAt (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (n : ℕ) :
    Prop :=
  ∃ b : Fin n → β → M, ∀ I : Set (Fin n), ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (b i)) ↔ i ∈ I

/-- The formula `φ(x; y)` has the **independence property** in the theory `T`: for every `n` there
are tuples `b₀, …, bₙ₋₁` in a model of `T` such that every set of indices is the set of all `i` for
which `φ(a; bᵢ)` is true, for a suitable tuple `a`. -/
def Theory.HasIndependenceProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ n : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasIndependencePropertyAt M n

/-- The theory `T` is **NIP**, or does not have the independence property: no formula `φ(x; y)` in
finitely many variables has the independence property in `T`. (P. Simon, *A Guide to NIP Theories*,
Lecture Notes in Logic 44, 2015, Definition 2.10, with the numbers of the author's version of 16
October 2015. The paper says instead that the VC-density of every formula is finite. By the lemma of
Sauer and Shelah this is the same.) -/
def Theory.IsNIP (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasIndependenceProperty φ

end

/-! ### Types over a finite set in one formula -/

namespace Formula

variable {α β : Type*} {M : Type w} [L.Structure M]

/-- The **type of the tuple `a` over the set `B` in the formula `φ(x; y)`**. It is given by the set
of all tuples `b` in `B` for which `φ(a; b)` is true. -/
def typeOver (φ : L.Formula (α ⊕ β)) (B : Set (β → M)) (a : α → M) : Set (β → M) :=
  {b ∈ B | φ.Realize (Sum.elim a b)}

/-- The set of all **types over the finite set `B` in the formula `φ(x; y)` that are consistent with
the partial type `p(x)`**. Such a type is given by the set `S` of all tuples `b` in `B` for which it
contains the formula `φ(x; b)` and not its negation. It is consistent with `p` if, for every finite
part `p₀` of `p`, some tuple `a` of `M` satisfies all formulas in `p₀` and has the type `S` over
`B`. -/
def typesOver (φ : L.Formula (α ⊕ β)) (p : Set (L.Formula α)) (B : Finset (β → M)) :
    Set (Set (β → M)) :=
  {S | ∀ p₀ : Finset (L.Formula α), ↑p₀ ⊆ p →
    ∃ a : α → M, (∀ χ ∈ p₀, χ.Realize a) ∧ φ.typeOver B a = S}

end Formula

/-! ### VC-density and dp-rank -/

namespace Theory

variable (T : L.Theory)

/-- The real number `r` is a **possible exponent** for the formula `φ(x; y)` with respect to the
partial type `p(x)` in the theory `T`: there is a constant `C` such that, for every finite nonempty
set `B` of tuples in a model of `T`, there are at most `C * |B| ^ r` types over `B` in the formula
`φ` that are consistent with `p`.

The empty set is left out, because there is one type over it if `p` is consistent, while `0 ^ r = 0`
for `r > 0`. -/
def HasVCExponentOn {α β : Type} (p : Set (L.Formula α)) (φ : L.Formula (α ⊕ β)) (r : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (B : Finset (β → M)),
    B.Nonempty → ((φ.typesOver p B).ncard : ℝ) ≤ C * (B.card : ℝ) ^ r

/-- The **VC-density** of the formula `φ(x; y)` with respect to the partial type `p(x)` in the
theory `T`: the infimum of all possible exponents `r ≥ 0`. It is `∞` if there is no possible
exponent. For `p = ∅`, that is, for the partial type `x = x`, this is the VC-density of `φ`, because
then every tuple `a` in the definition of `typesOver` is allowed. (Kaplan, Onshuus and Usvyatsov,
Section 5; Sections 1.1 and 1.2 of the paper.) -/
noncomputable def vcDensityOn {α β : Type} (p : Set (L.Formula α)) (φ : L.Formula (α ⊕ β)) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : T.HasVCExponentOn p φ r), (r : ℝ≥0∞)

/-- The partial type `p(x)` has **dp-rank at most `n`** in the theory `T`: there are no formulas
`φ₀(x; y₀), …, φₙ(x; yₙ)` and tuples `b i j` in a model of `T`, for `i ≤ n` and `j < ω`, with the
following property. For every function `η` from `{0, …, n}` to `ω` there is a realization `a` of `p`
such that, for all `i` and `j`, the formula `φᵢ(a; b i j)` is true if and only if `j = η i`.

Kaplan, Onshuus and Usvyatsov (Definition 2.1) and the paper (Section 1.2) define this with
indiscernible sequences: of any `n + 1` infinite sequences that are mutually indiscernible over the
parameters of `p`, at least one is still indiscernible if a realization of `p` is added to the
parameters. This is the same (Simon, Proposition 4.22). `P0158/Solution.lean` has a proof for
`n = 1`.

The theory `T` is **dp-minimal** if the partial type `x = x`, for a single variable `x`, has dp-rank
at most `1`: `T.DpRankLE (∅ : Set (L.Formula (Fin 1))) 1`. (Dolich, Goodrick and Lippel,
*Dp-minimality: basic facts and examples*, Notre Dame J. Form. Log. 52 (2011), arXiv:0910.3189v2,
Definitions 2.1 and 2.2.) -/
def DpRankLE {α : Type} (p : Set (L.Formula α)) (n : ℕ) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : Fin (n + 1) → ℕ)
    (φ : ∀ i, L.Formula (α ⊕ Fin (m i))) (b : ∀ i, ℕ → Fin (m i) → M),
    ¬ ∀ η : Fin (n + 1) → ℕ, ∃ a : α → M, (∀ χ ∈ p, χ.Realize a) ∧
      ∀ i j, (φ i).Realize (Sum.elim a (b i j)) ↔ j = η i

end Theory

end FirstOrder.Language

/-! ### The theorems -/

namespace P0158

/-- **The answer to the question of Kaplan, Onshuus and Usvyatsov is yes.** Let `T` be a complete
dp-minimal theory, and let `φ(x; y)` be a formula, where `x` is a single variable. Then `φ` has
VC-density at most `1`. (Theorem 1.2 of the paper.) -/
theorem vcDensity_le_one_of_dpMinimal {L : Language.{u, v}} {T : L.Theory} (hT : T.IsComplete)
    (h : T.DpRankLE (∅ : Set (L.Formula (Fin 1))) 1) {m : ℕ} (φ : L.Formula (Fin 1 ⊕ Fin m)) :
    T.vcDensityOn ∅ φ ≤ 1 := by
  sorry

/-- **The same for finitely many formulas.** Let `T` be a complete dp-minimal theory, and let
`φ₀(x; y), …, φₖ₋₁(x; y)` be formulas, where `x` is a single variable. For every `ε > 0` there is a
constant `C` such that, for every finite nonempty set `B` of tuples in a model of `T`, there are at
most `C * |B| ^ (1 + ε)` types over `B` in these formulas together. Here the type of an element `a`
is given by the sets `{b ∈ B : φᵢ(a; b)}` for all `i < k`. (Section 1.2 of the paper.) -/
theorem exists_card_types_le_of_dpMinimal {L : Language.{u, v}} {T : L.Theory} (hT : T.IsComplete)
    (h : T.DpRankLE (∅ : Set (L.Formula (Fin 1))) 1) {k m : ℕ}
    (φ : Fin k → L.Formula (Fin 1 ⊕ Fin m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (B : Finset (Fin m → M)),
      B.Nonempty → ((Set.range fun (a : Fin 1 → M) (i : Fin k) => (φ i).typeOver B a).ncard : ℝ) ≤
        C * (B.card : ℝ) ^ (1 + ε) := by
  sorry

/-- **The best bound.** Let `T` be a complete dp-minimal theory with an infinite model `M`. Then the
supremum of the VC-densities of all formulas `φ(x; y)` with a single variable `x` is `1`. For
example, the formula `x = y` has VC-density `1`. (Section 1.2 of the paper. Aschenbrenner, Dolich,
Haskell, Macpherson and Starchenko, Section 3.2, write `vc(1)` for this number.) -/
theorem iSup_vcDensity_eq_one_of_dpMinimal {L : Language.{u, v}} {T : L.Theory} (hT : T.IsComplete)
    (h : T.DpRankLE (∅ : Set (L.Formula (Fin 1))) 1) (M : Type (max u v)) [L.Structure M] [M ⊨ T]
    [Infinite M] : (⨆ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)), T.vcDensityOn ∅ φ) = 1 := by
  sorry

/-- **Partial types of dp-rank at most `1`.** Let `T` be a complete theory without the independence
property, let `p(x)` be a partial type of dp-rank at most `1`, where `x` is a tuple of length `l`,
and let `φ(x; y)` be a formula. Then `φ` has VC-density at most `1` with respect to `p`.
(Theorem 1.3 of the paper, first part.) -/
theorem vcDensity_le_one_of_dpRank_le_one {L : Language.{u, v}} {T : L.Theory} (hT : T.IsComplete)
    (hNIP : T.IsNIP) {l m : ℕ} {p : Set (L.Formula (Fin l))} (hp : T.DpRankLE p 1)
    (φ : L.Formula (Fin l ⊕ Fin m)) : T.vcDensityOn p φ ≤ 1 := by
  sorry

/-- **A finite part of the partial type is enough.** In the situation of the theorem before, for
every real number `r > 1` there is a finite part `p₀` of `p` such that `r` is a possible exponent
for `φ` with respect to `p₀`. (Theorem 1.3 of the paper, second part.) -/
theorem exists_finite_part_of_dpRank_le_one {L : Language.{u, v}} {T : L.Theory} (hT : T.IsComplete)
    (hNIP : T.IsNIP) {l m : ℕ} {p : Set (L.Formula (Fin l))} (hp : T.DpRankLE p 1)
    (φ : L.Formula (Fin l ⊕ Fin m)) {r : ℝ} (hr : 1 < r) :
    ∃ p₀ : Finset (L.Formula (Fin l)), ↑p₀ ⊆ p ∧
      T.HasVCExponentOn (p₀ : Set (L.Formula (Fin l))) φ r := by
  sorry

end P0158
