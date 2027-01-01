module

public import Formalized.Common.IndependenceProperty
public import Formalized.Common.Monster
public import Formalized.P0046.Defs
import Formalized.Common.NTP2Arrays
import Formalized.P0046.NIP
import Formalized.P0046.OneVariable
import Formalized.P0046.Sequence
import Formalized.P0046.TypesTP2
import Mathlib.Tactic.TFAE

/-!
# P0046: singular local character in NTP₂ theories

Let `T` be a complete theory, and let `|T|` be the number of formulas in the language of `T`. Let
`μ` be a singular cardinal such that `|T|` is less than the cofinality of `μ`. I. Kaplan and P.
Simon ask the following questions in *Some NIP-like phenomena in NTP₂*, Münster Lectures in
Mathematics 5, EMS Press, 2026, 171–191 (arXiv:1707.05087v2).

* **Question 5.2.** Suppose that `T` is NTP₂.
  (a) Let `M` be a model of size `μ`, and let `q` be a type over `M`. Is there a model `N ≼ M` of
  size less than `μ` such that `q` does not fork over `N`?
  (b) Let `A` be a set of size `μ`, and let `q` be a type over `A`. Is there a subset `B` of `A` of
  size less than `μ` such that `q` does not divide over `B`? (The bounds for the sizes of `N` and
  `B` are not repeated in the question. They are those of Theorem 5.1 there.)
* **Question 5.7.** Suppose that `T` is NTP₂, and let `p` be a global type that does not fork over a
  model `M` of size `μ`. Is there a model `N ≼ M` of size less than `μ`, or at least a model
  `N ≼ 𝕄` of size less than `μ`, such that `p` does not fork over `N`? Here `𝕄` is the monster
  model. A weaker form of the question is about types `p` that are finitely satisfiable in `M`.
* **Question 5.8.** Suppose that `T` is NIP, and let `p` be a global type that is invariant over a
  model `M` of size `μ`. Is there a model `N ≼ M` of size less than `μ`, or at least a model
  `N ≼ 𝕄` of size less than `μ`, such that `p` is invariant over `N`?

The answer to all these questions is yes, also in the strongest form where `N` is a submodel of `M`.
Moreover, the statements in Questions 5.2 and 5.7 characterize NTP₂ theories. It is even enough to
know, for one single cardinal `μ`, the weakest form of one of them for types in one variable. The
statement in Question 5.8 is not true in all NTP₂ theories.

## The notions in Lean

* As in the literature, everything takes place in a monster model `𝕄`, that is, in a `κ`-saturated
  and strongly `κ`-homogeneous model of `T` (`FirstOrder.Language.IsMonster`). The cardinal `μ` is
  less than `κ`. The *models* `M` and `N` are elementary substructures of `𝕄`.
* `T.IsNTP2` means that no formula `φ(x; y)`, where `x` and `y` are finite tuples of variables, has
  the tree property of the second kind in a model of `T`, and `T.IsNIP` means that no such formula
  has the independence property.
* The language can have any size. Its number of symbols is `L.card`, and so the number of formulas
  is `max ℵ₀ L.card`. The cofinality of the cardinal `μ` is `μ.ord.cof`. The condition
  `|T| < cf(μ)` is the hypothesis `hTμ` below. The function `lift` is only needed because the
  language and the model may belong to different universes.
* A global type in the variables `x₀, …, xₙ₋₁` is a complete type over `𝕄`
  (`FirstOrder.Language.GlobalType`), and `p.Contains φ b` says that the formula `φ(x; b)` belongs
  to `p`. The type `p` does not fork over the set `A` if it contains no formula that forks over `A`
  (`FirstOrder.Language.GlobalType.NonforkingOver`). It is finitely satisfiable in `A` if every
  formula in `p` is satisfied by a tuple from `A`
  (`FirstOrder.Language.GlobalType.IsFinitelySatisfiable`). It is invariant over `A` if for tuples
  `b` and `c` with the same type over `A` the formulas `φ(x; b)` and `φ(x; c)` are both in `p` or
  both not in `p` (`FirstOrder.Language.GlobalType.IsInvariant`).
* Every type over a set `A` of size less than `κ` is realized in `𝕄`. So a type in finitely many
  variables over `A` is given by a finite tuple `a` in `𝕄`. Then `L.TypeForks a A N` says that the
  type of `a` over `A` contains a formula that forks over `N`, and `L.TypeDivides a A B` says that
  it contains a formula that divides over `B`.
* Dividing and forking of formulas are defined in `Formalized.Common.Forking`. The formula `φ(x; b)`
  divides over `C` if there are a number `k` and tuples `b₀, b₁, …` with the same type over `C` as
  `b` such that no `k` of the formulas `φ(x; bᵢ)` have a common solution. For a fixed `k` we say
  that `φ(x; b)` `k`-divides over `C`. The formula forks over `C` if it implies a finite disjunction
  of formulas that divide over `C`. In Lean the tuples `bᵢ` and the parameters of the disjunction
  may belong to an elementary extension of `𝕄`. For sets `C` of size less than `κ` this makes no
  difference.

## Main results

* `P0046.exists_nonforkingOver`: **the answer to Question 5.7.**
* `P0046.exists_not_typeForks`, `P0046.exists_not_typeDivides`: **the answers to the two parts of
  Question 5.2.**
* `P0046.exists_isInvariant`: **the answer to Question 5.8.**
* `P0046.tfae_isNTP2`: **the characterization of NTP₂ theories.** For every singular cardinal `μ`
  with `|T| < cf(μ)`, each of the statements `P0046.LocalCharacterGlobal`,
  `P0046.LocalCharacterCoheir`, `P0046.LocalCharacterModels` and `P0046.LocalCharacterSets` is
  equivalent to `T` being NTP₂. It does not matter whether we consider types in finitely many
  variables or only types in one variable.
* `P0046.exists_globalType_of_not_isNTP2`: if `T` is not NTP₂, then for every cardinal `μ > |T|`,
  regular or singular, there are a model `M` of size `μ` and a global type `p` in one variable that
  is finitely satisfiable in `M`, such that `p` forks over all sets of size less than `μ`.

## The proof

Let `T` be NTP₂.

**Types over sets.** Suppose that the type `q` over `A` divides over all subsets of `A` of size less
than `μ`. Since `|T| < cf(μ)`, there are one formula `φ(x; y)` and one number `k` such that for all
these subsets `B` some formula `φ(x; b)` in `q` `k`-divides over `B`. Since `μ` is singular, a
combinatorial lemma gives arbitrarily many formulas `φ(x; bᵢ)` in `q` such that each of them
`k`-divides over the parameters of all others. A. Chernikov proved that NTP₂ theories are
*resilient* (*NTP₂ and resilience*, 2026, https://github.com/archernikov/ntp2-resilience), and this
gives a bound for the number of such formulas, which is a contradiction. For a type over a model `M`
we choose a model `N ≼ M` of size less than `μ` that contains the set `B` which we have found.
Forking over models is the same as dividing in NTP₂ theories, so the type does not fork over `N`.

**Global types.** Now let `p` be a global type that does not fork over `M`. With the same
combinatorial lemma we find, for every set `A` of size `μ`, a model `N ≼ M` of size less than `μ`
such that no formula in `p` with parameters from `A` forks over `N`. Here we use that a formula
`φ(x; y)` in an NTP₂ theory cannot have the following pattern for large `r`: there are tuples
`a₀, …, aᵣ₋₁` and, for every set `K` of numbers less than `r`, a tuple `b_K` such that `φ(aⱼ; b_K)`
is true for all `j ∈ K`, and `φ(x; b_K)` `k`-divides over the tuples `aⱼ` with `j ∉ K`. Then we show
that it is enough to consider the set `A` that consists of `M` and a sequence `u₀, u₁, …` such that
every `uⱼ` realizes the restriction of `p` to `M` and the tuples `uᵢ` with `i < j` (a Morley
sequence of `p` over `M`). This uses an amalgamation theorem of P. Simon for nonforking types over
models.

**Invariant types.** NIP theories are NTP₂, and in an NIP theory a global type is invariant over a
model if and only if it does not fork over the model. So the answer to Question 5.8 follows from the
answer to Question 5.7.

**Theories that are not NTP₂.** We take a formula `φ(x; y)`, where `x` is a single variable, with
the tree property of the second kind, and we build the model `M` with Skolem functions from an array
of parameters with `μ` rows. The type `p` is a limit of tuples that satisfy the first formulas in
finitely many rows.

The proof is divided into the following files.

* `Formalized.Common.DividesWith`: dividing with a fixed number `k`.
* `Formalized.P0046.Defs`: global types that do not fork.
* `Formalized.P0046.Conjugates`, `Formalized.P0046.StrictLimits`: over models of NTP₂ theories
  forking is the same as dividing, and nonforking has the left extension property (A. Chernikov and
  I. Kaplan).
* `Formalized.P0046.ChainCondition`: the chain condition for nonforking (I. Ben Yaacov and A.
  Chernikov).
* `Formalized.P0046.Amalgamation`: the amalgamation theorem (P. Simon).
* `Formalized.Common.ResilienceTransfer`: resilience for all languages and all models.
* `Formalized.Common.IndiscernibleLimits`: from finite sequences of all lengths we get indiscernible
  sequences with the same properties. This is used in the next three files.
* `Formalized.P0046.RowPattern`: for every formula `φ(x; y)` and every number `k` there is a bound
  for the length of sequences of formulas `φ(x; bᵢ)` that have a common solution and each of which
  `k`-divides over the parameters of the others.
* `Formalized.Common.IndiscernibleRows`, `Formalized.Common.SetsPattern`: there are no large
  patterns with a parameter for every set of indices.
* `Formalized.P0046.Selection`: the combinatorial lemma for singular cardinals.
* `Formalized.P0046.TypesOverSets`: types over sets and over models.
* `Formalized.P0046.SmallParts`, `Formalized.P0046.Sequence`: global types.
* `Formalized.Common.NTP2OneVariable`: a theory that is not NTP₂ has a formula `φ(x; y)`, where `x`
  is a single variable, with the tree property of the second kind (A. Chernikov).
* `Formalized.P0046.FinsetArray`, `Formalized.P0046.TypesTP2`: theories that are not NTP₂.
* `Formalized.P0046.NIP`: in NIP theories, a global type does not fork over a model if and only if
  it is invariant over the model.

## Differences from the paper

The proof follows the paper on P0046, *A characterization of NTP₂ theories by singular local
character*. There are these differences.

* The paper quotes the theorems on NTP₂ theories that it needs. Here all of them are proved. The
  proof of the theorem of Chernikov on resilience is a copy of Chernikov's formalization
  (`Formalized/Vendor/NTP2Resilience`). The proof that forking is the same as dividing over models
  does not use the broom lemma of Chernikov and Kaplan, but another combinatorial lemma
  (`FirstOrder.Language.exists_reducesTo`).
* The paper proves the theorem for global types that do not fork over a set `A`, and then the smaller
  set is a subset of `A`. Here `A` and the smaller set are models.
* For the patterns with a parameter for every set of indices the paper quotes a theorem of Kaplan
  and Simon (Theorem 4.4 there). Here a bound for the size of these patterns is proved directly
  from resilience.
* For theories that are not NTP₂ the paper starts with an array in which any two formulas in a row
  are inconsistent. Here there is a number `k` such that no `k` formulas in a row have a common
  solution. The rows of the array are mutually indiscernible from the beginning. The construction
  uses only the Skolem functions of the language and no other new symbols: the tuples whose types
  converge to `p` are limits of values of Skolem functions, and `M` is generated by them and one
  entry of every row.
* The paper also shows with examples that the conditions on `μ` cannot be omitted, and that the
  corresponding statements for finite satisfiability and for invariance are not true in all NTP₂
  theories. These examples are not formalized.
-/

@[expose] public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language Set

namespace P0046

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type w} [L.Structure 𝕄] {κ μ : Cardinal.{w}}

/-! ### Preparation -/

/-- We may pass to a cardinal `κ' ≤ κ` that is regular and larger than the size of the language,
such that the given set has fewer than `κ'` elements. -/
theorem exists_bigMonster (h𝕄 : L.IsMonster κ 𝕄) (hμκ : μ < κ)
    (hTμ : max ℵ₀ (lift.{w} L.card) < lift.{max u v} μ) {A : Set 𝕄} (hA : #A = μ) :
    ∃ κ' : Cardinal.{w}, RegularUncountable κ' ∧ BigMonster L κ' 𝕄 ∧ SmallerThan κ' A := by
  have hμ₀ : ℵ₀ < μ := aleph0_lt_lift.1 ((le_max_left _ _).trans_lt hTμ)
  obtain ⟨κ', -, h⟩ := h𝕄.exists_bigMonster (hμ₀.trans hμκ)
    (((le_max_right _ _).trans_lt hTμ).trans (lift_lt.2 hμκ)) (A := A) (hA.trans_lt hμκ)
  exact ⟨κ', h⟩

theorem lift_lt_of_lt_cof (hμ : μ.IsSingular)
    (hTμ : max ℵ₀ (lift.{w} L.card) < lift.{max u v} μ.ord.cof) :
    max ℵ₀ (lift.{w} L.card) < lift.{max u v} μ :=
  hTμ.trans (lift_lt.2 hμ.cof_ord_lt)

variable [Nonempty 𝕄] [𝕄 ⊨ T]

/-! ### The answers to the questions -/

/-- **The answer to Question 5.7.** Let `𝕄` be a monster model of the NTP₂ theory `T`. Let `M` be a
model whose size `μ` is a singular cardinal with `|T| < cf(μ)`, and let `p` be a global type that
does not fork over `M`. Then there is a model `N ≼ M` of size less than `μ` such that `p` does not
fork over `N`. -/
theorem exists_nonforkingOver (hT : T.IsNTP2) (h𝕄 : L.IsMonster κ 𝕄) (hμκ : μ < κ)
    (hμ : μ.IsSingular) (hTμ : max ℵ₀ (lift.{w} L.card) < lift.{max u v} μ.ord.cof)
    {M : L.ElementarySubstructure 𝕄} (hM : #M = μ) {n : ℕ} {p : L.GlobalType 𝕄 (Fin n)}
    (hp : p.NonforkingOver M) :
    ∃ N : L.ElementarySubstructure 𝕄, N ≤ M ∧ #N < μ ∧ p.NonforkingOver N := by
  obtain ⟨κ', _, _, _⟩ := exists_bigMonster h𝕄 hμκ (lift_lt_of_lt_cof hμ hTμ) (A := M) hM
  exact hp.exists_le_nonforkingOver (κ := κ') hT hμ
    (aleph0_lt_lift.1 ((le_max_left _ _).trans_lt hTμ)) ((le_max_right _ _).trans_lt hTμ) hM.le

/-- **The answer to Question 5.2 (a).** Let `𝕄` be a monster model of the NTP₂ theory `T`. Let `M`
be a model whose size `μ` is a singular cardinal with `|T| < cf(μ)`, and let `q` be a type over `M`,
given by a tuple `a` that realizes it. Then there is a model `N ≼ M` of size less than `μ` such that
`q` does not fork over `N`. -/
theorem exists_not_typeForks (hT : T.IsNTP2) (h𝕄 : L.IsMonster κ 𝕄) (hμκ : μ < κ)
    (hμ : μ.IsSingular) (hTμ : max ℵ₀ (lift.{w} L.card) < lift.{max u v} μ.ord.cof)
    {M : L.ElementarySubstructure 𝕄} (hM : #M = μ) {n : ℕ} (a : Fin n → 𝕄) :
    ∃ N : L.ElementarySubstructure 𝕄, N ≤ M ∧ #N < μ ∧ ¬ L.TypeForks a M N := by
  obtain ⟨κ', _, _, _⟩ := exists_bigMonster h𝕄 hμκ (lift_lt_of_lt_cof hμ hTμ) (A := M) hM
  exact hT.exists_le_not_typeForks (κ := κ') hμ
    (aleph0_lt_lift.1 ((le_max_left _ _).trans_lt hTμ)) ((le_max_right _ _).trans_lt hTμ) M hM.le a

/-- **The answer to Question 5.2 (b).** Let `𝕄` be a monster model of the NTP₂ theory `T`. Let `A`
be a set whose size `μ` is a singular cardinal with `|T| < cf(μ)`, and let `q` be a type over `A`,
given by a tuple `a` that realizes it. Then there is a subset `B` of `A` of size less than `μ` such
that `q` does not divide over `B`. -/
theorem exists_not_typeDivides (hT : T.IsNTP2) (h𝕄 : L.IsMonster κ 𝕄) (hμκ : μ < κ)
    (hμ : μ.IsSingular) (hTμ : max ℵ₀ (lift.{w} L.card) < lift.{max u v} μ.ord.cof)
    {A : Set 𝕄} (hA : #A = μ) {n : ℕ} (a : Fin n → 𝕄) :
    ∃ B ⊆ A, #B < μ ∧ ¬ L.TypeDivides a A B := by
  obtain ⟨κ', _, _, _⟩ := exists_bigMonster h𝕄 hμκ (lift_lt_of_lt_cof hμ hTμ) hA
  exact hT.exists_subset_not_typeDivides (κ := κ') hμ
    (aleph0_lt_lift.1 ((le_max_left _ _).trans_lt hTμ)) ((le_max_right _ _).trans_lt hTμ) hA.le a

/-- **The answer to Question 5.8.** Let `𝕄` be a monster model of the NIP theory `T`. Let `M` be a
model whose size `μ` is a singular cardinal with `|T| < cf(μ)`, and let `p` be a global type that is
invariant over `M`. Then there is a model `N ≼ M` of size less than `μ` such that `p` is invariant
over `N`. -/
theorem exists_isInvariant (hT : T.IsNIP) (h𝕄 : L.IsMonster κ 𝕄) (hμκ : μ < κ)
    (hμ : μ.IsSingular) (hTμ : max ℵ₀ (lift.{w} L.card) < lift.{max u v} μ.ord.cof)
    {M : L.ElementarySubstructure 𝕄} (hM : #M = μ) {n : ℕ} {p : L.GlobalType 𝕄 (Fin n)}
    (hp : p.IsInvariant M) :
    ∃ N : L.ElementarySubstructure 𝕄, N ≤ M ∧ #N < μ ∧ p.IsInvariant N := by
  obtain ⟨κ', _, _, _⟩ := exists_bigMonster h𝕄 hμκ (lift_lt_of_lt_cof hμ hTμ) (A := M) hM
  obtain ⟨N, hNM, hN, h⟩ := exists_nonforkingOver hT.isNTP2 h𝕄 hμκ hμ hTμ hM
    (hp.nonforkingOver (κ := κ'))
  have : SmallerThan κ' (N : Set 𝕄) := .of_subset (SetLike.coe_subset_coe.2 hNM)
  have : IsModelSet L (N : Set 𝕄) := ⟨N, rfl⟩
  exact ⟨N, hNM, hN, h.isInvariant (κ := κ') hT⟩

/-! ### Theories that are not NTP₂ -/

omit [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T] in
/-- **Theories that are not NTP₂.** Let `T` be a complete theory that is not NTP₂. Then there is a
formula `φ(x; y)`, where `x` is a single variable, with the following property. Let `𝕄` be a
`κ`-monster model of `T`, and let `μ < κ` be a cardinal with `|T| < μ`. Then there are a model `M`
of size `μ` and a global type `p` in the variable `x` that is finitely satisfiable in `M`, such that
* for every subset `B` of `M` of size less than `μ` there is a tuple `b` in `M` such that `φ(x; b)`
  belongs to `p` and divides over `B`;
* for every set `B` of size less than `μ` there is a tuple `b` such that `φ(x; b)` belongs to `p`
  and divides over `B`. -/
theorem exists_globalType_of_not_isNTP2 (hT : T.IsComplete) (h : ¬ T.IsNTP2) :
    ∃ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)), ∀ {𝕄 : Type w} [L.Structure 𝕄] [Nonempty 𝕄]
      [𝕄 ⊨ T] {κ μ : Cardinal.{w}}, L.IsMonster κ 𝕄 → μ < κ →
      max ℵ₀ (lift.{w} L.card) < lift.{max u v} μ →
      ∃ (M : L.ElementarySubstructure 𝕄) (p : L.GlobalType 𝕄 (Fin 1)), #M = μ ∧
        p.IsFinitelySatisfiable M ∧
        (∀ B ⊆ (M : Set 𝕄), #B < μ →
          ∃ b : Fin m → 𝕄, (∀ i, b i ∈ M) ∧ p.Contains φ b ∧ φ.Divides b B) ∧
        ∀ B : Set 𝕄, #B < μ → ∃ b : Fin m → 𝕄, p.Contains φ b ∧ φ.Divides b B := by
  obtain ⟨m, φ, hφ⟩ := Theory.exists_hasTreePropertyTwo_fin_one h
  exact ⟨m, φ, fun h𝕄 hμκ hTμ => hφ.exists_globalType hT h𝕄
    (aleph0_lt_lift.1 ((le_max_left _ _).trans_lt hTμ)) ((le_max_right _ _).trans_lt hTμ) hμκ⟩

/-! ### The characterization of NTP₂ theories -/

section Definitions

variable (L 𝕄 μ) (n : ℕ)

omit [Nonempty 𝕄]

/-- For every model `M ≼ 𝕄` of size `μ` and every global type `p` in `n` variables that does not
fork over `M`, there is a model `N ≼ M` of size less than `μ` such that `p` does not fork over `N`.
-/
def LocalCharacterGlobal : Prop :=
  ∀ (M : L.ElementarySubstructure 𝕄) (p : L.GlobalType 𝕄 (Fin n)), #M = μ → p.NonforkingOver M →
    ∃ N : L.ElementarySubstructure 𝕄, N ≤ M ∧ #N < μ ∧ p.NonforkingOver N

/-- For every model `M ≼ 𝕄` of size `μ` and every global type `p` in `n` variables that is finitely
satisfiable in `M`, there is a model `N ≼ 𝕄` of size less than `μ` such that `p` does not fork over
`N`. The model `N` need not be contained in `M`. -/
def LocalCharacterCoheir : Prop :=
  ∀ (M : L.ElementarySubstructure 𝕄) (p : L.GlobalType 𝕄 (Fin n)), #M = μ →
    p.IsFinitelySatisfiable M → ∃ N : L.ElementarySubstructure 𝕄, #N < μ ∧ p.NonforkingOver N

/-- For every model `M ≼ 𝕄` of size `μ` and every type `q` over `M` in `n` variables, there is a
model `N ≼ M` of size less than `μ` such that `q` does not fork over `N`. The type `q` is given by a
tuple `a` that realizes it. If `N` were only an elementary submodel of `𝕄`, this would be true for
all theories, because `N` could contain `a`. -/
def LocalCharacterModels : Prop :=
  ∀ (M : L.ElementarySubstructure 𝕄) (a : Fin n → 𝕄), #M = μ →
    ∃ N : L.ElementarySubstructure 𝕄, N ≤ M ∧ #N < μ ∧ ¬ L.TypeForks a M N

/-- For every set `A` of size `μ` and every type `q` over `A` in `n` variables, there is a subset
`B` of `A` of size less than `μ` such that `q` does not divide over `B`. The type `q` is given by a
tuple `a` that realizes it. -/
def LocalCharacterSets : Prop :=
  ∀ (A : Set 𝕄) (a : Fin n → 𝕄), #A = μ → ∃ B ⊆ A, #B < μ ∧ ¬ L.TypeDivides a A B

end Definitions

/-- **A characterization of NTP₂ theories.** Let `𝕄` be a `κ`-monster model of the complete theory
`T`, and let `μ < κ` be a singular cardinal with `|T| < cf(μ)`. The following are equivalent.
1. `T` is NTP₂.
2. Every global type that does not fork over a model `M` of size `μ` does not fork over some model
   `N ≼ M` of size less than `μ`.
3. Every global type that is finitely satisfiable in a model of size `μ` does not fork over some
   model `N ≼ 𝕄` of size less than `μ`.
4. Every type over a model `M` of size `μ` does not fork over some model `N ≼ M` of size less than
   `μ`.
5. Every type over a set `A` of size `μ` does not divide over some subset of `A` of size less than
   `μ`.

In 2–5 we consider types in finitely many variables. The statements 6–9 are the same statements for
types in one variable. -/
theorem tfae_isNTP2 (hT : T.IsComplete) (h𝕄 : L.IsMonster κ 𝕄) (hμκ : μ < κ) (hμ : μ.IsSingular)
    (hTμ : max ℵ₀ (lift.{w} L.card) < lift.{max u v} μ.ord.cof) :
    List.TFAE [T.IsNTP2,
      ∀ n, LocalCharacterGlobal L 𝕄 μ n, ∀ n, LocalCharacterCoheir L 𝕄 μ n,
      ∀ n, LocalCharacterModels L 𝕄 μ n, ∀ n, LocalCharacterSets L 𝕄 μ n,
      LocalCharacterGlobal L 𝕄 μ 1, LocalCharacterCoheir L 𝕄 μ 1,
      LocalCharacterModels L 𝕄 μ 1, LocalCharacterSets L 𝕄 μ 1] := by
  have hTμ' := lift_lt_of_lt_cof hμ hTμ
  -- finitely satisfiable types do not fork
  have hinner (n : ℕ) (h : LocalCharacterGlobal L 𝕄 μ n) : LocalCharacterCoheir L 𝕄 μ n := by
    intro M p hM hp
    obtain ⟨κ', _, _, _⟩ := exists_bigMonster h𝕄 hμκ hTμ' (A := M) hM
    obtain ⟨N, -, hN⟩ := h M p hM (hp.nonforkingOver (κ := κ'))
    exact ⟨N, hN⟩
  -- the example for theories that are not NTP₂
  have hex (h : ¬ T.IsNTP2) : ∃ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m))
      (M : L.ElementarySubstructure 𝕄) (p : L.GlobalType 𝕄 (Fin 1)) (a : Fin 1 → 𝕄), #M = μ ∧
        p.IsFinitelySatisfiable M ∧
        (∀ B ⊆ (M : Set 𝕄), #B < μ →
          ∃ b : Fin m → 𝕄, (∀ i, b i ∈ M) ∧ φ.Realize (Sum.elim a b) ∧ φ.Divides b B) ∧
        ∀ B : Set 𝕄, #B < μ → ∃ b : Fin m → 𝕄, p.Contains φ b ∧ φ.Divides b B := by
    obtain ⟨m, φ, hφ⟩ := exists_globalType_of_not_isNTP2.{u, v, w} hT h
    obtain ⟨M, p, hM, hp, h₁, h₂⟩ := hφ h𝕄 hμκ hTμ'
    obtain ⟨κ', _, _, _⟩ := exists_bigMonster h𝕄 hμκ hTμ' (A := M) hM
    obtain ⟨a, ha⟩ := GlobalType.exists_realizes h𝕄.isSaturated
      (hμ.aleph0_le.trans hμκ.le) (lift_mk_lt_of_finite (hμ.aleph0_le.trans hμκ.le))
      (hM.trans_lt hμκ) p
    refine ⟨m, φ, M, p, a, hM, hp, fun B hB hBμ => ?_, h₂⟩
    obtain ⟨b, hb, hφb, hd⟩ := h₁ B hB hBμ
    exact ⟨b, hb, (ha.realize_iff φ b hb).1 hφb, hd⟩
  tfae_have 1 → 2 := fun h n M p hM hp => exists_nonforkingOver h h𝕄 hμκ hμ hTμ hM hp
  tfae_have 1 → 4 := fun h n M a hM => exists_not_typeForks h h𝕄 hμκ hμ hTμ hM a
  tfae_have 1 → 5 := fun h n A a hA => exists_not_typeDivides h h𝕄 hμκ hμ hTμ hA a
  tfae_have 2 → 3 := fun h n => hinner n (h n)
  tfae_have 2 → 6 := fun h => h 1
  tfae_have 3 → 7 := fun h => h 1
  tfae_have 4 → 8 := fun h => h 1
  tfae_have 5 → 9 := fun h => h 1
  tfae_have 6 → 7 := hinner 1
  tfae_have 7 → 1 := fun h => by
    by_contra hT'
    obtain ⟨m, φ, M, p, -, hM, hp, -, h₂⟩ := hex hT'
    obtain ⟨N, hN, hpN⟩ := h M p hM hp
    obtain ⟨b, hφ, hd⟩ := h₂ N hN
    exact hpN φ b hφ hd.forks
  tfae_have 8 → 1 := fun h => by
    by_contra hT'
    obtain ⟨m, φ, M, -, a, hM, -, h₁, -⟩ := hex hT'
    obtain ⟨N, hNM, hN, haN⟩ := h M a hM
    obtain ⟨b, hb, hφ, hd⟩ := h₁ N (SetLike.coe_subset_coe.2 hNM) hN
    exact haN ⟨m, φ, b, hb, hφ, hd.forks⟩
  tfae_have 9 → 1 := fun h => by
    by_contra hT'
    obtain ⟨m, φ, M, -, a, hM, -, h₁, -⟩ := hex hT'
    obtain ⟨B, hBM, hB, haB⟩ := h M a hM
    obtain ⟨b, hb, hφ, hd⟩ := h₁ B hBM hB
    exact haB ⟨m, φ, b, hb, hφ, hd⟩
  tfae_finish

end P0046
