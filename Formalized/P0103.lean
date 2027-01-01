module

public import Formalized.P0103.Counting
public import Formalized.P0103.Defs
public import Formalized.P0103.OneModel
import Formalized.P0103.Converse
import Formalized.P0103.Example
import Formalized.P0103.Strong
import Formalized.P0103.Types
import Mathlib.Tactic.TFAE

/-!
# P0103: uniform local character over finite sets in NTP₂ theories

Let `T` be a complete theory. A. Chernikov and C. Jiang (*Fractional Helly property and
combinatorics of forking in NTP₂ theories*, 2026, arXiv:2605.18123v1, Section 9) introduced the
*uniform local character over finite sets*, ULCFS. A formula `φ(x; y)` has ULCFS for the number `k`
if there are a finite set `Δ` of formulas and a number `n` with the following property. For every
finite set `B` and every complete `φ`-type `p` over `B` there is a subset `C` of `B` with at most
`n` elements such that no formula `φ(x; b)` in `p` `(Δ, n, k)`-divides over `C` inside `B`. This
means that there is no `Δ(C)`-indiscernible sequence `b = b₀, …, bₙ₋₁` of parameters in `B` along
which the formulas `φ(x; bᵢ)` are `k`-inconsistent. The formula has *strong* ULCFS for `k` if this
is true even for sequences that need not lie in `B`. It has ULCFS, or strong ULCFS, if it has the
property for every `k`. Conjecture 9.17 of the paper says:

*If `φ(x, y)` is NTP₂ (or even `T` is NTP₂), then `φ(x, y)` satisfies ULCFS. If `φ(x, y)` is
resilient (or even `T` is resilient), then `φ(x, y)` satisfies strong ULCFS.*

Both statements are true for theories (`P0103.hasULCFS_of_isNTP2`,
`P0103.hasStrongULCFS_of_isResilient`), and both are false for single formulas
(`P0103.not_conjecture_ntp2`, `P0103.not_conjecture_resilient`).

## The notions in Lean

* A formula `φ(x; y)`, whose variables are divided into the tuples `x` and `y`, is a formula with
  the variables `Fin m ⊕ Fin n`. It is true for the tuples `a` and `b` if
  `φ.Realize (Sum.elim a b)` holds. The variable `x` is a single variable if `m = 1`.
* `T.HasULCFSFor φ k` and `T.HasStrongULCFSFor φ k` say that `φ(x; y)` has ULCFS, or strong ULCFS,
  for `k`, and `T.HasULCFS` and `T.HasStrongULCFS` say this for all formulas in finitely many
  variables and all `k`. The definitions are in `Formalized.P0103.Defs`. The sets `B` and `C` are
  sets of tuples, and the type `p` is given by a tuple `a` that realizes it. All models of `T` are
  considered, with the same `Δ` and `n`. In `Formalized.P0103.OneModel` we show that it is enough to
  consider one model, for example a monster model, and that sets `B` and `C` of elements give the
  same notions.
* `T.IsNTP2` means that no formula has the tree property of the second kind in a model of `T`
  (`Formalized.Common.Forking`), and `T.IsResilient` means that all formulas are resilient: if
  `(aᵢ)`, for `i ∈ ℤ`, is an indiscernible sequence, `(bⱼ)`, for `j ∈ ℕ`, is a sequence with
  `b₀ = a₀` that is indiscernible over the other `aᵢ`, and the formulas `φ(x; aᵢ)` are consistent,
  then the formulas `φ(x; bⱼ)` are consistent. `¬ T.HasTreePropertyTwo φ` and `T.IsResilientFor φ`
  are the properties of a single formula. The formula `φ(x; y₁) ∧ … ∧ φ(x; yₜ)` is
  `φ.conjCopies (Fin t)`.

## Main results

* `P0103.tfae_isNTP2`: **for a complete theory the following are equivalent.** The theory is NTP₂;
  it is resilient; it has strong ULCFS; it has ULCFS; all formulas `φ(x; y)`, where `x` is a single
  variable, have ULCFS for `k = 2`. This also answers Problem 9.5 of Chernikov and Jiang.
* `P0103.exists_isResilientFor_not_hasULCFSFor`: **there is a complete theory with a formula
  `φ(x; y)` that does not have ULCFS for `k = 2`, although all formulas `φ(x; y₁) ∧ … ∧ φ(x; yₜ)`
  are resilient.**
* `P0103.isNTP2_iff_hasPolynomialBound`: a complete theory is NTP₂ if and only if for every formula
  `φ(x; y)` there is a number `d` such that for all `k` the families of pairwise `1`-inconsistent
  consistent sets of at most `k` formulas `φ(x; a)`, for `a` in a set with `ℓ ≥ 1` elements, have at
  most `c ℓ ^ d` members, where `c` depends on `k` but `d` does not. For theories this is the last
  statement of Conjecture 9.25 of Chernikov and Jiang. The version of this conjecture for a single
  formula and its conjunctions is not treated here, apart from the formula in the second theorem,
  which satisfies it.

## The proof

The proof follows the paper on P0103, *Uniform local character over finite sets in NTP₂ theories*.
All numbers of statements are those of its version 1.

* `Formalized.P0103.Defs`: the definitions.
* `Formalized.P0103.OneModel`: one model is enough, and sets of elements in place of sets of tuples.
* `Formalized.P0103.Ramsey`, `Formalized.P0103.Definable`, `Formalized.P0103.Compactness`:
  indiscernibility and dividing for finitely many formulas.
* `Formalized.P0103.Selection`: the combinatorial part of Section 3 of the paper.
* `Formalized.P0103.Strong`: NTP₂ theories have strong ULCFS (Theorem 3.1).
* `Formalized.P0103.TwoInconsistent`, `Formalized.P0103.Converse`: the other implications between
  the five properties.
* `Formalized.P0103.Counting`: the number of partial types (Corollary 1.3).
* `Formalized.P0103.Digraph`: a directed graph without short cycles (Lemma 5.1).
* `Formalized.P0103.Words`, `Formalized.P0103.Hulls`, `Formalized.P0103.Convex`: free groups, the
  parameters of the example, and subtrees (Lemma 5.2).
* `Formalized.P0103.Median`, `Formalized.P0103.Pairs`: sets that are defined by a few parameters and
  are contained in the sets of other parameters (Lemma 5.4 and a part of Proposition 5.7).
* `Formalized.P0103.Helly`: common points of the sets of finitely many parameters (Lemmas 5.5 and
  5.6).
* `Formalized.P0103.Criterion`, `Formalized.P0103.Structure`, `Formalized.P0103.Example`: the
  formula without ULCFS and its conjunctions (Propositions 5.3 and 5.7).
* `Formalized.P0103.Types`: the number of partial types in the example (Proposition 5.8).

The paper quotes the theorem of Chernikov that NTP₂ theories are resilient and a theorem of Kaplan
and Simon on patterns in resilient theories. The first one is proved in
`Formalized.Common.ResilienceTransfer`, with a copy of the formal proof of Chernikov, and the second
one, in a finite form, in `Formalized.Common.SetsPattern`.

The proof differs from the paper in the following points.

* In the proof of Theorem 3.1 the paper uses a probability measure on tuples that protects every
  element with probability at least `1 / 2`, and the minimax theorem of von Neumann. Here the tuples
  are chosen one after the other, and the elements that were not protected so far get more weight.
* The paper gets an infinite pattern from the failure of strong ULCFS. Here patterns of all finite
  sizes are enough.
* The tree property of the second kind for a formula `φ(x; y)` gives arrays for another formula with
  the same `x` in which any two formulas in a row are inconsistent. The paper quotes this. Here it
  is proved directly, for finitely many rows.
* The paper quotes both directions of Corollary 1.3 from Chernikov and Jiang. Here they are proved.
* The directed graph of the example is one infinite graph. In the paper it is a disjoint union of
  finite graphs, whose vertices and arrows are defined in the same way.
* Apart from this, the example is that of the paper, but the proof of Lemma 5.4 is another one. The
  paper uses the median of three subtrees and shows that among a large number of parameters there
  are four for which the median of three belongs to the set of the fourth one. Here one of three
  sets that are defined by paths between subtrees has this property, even for many parameters in the
  place of the fourth one. The proof uses only the prefix order on a free group.
* The paper proves Proposition 5.7 in a monster model, for sequences that are indiscernible over a
  common solution. Here we prove a statement on finitely many pairs of parameters in the example
  itself, and only this statement is transferred to other models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v

namespace P0103

variable {L : Language.{u, v}} {T : L.Theory}

/-! ### Theories -/

/-- **Theorem.** For a complete theory `T` the following are equivalent.
1. `T` is NTP₂.
2. `T` is resilient.
3. `T` has strong ULCFS.
4. `T` has ULCFS.
5. All formulas `φ(x; y)` in which `x` is a single variable have ULCFS for `k = 2`. -/
theorem tfae_isNTP2 (hT : T.IsComplete) :
    List.TFAE [T.IsNTP2, T.IsResilient, T.HasStrongULCFS, T.HasULCFS,
      ∀ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)), T.HasULCFSFor φ 2] := by
  tfae_have 1 → 2 := fun h => h.isResilient
  tfae_have 2 → 1 := fun h => h.isNTP2
  tfae_have 1 → 3 := fun h m n φ k => h.hasStrongULCFSFor hT φ k
  tfae_have 3 → 4 := fun h => h.hasULCFS
  tfae_have 4 → 5 := fun h m φ => h 1 m φ 2
  tfae_have 5 → 1 := Theory.isNTP2_of_forall_hasULCFSFor_two
  tfae_finish

/-- **The first question for theories.** In a complete NTP₂ theory every formula has ULCFS. -/
theorem hasULCFS_of_isNTP2 (hT : T.IsComplete) (h : T.IsNTP2) : T.HasULCFS :=
  ((tfae_isNTP2 hT).out 1 4).1 h

/-- **The second question for theories.** In a complete resilient theory every formula has strong
ULCFS. -/
theorem hasStrongULCFS_of_isResilient (hT : T.IsComplete) (h : T.IsResilient) :
    T.HasStrongULCFS :=
  ((tfae_isNTP2 hT).out 2 3).1 h

/-- **The number of partial types.** A complete theory is NTP₂ if and only if every formula
`φ(x; y)` in finitely many variables has a polynomial bound for the size of the families of pairwise
`1`-inconsistent consistent sets of at most `k` instances, with an exponent that does not depend on
`k`. -/
theorem isNTP2_iff_hasPolynomialBound (hT : T.IsComplete) :
    T.IsNTP2 ↔ ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.HasPolynomialBound φ :=
  ⟨fun h _ _ φ => h.hasPolynomialBound hT φ, fun h =>
    Theory.isNTP2_of_forall_hasPolynomialBound fun m φ => h 1 m φ⟩

/-! ### Single formulas -/

/-- **Theorem.** There are a complete theory `T` and a formula `φ(x; y)`, where `x` and `y` are
single variables, that does not have ULCFS for `k = 2`, although `φ(x; y)` and all formulas
`φ(x; y₁) ∧ … ∧ φ(x; yₜ)` are resilient. Moreover, all these formulas have polynomial bounds for the
number of partial types, as in `P0103.isNTP2_iff_hasPolynomialBound`. -/
theorem exists_isResilientFor_not_hasULCFSFor :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (φ : L.Formula (Fin 1 ⊕ Fin 1)), T.IsComplete ∧
      ¬ T.HasULCFSFor φ 2 ∧ T.IsResilientFor φ ∧ ∀ t : ℕ,
        T.IsResilientFor (φ.conjCopies (Fin t)) ∧ T.HasPolynomialBound (φ.conjCopies (Fin t)) := by
  classical
  obtain ⟨V, _, r, hr, hdom⟩ := exists_digraph
  have h (t : ℕ) := isResilientFor_conjCopies_largeFormula hr (Fin t)
  exact ⟨lang, lang.completeTheory (Carrier r), largeFormula,
    completeTheory.isComplete lang (Carrier r), not_hasULCFSFor_largeFormula hr.one hdom,
    (h 1).of_conjCopies, fun t => ⟨h t, hasPolynomialBound_conjCopies_largeFormula hr (Fin t)⟩⟩

/-- **The first statement for single formulas is false**: it is not true that in every complete
theory every formula without the tree property of the second kind has ULCFS. -/
theorem not_conjecture_ntp2 :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory) (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)),
      T.IsComplete → ¬ T.HasTreePropertyTwo φ → ∀ k, T.HasULCFSFor φ k := by
  intro h
  obtain ⟨L, T, φ, hT, hφ', hφ, -⟩ := exists_isResilientFor_not_hasULCFSFor
  exact hφ' (h L T 1 1 φ hT hφ.not_hasTreePropertyTwo 2)

/-- **The second statement for single formulas is false**: it is not true that in every complete
theory every resilient formula has strong ULCFS. -/
theorem not_conjecture_resilient :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory) (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)),
      T.IsComplete → T.IsResilientFor φ → ∀ k, T.HasStrongULCFSFor φ k := by
  intro h
  obtain ⟨L, T, φ, hT, hφ', hφ, -⟩ := exists_isResilientFor_not_hasULCFSFor
  exact hφ' (h L T 1 1 φ hT hφ 2).hasULCFSFor

end P0103
