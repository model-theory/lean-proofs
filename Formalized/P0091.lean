module

public import Formalized.P0091.NSOP
public import Formalized.P0091.NTP2
public import Formalized.P0091.TreeProperty
import Formalized.Common.NTP2

/-!
# P0091: a theory that is NSOP and NTP₂, but not simple

Simple theories have neither the strict order property (SOP) nor the tree property of the second
kind (TP₂). The question is whether the converse holds:

*Is there a complete first-order theory that is NSOP and NTP₂, but not simple?*

See A. Chernikov, *Theories without the tree property of the second kind*, Ann. Pure Appl. Logic 165
(2014), 695–723, after Problem 3.16. G. Conant, *Neostability in countable homogeneous metric
spaces*, Ann. Pure Appl. Logic 168 (2017), 1442–1471, says before Theorem 6.10 that no example is
known.

The answer is yes (`P0091.main`). There is an example in a countable language that has quantifier
elimination and the strong order property SOPₙ for every `n ≥ 3`. One of its reducts is an example
in the language with a single binary relation symbol (`P0091.exists_binary`).

## The notions in Lean

The textbooks define these properties in a monster model. Here the tuples may lie in any model of
the theory. For complete theories this is the same by compactness. All tuples are finite.

* A formula `φ(x; y)`, whose variables are divided into the tuples `x` and `y`, is a formula with
  the variables `α ⊕ β`. It is true for the tuples `a` and `b` if `φ.Realize (Sum.elim a b)` holds.
* `T.IsComplete`: the theory `T` is satisfiable, and every sentence or its negation follows from it.
* `Theory.HasQuantifierElimination T`: every formula is equivalent modulo `T` to a formula without
  quantifiers.
* `T.IsSimple`: no formula `φ(x; y)` has the tree property in a model of `T`. The *tree property*
  means that there are a number `k` and tuples `bₛ` for all finite sequences `s` of natural numbers
  such that no tuple satisfies `k` of the formulas `φ(x; bₛᵢ)`, where `si` runs through the
  successors of one sequence `s`, but for every `s` some tuple satisfies `φ(x; bₜ)` for all nonempty
  initial segments `t` of `s`.
* `T.IsNTP2`: no formula `φ(x; y)` has TP₂ in a model of `T`. The property *TP₂* means that there
  are a number `k` and tuples `bᵢⱼ` for all natural numbers `i` and `j` such that no tuple satisfies
  `k` of the formulas `φ(x; bᵢⱼ)` in one row `i`, but for every choice of one formula in each row
  and for every `m` some tuple satisfies the formulas that are chosen in the first `m` rows. In the
  paper of Chernikov `k` is always `2`. This gives the same NTP₂ theories.
* `T.IsNSOP`: no formula `φ(x; y)` has SOP in a model `M` of `T`. The property *SOP* means that
  there are tuples `b₀, b₁, …` such that the sequence of the sets `φ(M; b₀) ⊂ φ(M; b₁) ⊂ …` is
  strictly increasing.
* `T.HasStrongOrderProperty n`: some formula `φ(x; y)`, where `x` and `y` have the same length, has
  SOPₙ in a model of `T`. The property *SOPₙ* means that there are tuples `b₀, b₁, …` such that
  `φ(bᵢ; bⱼ)` is true for all `i < j`, but there are no tuples `a₀, …, aₙ₋₁` such that `φ(a₀; a₁)`,
  `φ(a₁; a₂)`, …, `φ(aₙ₋₁; a₀)` are true.

The definitions of `IsSimple` and `IsNTP2` are in `Formalized.Common.Forking`, that of `IsNSOP` is
in `Formalized.Common.StrictOrder`, and that of `HasStrongOrderProperty` is in
`Formalized.P0091.StrictOrder`. The last file also proves two well-known facts: stable theories are
NSOP, and SOP implies SOPₙ for all `n ≥ 3`. The models in these definitions lie in the same universe
as the language, which is `Type` here. A complete theory with a finite model is simple. So all
models of the theories in the two theorems are infinite.

## Main results

* `P0091.main`: the answer. The language and the theory of the example are `P0091.lang` and
  `P0091.theory`.
* `P0091.exists_binary`: an example in the language with a single binary relation symbol.

The second main theorem of the paper is in `Formalized.P0091.Hierarchy`: for every `n ≥ 3`, a
complete NTP₂ theory is simple if and only if it does not have the property SOPₙ.

## The proof

The proof follows the paper on P0091, *Simplicity and the strict order property in NTP₂ theories*.
Every model `M` of the theory carries a *random order*. This is a finitely additive probability
measure on the set of all linear orders of `M`. The language does not contain the measure, but only
approximations to it: for every `k` it has relations that give the probability that a tuple is
increasing, with an error of at most `1 / 2 ^ (k + 5)`. The language also has unary functions. If a
tuple consists of a point and of values of these functions at this point, then a slightly larger
error is allowed. Because of this, finitely much information about a structure is enough to decide
whether it can be extended by a new point with given properties. The theory is the model completion
of the class of all these structures.

* The theory is not simple, and it has SOPₙ. For this we consider the relation "`x < y` has a
  probability close to `1`", where the meaning of "close" depends on `n`. It has infinite chains.
  But it has no cycles of length `n`, because the relations `a₀ < a₁`, `a₁ < a₂`, …, `aₙ₋₁ < a₀`
  cannot hold at the same time in a linear order.
* The theory is NSOP. Let `φ(M; a₀) ⊂ φ(M; a₁) ⊂ …` be an increasing sequence, and let `b` be a
  tuple that belongs to these sets only from some place on. We may choose `a₀` and `a₁` before this
  place with the same type over `b`, and `a₂` and `a₃` after it with the same type over `b`, such
  that `(a₀, a₁)` and `(a₂, a₃)` have the same type. We interpolate between the distribution of the
  order on `b`, `a₀`, `a₁` and the distribution on `b`, `a₂`, `a₃`. Somewhere in between the
  distribution is compatible with both truth values of `φ(b; a₀)`. This gives a tuple in `φ(M; a₀)`
  that does not belong to `φ(M; a₁)`.
* The theory is NTP₂. Let `cᵢⱼ` be an array of tuples as in the definition of TP₂. We may choose it
  with mutually indiscernible rows, together with a tuple `b` that satisfies the first formula of
  every row and over which all rows have the same type. A tuple can be inserted into a linear order
  of `m` elements only in a number of ways that is bounded by a polynomial in `m`. If the
  distribution of the order on `b` and `cᵢⱼ` depended on the column `j`, then `b` would have to
  follow all `2 ^ m` choices of columns in `m` rows to some extent, which is impossible for large
  `m`. So it does not depend on `j`, and some tuple satisfies all formulas in one row.

The files are the following.

* `FinProb`, `RandomOrder`, `Transport`: finitely additive probability measures, random orders, and
  the transport of a random order from one set to another.
* `Labels`, `Frame`: the constants, and the structures without the language.
* `AddPoint`, `OnePoint`, `Extension`: extensions of these structures by finitely many points.
* `Ultraproduct`, `Structure`, `Formula`, `Theory`: the language, the class of the structures, and
  its model completion.
* `Glue`: the construction of the new tuple in the proofs that the theory is NSOP and NTP₂.
* `StrictOrder`, `Patterns`: the definitions of SOP and SOPₙ, and symmetric witnesses for SOP and
  for TP₂.
* `Interpolation`, `NSOP`, `Signs`, `NTP2`, `TreeProperty`: the properties of the theory.

The general construction of model completions, in `Formalized.Common.ModelCompanion`, is taken in
part from the project compact-lascar by A. Chernikov; see the references there.

The proof differs from the paper in the following points.

* In the paper, a random order on `M` is a family of probability distributions on the linear orders
  of the finite subsets of `M` that are compatible with each other. Here it is one finitely additive
  probability measure that is defined for all sets of linear orders of `M`.
* In the paper, the label of an `m`-tuple is an approximation to the distribution on all `m!` orders
  of the tuple. Here it is an approximation to a single number, the probability that the tuple is
  increasing. The labels of all permutations of the tuple contain the information about the other
  orders. So the theory is not literally that of the paper.
* The paper requires a margin for every finite set of conditions on tuples with a common source, and
  its size depends on this set. Here there is one requirement for every point and every number `N`
  (`P0091.Labelling.HasRoom`). It concerns the first `N + 1` functions and precisions, and its size
  depends only on `N`.
* In an extension, every new point must be connected by functions with all earlier points of a
  finite set. The paper first changes the functions of the finite structure that is to be copied,
  and then adds the new points one at a time. Here the functions are chosen together with the new
  point (`P0091.Frame.extend_one`).
* In the proof that the theory is NSOP, the paper takes three members of a chain for the strict
  partial order `φ(M; y) ⊂ φ(M; y')`, and it uses that the interval `[0, 1]` is connected. Here we
  take four members of the sequence `φ(M; a₀) ⊂ φ(M; a₁) ⊂ …` and a tuple that belongs only to the
  last two of these sets, and finitely many points of the interval are enough
  (`P0091.exists_two_labellings`).
* In the proof that the theory is NTP₂, the paper takes an array with uncountably many rows and
  finds a suitable row. Here all rows have the same type over the solution of the first formulas,
  and so the first row is suitable (`FirstOrder.Language.Theory.HasTreePropertyTwo.exists_rows`).
* Some conventions are different. There is no monster model. The precisions begin with `0`, so the
  error for the precision `k` is the one that the paper has for `k + 1`. A tuple with a repeated
  entry has the label `0`, whereas in the paper no relation holds for it.

The paper also answers a question of M. Bailetti, *Toward a new dichotomy in NSOP theories*,
arXiv:2611.36324 (2026), Question 1.1. The file `Formalized.P0091.Bailetti` derives this corollary
from `P0091.main`. Proposition 7.1, on closed walks in the theory of the example, is proved in
`Formalized.P0091.LongWalks`, and `Formalized.P0091.Questions` has some of the remarks on Question
7.3.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Cardinal

namespace P0091

/-- **Theorem.** There is a complete theory in a countable language that has quantifier elimination,
is NSOP and NTP₂, and is not simple. It has the strong order property SOPₙ for every `n ≥ 3`. -/
theorem main : ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧
    Theory.HasQuantifierElimination.{0} T ∧ T.IsNSOP ∧ T.IsNTP2 ∧ ¬ T.IsSimple ∧
      ∀ n, 3 ≤ n → T.HasStrongOrderProperty n :=
  ⟨lang, theory, card_lang_le, isComplete_theory, hasQuantifierElimination_theory, isNSOP_theory,
    isNTP2_theory, not_isSimple_theory, fun _ hn => hasStrongOrderProperty_theory (by omega)⟩

/-- **Corollary.** There is a complete theory in the language with a single binary relation symbol
that is NSOP and NTP₂, but not simple. -/
theorem exists_binary : ∃ T : Language.graph.Theory,
    T.IsComplete ∧ T.IsNSOP ∧ T.IsNTP2 ∧ ¬ T.IsSimple := by
  obtain ⟨M, _, _, hM, h⟩ := exists_hasTreePropertyIn
  let := graphHom.reduct M
  have : graphHom.IsExpansionOn M := LHom.isExpansionOn_reduct graphHom M
  have hT : theory ⊆ lang.completeTheory M := fun φ hφ => hM.realize_of_mem φ hφ
  exact ⟨Language.graph.completeTheory M, completeTheory.isComplete _ M,
    (isNSOP_theory.mono hT).completeTheory_of_isExpansionOn graphHom,
    (isNTP2_theory.mono hT).completeTheory_of_isExpansionOn graphHom,
    fun hS => hS 1 2 treeFormula ⟨M, inferInstance, inferInstance, inferInstance, h⟩⟩

end P0091
