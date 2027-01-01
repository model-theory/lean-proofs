module

public import Formalized.P0092.Assembly
public import Formalized.P0092.Main.Model
public import Formalized.P0092.Main.Sequence
public import Formalized.P0092.Theory

/-!
# P0092: the order types of nonstandard models of Peano arithmetic depend on the theory

For a consistent theory `T ⊇ PA` in the language of arithmetic, let `𝒪_T` be the class of the order
types of all nonstandard models of `T`. The question is:

Are there consistent theories `T, T' ⊇ PA` with `𝒪_T ≠ 𝒪_{T'}`?

This is Question 2 in L. Galeotti and B. Löwe, *Order types of models of fragments of Peano
arithmetic*, Bull. Symb. Log. 28 (2022), 182–206. The question goes back to Problem 14 in H.
Friedman, *One hundred and two problems in mathematical logic*, J. Symb. Log. 40 (1975), 113–129.
According to footnote 1 of Galeotti and Löwe, Friedman asks for a theory `T` with
`𝒪_T ≠ 𝒪_{Th(ℕ)}`. Here `Th(ℕ)` is true arithmetic, that is, the set of all sentences that are true
in `ℕ`. The theories need not be effectively axiomatizable. The standard model is left out, because
its order type is the order type of a model of `T` if and only if `T` is true in `ℕ`. So it would
answer the question for a trivial reason.

The answer to both forms of the question is yes. Some nonstandard model `M` of `PA` has an order
that is not isomorphic to the order of any model of true arithmetic. So `𝒪_PA` is not contained in
`𝒪_{Th(ℕ)}`. The same is true for every consistent arithmetical theory `T ⊇ PA` instead of `PA`.
Conversely, there are a complete theory `T' ⊇ PA` and a nonstandard model of true arithmetic whose
order is not isomorphic to the order of any model of `T'`. So `𝒪_{Th(ℕ)}` is not contained in
`𝒪_{T'}`. The models are uncountable, because all countable nonstandard models of `PA` have the same
order type.

X. Zhao has also answered the question, in *Order-types of uncountable models of Peano arithmetic*,
preprint, 2026, arXiv:2612.21609v1. The proof that is formalized here was found independently and
has a similar structure.

## The notions in Lean

* Theories, models and formulas are those of Mathlib. The language `P0092.Lₐ` of arithmetic has the
  symbols `0`, `1`, `+`, `·` and `≤`. It is taken from PaperLib, like the following theory.
* Peano arithmetic is the theory `FirstOrder.Arithmetic.peanoTheory`. It consists of finitely many
  axioms, which say that a model is a discretely ordered commutative semiring in which `x ≤ y` holds
  if and only if `x + z = y` for some `z`, and of the induction axioms for all formulas of the
  language, with any number of parameters.
* `T.IsSatisfiable` means that `T` has a model. By the completeness theorem, this is the same as
  consistency. `T.IsComplete` means that `T` has a model and that every sentence or its negation
  follows from `T`. True arithmetic is `Lₐ.completeTheory ℕ`.
* `P0092.Arithmetical T` means that `T` has a set of axioms whose Gödel numbers form a subset of `ℕ`
  that is definable in the language of arithmetic. For example, Peano arithmetic is arithmetical
  (`P0092.arithmetical_peanoTheory`).
* `P0092.Nonstandard M` means that `M` is not isomorphic to `ℕ`. A model of Peano arithmetic is
  nonstandard if and only if it has an element that is larger than all numerals
  (`P0092.nonstandard_iff`).
* `P0092.HasOrder M α` means that the set `M` with the relation `≤` of the structure is isomorphic
  to the linear order `α`.
* `P0092.SameOrder M N` means that some bijection from `M` to `N` preserves the relation `≤` in both
  directions.
* `P0092.orderTypes T` is the class `𝒪_T`. Its elements are the order types of the linear orders `α`
  such that `P0092.HasOrder M α` holds for some nonstandard model `M` of `T`. Here an order type is
  an isomorphism class of linear orders, as defined in Mathlib.

In Lean, every structure belongs to a universe, and `P0092.orderTypes.{u} T` is the set of the order
types of the nonstandard models of `T` in the universe `u`. The results hold for every universe `u`.
It does not matter that the models are taken from the same universe as the linear orders. If a
nonstandard model of `T` in any universe has the order `α`, and `α` belongs to the universe `u`,
then the order type of `α` is an element of `P0092.orderTypes.{u} T` (`P0092.type_mem_orderTypes`).
As a check of the definitions, it is proved that `𝒪_T` is not empty if `T ⊇ PA` is consistent
(`P0092.orderTypes_nonempty`).

## Main results

* `P0092.main`: the main theorem of the paper. Every consistent arithmetical theory `T ⊇ PA` has a
  nonstandard model of cardinality `2 ^ ℵ₀` whose order is not isomorphic to the order of any model
  of true arithmetic. `P0092.main_peano` is the case `T = PA`, and `P0092.not_orderTypes_subset` is
  the consequence for the classes of order types.
* `P0092.question`: the answer to the question.
* `P0092.question_friedman`: the answer to the form of the question with true arithmetic.
* `P0092.true_arithmetic`: there are a complete theory `T' ⊇ PA` and a linear order that is the
  order of a nonstandard model of true arithmetic, but not the order of any model of `T'`.
* `P0092.complete_theories`: there is a complete theory `T' ⊇ PA` such that `𝒪_T` is not contained
  in `𝒪_{T'}`, for every theory `T` that is true in `ℕ`.

## The proof

For an element `u` of a model of Peano arithmetic, let `[0, u)` be the set of all elements that are
smaller than `u`. Let `B` be a nonstandard element. The *logarithm* of an element `y` with
`1 ≤ y ≤ B` to the base `B` is the standard part of the quotient `log y / log B`. This is a real
number between `0` and `1`. In Lean, `P0092.IsLog B y r` says that the logarithm is `r`. This is
expressed by standard powers: we have `B ^ p ≤ y ^ q` if `p / q < r`, and `y ^ q ≤ B ^ p` if
`r < p / q`. For a set `D` of natural numbers, let `r_D` be the sum of the numbers `4 ^ (-(m + 1))`
with `m ∈ D` (`P0092.patternReal`). The proof has four parts.

* (I) **The order determines logarithms** (`P0092.IsLog.of_orderIso`). Let `B` be a nonstandard
  element of a model `M` such that no strictly increasing map, definable or not, takes `[0, B²)`
  into `[0, B)`. Let `e` be an isomorphism between the orders of `M` and of another model `N`. If
  `r` is the logarithm of `e y` to the base `e B` in `N`, for some `y ≤ B`, then `r` is the
  logarithm of `y` to the base `B` in `M`. The reason is that `[0, u * v)` is the lexicographic
  product of `[0, v)` and `[0, u)`, by division with remainder.
* (II) **Models with given logarithms** (`P0092.exists_isLog_patternReal`). Let `N` be a model of
  Peano arithmetic, and let `D` be the set of all natural numbers `m` such that `δ(m)` holds in `N`,
  for some formula `δ`. Then `r_D` is the logarithm of some `y ≤ B` to the base `B`, for every
  nonstandard element `B` of `N`. So in models of true arithmetic, `r_D` is such a logarithm for
  every arithmetical set `D`. Moreover, for every countable set `Λ` of real numbers there are a real
  number `r ∉ Λ` and a consistent theory `T' ⊇ PA` such that `r` is such a logarithm in all models
  of `T'` (`P0092.exists_theory_realizing`). The theory `T'` says which of the sentences
  `δ(0), δ(1), δ(2), …` are true, for a fixed formula `δ`. By a form of the incompleteness theorem
  (`P0092.exists_undecided`), there is a formula `δ` such that no countable set contains all
  sequences of truth values that are consistent with `PA`.
* (III) **The model** (`P0092.Main.exists_model_of_models`). Let `K n` be models of `PA`, one for
  every natural number `n`, and let `𝒰` be a nonprincipal ultrafilter on `ℕ`. Then the ultraproduct
  of the models `K n` has an elementary substructure `M` with `2 ^ ℵ₀` elements and a nonstandard
  element `B`, such that no strictly increasing map takes `[0, B²)` into `[0, B)`. Only countably
  many real numbers are logarithms of elements `y ≤ B` to the base `B`. If `r_D` is one of them,
  then `D` is *internal*: there is a formula `χ` such that, for every natural number `m`, we have
  `m ∈ D` if and only if `χ(n, m)` holds in `K n` for almost all `n`.
* (IV) **The models `K n`** (`P0092.Main.exists_models`). Let `T ⊇ PA` be a consistent arithmetical
  theory. Then there are models `K n` of `T`, an ultrafilter `𝒰` as in (III) and an arithmetical set
  `D` that is not internal.

For the main theorem, we take models as in (IV), and then `M` and `B` as in (III). So `r_D` is not a
logarithm in `M`. If the order of `M` were isomorphic to the order of a model `N` of true
arithmetic, then `r_D` would be a logarithm in `N` by (II), and so in `M` by (I). For the other
results, we take `K n = ℕ` for all `n`, so that `M` is a model of true arithmetic
(`P0092.exists_model`). Let `Λ` be the set of the logarithms of the elements `y ≤ B` in `M`, and let
`r ∉ Λ` and `T'` be as in (II). If the order of `M` were isomorphic to the order of a model of `T'`,
then `r` would be a logarithm in `M` by (I).

Part (III) is the main part of the proof. The model is generated by elements `x_i < B²`, one for
every branch `i` in a set `S` of branches of a tree. From a strictly increasing map `G` of `[0, B²)`
into `[0, B)` we keep only the values at countably many elements. They confine `G x_i` to a convex
set. The tree is constructed in such a way that, for every countable set `K` of branches, there are
many branches `i` for which this convex set contains no element that is generated by `x_i` and the
generators of the branches in `K`. The set `S` is chosen by a recursion of length `2 ^ ℵ₀` that
takes care of all maps `G`. This uses the perfect set theorem for analytic sets. The elements below
`B²` are given by sequences of natural numbers, and the combinatorics is about finite sets of
natural numbers that depend on `n`. All these sequences and sets are defined in the models `K n` by
formulas in which `n` is a parameter. This is why only internal sets occur in the logarithms.

Several ideas come from the literature. S. Shelah, *Models of PA: when two elements are necessarily
order automorphic*, Math. Log. Q. 61 (2015), 399–417, studies how much the order of a model of `PA`
determines the model, and uses the lexicographic products of part (I) in the same way (Observation
2.8). For part (III), the idea to measure sets by the logarithms of their cardinalities, and to keep
the set of candidates for a generator larger, in this sense, than the set of candidates for its
image, is taken from the proof of Main Claim 4.5 there. Elementary extensions that are generated by
elements indexed by the branches of a tree, and that are constructed from definable sets of tuples
of large relative size, appear in J. B. Paris and G. Mills, *Closure properties of countable
non-standard integers*, Fund. Math. 103 (1979), 205–215, proof of Theorem 2.

The proof is divided into the following files.

* `Formalized.P0092.Basic` and `Formalized.P0092.Main.Defs`: the definitions.
* `Formalized.P0092.LogOrder`: part (I).
* `Formalized.P0092.Overspill` and `Formalized.P0092.Theory`: part (II).
* `Formalized.P0092.Thick`, `Formalized.P0092.Stage`, `Formalized.P0092.Finite`,
  `Formalized.P0092.Split` and `Formalized.P0092.Step`: the finite combinatorics for part (III).
* `Formalized.P0092.TowerDef`, `Formalized.P0092.ModelDefs` and `Formalized.P0092.Model`: the
  properties of the tree, the generators, and the elements that they generate.
* `Formalized.P0092.BranchSpace`, `Formalized.P0092.Choice` and `Formalized.P0092.Branches`: the
  choice of the branches.
* `Formalized.P0092.Main.Internal`, `Formalized.P0092.Main.Tuples` and
  `Formalized.P0092.Main.Search`: relations and functions that are defined in almost all models
  `K n` by a formula with the parameter `n`.
* `Formalized.P0092.Main.Candidate`, `Formalized.P0092.Main.IntSplit`,
  `Formalized.P0092.Main.IntStep` and `Formalized.P0092.Main.Tower`: the construction of the tree by
  such relations and functions.
* `Formalized.P0092.Main.Formulas`, `Formalized.P0092.Main.Hull`, `Formalized.P0092.Main.Logs` and
  `Formalized.P0092.Main.Model`: the model, and the end of part (III).
* `Formalized.P0092.Main.Arith` and `Formalized.P0092.Main.Sequence`: part (IV).
* `Formalized.P0092.Assembly`: the results on classes of order types follow from the four parts.

The proof follows the paper *A model of Peano arithmetic that is not order isomorphic to any model
of true arithmetic*. The main theorem `P0092.main` is Theorem 1.2 there, and `P0092.true_arithmetic`
gives Corollary 8.5 for `T = Th(ℕ)`. There are the following differences.

* In the paper, the order of `M` determines the standard system of `M`, and the two theories are
  distinguished by the fact that the standard system of every nonstandard model of true arithmetic
  contains all arithmetical sets. Here standard systems do not occur, and only the logarithms are
  compared. For part (I), the paper uses a lemma on linear orders (Lemma 2.1): if the lexicographic
  square of `I` does not embed in `I`, then no lexicographic power of `I` embeds in a power with a
  smaller exponent. Here an embedding of `[0, V)` in `[0, U)` is iterated instead
  (`P0092.logLE_of_intervalEmb`). For Corollary 8.5, the paper quotes a theorem of Mostowski on
  independent formulas (Fact 8.4) in place of the last statement of part (II).
* The paper begins with a countable nonstandard model `P` of `T` whose standard system does not
  contain all arithmetical sets. It constructs `M` as an elementary extension of `P` with the same
  standard system, by a compactness argument, and the finite combinatorics takes place in `P`. Here
  the models `K n` take the place of `P`. The model `M` is an elementary substructure of their
  ultraproduct, and `B` is the class of the sequence `0, 1, 2, …`. The generators are defined
  directly, as the classes of sequences of natural numbers. The condition that all sets are defined
  by formulas takes the place of the condition on the standard system. It is satisfied by a search:
  in a finite list of candidates, the one with the largest set of tuples is chosen
  (`P0092.Main.exists_best`).
* The construction of the tree is simpler. At every node, the candidates for the generators form an
  interval, and so `G` is needed only at the endpoints of these intervals. In the proof of the
  splitting lemma (`P0092.exists_split`), inversions are removed by one threshold for the values,
  and not by deleting the elements with the largest and the smallest values. There is no separate
  step that divides every node into two, because the other steps already do this.
* Propositions 1.3 and 1.4 of the paper are statements on standard systems, and they are not
  formalized. The paper also shows that every cardinality `κ ≥ 2 ^ ℵ₀` is possible in the main
  theorem (Corollary 8.3), and it proves Corollary 8.5 for every consistent theory `T ⊇ PA`. This is
  not formalized either.
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language FirstOrder.Arithmetic Cardinal

universe u

namespace P0092

/-! ### The main theorem -/

/-- **The main theorem.** Every consistent arithmetical theory `T ⊇ PA` has a nonstandard model `M`
of cardinality `2 ^ ℵ₀` whose order is not isomorphic to the order of any model of true
arithmetic. -/
theorem main {T : Lₐ.Theory} (hPA : peanoTheory ⊆ T) (hT : T.IsSatisfiable)
    (hA : Arithmetical T) :
    ∃ (M : Type) (_ : Lₐ.Structure M), M ⊨ T ∧ Nonstandard M ∧ #M = 𝔠 ∧
      ∀ (N : Type u) [Lₐ.Structure N], N ⊨ Lₐ.completeTheory ℕ → ¬ SameOrder M N := by
  obtain ⟨D, δ, hδ, U, K, str, hKT, hKP, hU, hχ⟩ := Main.exists_models hPA hT hA
  let _ : Main.Models := { ultrafilter := U, le_atTop := hU, K := K, str := str, peano := hKP }
  obtain ⟨M, _, _, B, hMT, hcard, hB, hemb, -, hlog⟩ := Main.exists_model_of_models
  have hlog : ¬ ∃ y ≤ B, IsLog B y (patternReal D) := fun h => by
    obtain ⟨R, ⟨φ, hφ⟩, hR⟩ := hlog D h
    obtain ⟨m, hm⟩ := hχ φ
    obtain ⟨n, h₁, h₂, h₃⟩ := (hφ.and (hm.and (hR m))).exists
    have h₄ := ((h₁ m).symm.trans h₂).symm.trans h₃
    cases hD : D m <;> simp [hD] at h₄
  refine ⟨M, inferInstance, hMT T hKT, nonstandard_iff.2 ⟨B, hB⟩, hcard, fun N _ hN hMN => ?_⟩
  have : N ⊨ peanoTheory := hN.mono peanoTheory_subset_completeTheory
  obtain ⟨e⟩ := sameOrder_iff.1 hMN
  -- in `N`, the pattern `D` is defined by `δ`, because `N` satisfies the true sentences
  have hD : ∀ m : ℕ, δ.Realize Empty.elim ![(m : N)] ↔ D m = true := fun m => by
    have h : N ⊨ patternSentence δ D m := Theory.realize_sentence_of_mem (Lₐ.completeTheory ℕ)
      (mem_completeTheory.2 (realize_patternSentence.2
        ((realize_substNumeral_nat_iff δ m).trans (hδ m))))
    exact (realize_substNumeral_iff δ m).symm.trans
      (realize_patternSentence.1 h)
  exact hlog (exists_isLog_of_orderIso hB hemb (fun C hC => exists_isLog_patternReal hD hC) e)

/-- **The main theorem for Peano arithmetic.** There is a nonstandard model `M` of Peano arithmetic
of cardinality `2 ^ ℵ₀` whose order is not isomorphic to the order of any model of true
arithmetic. -/
theorem main_peano :
    ∃ (M : Type) (_ : Lₐ.Structure M), M ⊨ peanoTheory ∧ Nonstandard M ∧ #M = 𝔠 ∧
      ∀ (N : Type u) [Lₐ.Structure N], N ⊨ Lₐ.completeTheory ℕ → ¬ SameOrder M N :=
  main subset_rfl (Theory.Model.isSatisfiable ℕ) arithmetical_peanoTheory

/-- For every consistent arithmetical theory `T ⊇ PA`, some nonstandard model of `T` has an order
type that is not the order type of a model of true arithmetic. -/
theorem not_orderTypes_subset {T : Lₐ.Theory} (hPA : peanoTheory ⊆ T) (hT : T.IsSatisfiable)
    (hA : Arithmetical T) : ¬ orderTypes.{u} T ⊆ orderTypes.{u} (Lₐ.completeTheory ℕ) := by
  obtain ⟨M, _, hM, hMn, -, h⟩ := main.{u} hPA hT hA
  have : M ⊨ peanoTheory := hM.mono hPA
  intro hsub
  obtain ⟨N, _, hN, -, hNM⟩ := type_mem_orderTypes_iff.1 (hsub (type_mem_orderTypes hM hMn
    (hasOrder_iff.2 ⟨ULift.orderIso.{u}.symm⟩)))
  have : N ⊨ peanoTheory := hN.mono peanoTheory_subset_completeTheory
  obtain ⟨e⟩ := hasOrder_iff.1 hNM
  exact h N hN (sameOrder_iff.2 ⟨(e.trans ULift.orderIso).symm⟩)

/-! ### The question, and complete theories -/

/-- **A new order.** There are a complete theory `T' ⊇ PA` and a linear order `α` such that `α` is
the order of a nonstandard model of true arithmetic, but not the order of any model of `T'`. -/
theorem true_arithmetic :
    ∃ (T' : Lₐ.Theory) (α : Type) (_ : LinearOrder α), peanoTheory ⊆ T' ∧ T'.IsComplete ∧
      (∃ (M : Type) (_ : Lₐ.Structure M),
        M ⊨ Lₐ.completeTheory ℕ ∧ Nonstandard M ∧ HasOrder M α) ∧
      ∀ (N : Type u) [Lₐ.Structure N], N ⊨ T' → ¬ HasOrder N α :=
  true_arithmetic_of exists_theory_realizing exists_model

/-- **Complete theories.** There is a complete theory `T' ⊇ PA` such that the class `𝒪_T` is not
contained in `𝒪_{T'}`, for every theory `T` that is true in `ℕ`. For example, `T` can be true
arithmetic, which is also complete, or Peano arithmetic. -/
theorem complete_theories : ∃ T' : Lₐ.Theory, peanoTheory ⊆ T' ∧ T'.IsComplete ∧
    ∀ T ⊆ Lₐ.completeTheory ℕ, ¬ orderTypes.{u} T ⊆ orderTypes.{u} T' :=
  complete_theories_of exists_theory_realizing exists_model

/-- **The question with true arithmetic.** There is a consistent theory `T ⊇ PA` such that the class
`𝒪_T` of the order types of the nonstandard models of `T` is different from the class for true
arithmetic. -/
theorem question_friedman : ∃ T : Lₐ.Theory, peanoTheory ⊆ T ∧ T.IsSatisfiable ∧
    orderTypes.{u} T ≠ orderTypes.{u} (Lₐ.completeTheory ℕ) := by
  obtain ⟨T, hT, hc, h⟩ := complete_theories.{u}
  exact ⟨T, hT, hc.1, fun h' => h _ subset_rfl h'.superset⟩

/-- **The answer to the question.** There are consistent theories `T, T' ⊇ PA` such that the class
`𝒪_T` of the order types of the nonstandard models of `T` is different from the class `𝒪_{T'}`. The
models are taken from an arbitrary universe `u`. -/
theorem question : ∃ T T' : Lₐ.Theory, peanoTheory ⊆ T ∧ T.IsSatisfiable ∧
    peanoTheory ⊆ T' ∧ T'.IsSatisfiable ∧ orderTypes.{u} T ≠ orderTypes.{u} T' :=
  question_of exists_theory_realizing exists_model

end P0092
