# Disjunctive correctness for sentences without closed terms

**Can a full truth class recognize true disjunctions of nonstandard length?** In the language with addition and multiplication as functions, correctness for sentences without closed terms already forces the model to satisfy the consistency sentence for Peano arithmetic. Some countable recursively saturated models fail this test. In the relational language every countable recursively saturated model has a full truth class correct for disjunctions involving only finitely many distinct names.

This [Lean 4](https://lean-lang.org/) formalization proves the numeral-clause results described below from

> [*Disjunctive correctness for sentences without closed terms implies the consistency of Peano arithmetic*](https://model-theory.github.io/papers/P0026/), version 3 of 1 January 2027, Theorems 1.2 and 1.3, the existence assertion of Theorem 1.4, and parts of Sections 3–5.

A. Enayat asked the two questions in [*Satisfaction classes with approximate disjunctive correctness*](https://arxiv.org/abs/2308.07463v3), Question 3.7. The relational version of the first question is Question 4.5 in [*Curious satisfaction classes*](https://arxiv.org/abs/2308.07463v1).

## Reading the statements

[Challenge.lean](Challenge.lean) gives all definitions beyond [Mathlib](https://github.com/leanprover-community/mathlib4). The thirteen results are at the end. [Solution.lean](Solution.lean) proves them. [comparator.json](comparator.json) names the statements to compare with Lean's `lake comparator`.

A model $M$ of Peano arithmetic (PA) can regard a nonstandard number as the code of a sentence. A **full truth class** $T$ obeys the clauses for truth on all the sentences of $M$. For example, an existential sentence belongs to $T$ exactly when the instance obtained by substituting the numeral of some element belongs to $T$. This is the **numeral clause**. The truth class need not itself be definable in $M$.

A sentence is **frugal** if it contains no closed term. In our functional language that means neither constant symbol occurs. There are three readings of the first question in this language.

1. Require disjunctive correctness on instances of formulas with finitely many free variables.
2. Use only frugal formulas as templates for the instances.
3. Require it on sentences containing only finitely many distinct closed terms.

In all three, finiteness is judged from outside $M$. The first two give all sentences. For example, replace every occurrence of the constants $0$ and $1$ by two fresh variables. This gives a frugal formula whose instance by $0$ and $1$ is the original sentence. The third reading still includes every frugal sentence.

| Result or check | In `Challenge.lean` |
|---|---|
| Both kinds of internal syntax exist and the choices preserve the relevant notions | `P0026.syntax_exists`, `P0026.syntax_invariant` |
| Lemma 5.1, with the two-variable substitution above | `P0026.readings` |
| Theorem 1.2, using only the outward implication for left-associated disjunctions | `P0026.consistency` |
| Consequence for any set containing the frugal sentences | `P0026.consistency_of_dc` |
| Corollary 5.3, existence of a counterexample and failure of the correctness conditions | `P0026.counterexample` |
| Theorem 1.3, undefinability even with parameters | `P0026.undefinability` |
| Corollary 3.2, obstruction to extension to a full truth class | `P0026.no_extension_definable` |
| Construction 5.4 and Corollary 5.5, existence of diagram data and failure of extension | `P0026.diagram_exists`, `P0026.no_extension_generated` |
| Corollary 5.6, obstruction for other constructions when consistency fails | `P0026.no_extension_inconsistent` |
| Theorem 1.4, existence of a disjunctively correct truth class with constants | `P0026.relational` |
| Uniqueness of full truth on the standard natural numbers | `P0026.standard_truth` |

## How the proof works

Standard formulas define recursive types, induction and definability with parameters. The internal codes use a pairing operation computed in $M$. The graphs of the syntax operations must be definable and satisfy their recursion equations. Induction for definable predicates then determines the operations even on nonstandard terms and formulas. The proof constructs such operations in every model of PA.

The condition `dc` uses a tree of disjunctions coded in $M$. A root belongs to $T$ if and only if at least one leaf belongs to $T$. The set of leaves forgets repetitions and order. The condition `leftOut` uses two coded lists to express just one implication. If the left-associated disjunction belongs to $T$, some disjunct belongs to $T$.

* A frugal companion of a sentence replaces both constants by variables and quantifies over the two values, characterized without constants. Truth of the companion is equivalent to truth of the original sentence. A diagonal argument then rules out definability of the frugal part of $T$.
* Apply the sequential induction argument of C. Cieśliński, M. Łełyk and B. Wcisło to frugal companions. At stage $i$ append a negated sentence on the right of the disjunction built so far. The left-associated outward implication suffices for this step. The resulting induction principle yields truth predicates up to arbitrary internal complexity, following B. Wcisło and M. Łełyk. A predicate of sufficiently high complexity would certify every line of an internal proof of a contradiction. This gives consistency.
* Every partial class in Enayat's construction contains the frugal sentences accepted by a definable diagram deciding each frugal sentence. An extension would agree with this diagram on all frugal sentences, contradicting undefinability.
* In the relational language the proof uses a definable diagram, extension of partial satisfaction classes by the method of A. Enayat and A. Visser, and resplendence of countable recursively saturated models. Fact 6.3 of the paper credits J. Barwise and J. Schlipf and also J.-P. Ressayre, citing [F. Engström](https://arxiv.org/abs/math/0209408v1), Theorem 2.7.

The argument uses [Foundation](https://github.com/FormalizedFormalLogic/Foundation) and the files from [AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri) in the library. The proof in `Formalized/P0026` has both directions of correctness as a hypothesis for the consistency theorem. The left-associated argument in [Solution.lean](Solution.lean) supplies the more precise statement with just the outward implication.

## Scope and differences from the paper

* The functional language uses $0,1,+,\cdot,=,<$ and negation normal form. The paper uses $0,S,+,\cdot,=$. In the relational language the nonlogical symbols are the two graphs and names for elements. The PA structure and recursive saturation in both cases are given in the functional language.
* The formalization uses full truth classes with the numeral clause. The alternative term clause, the generalizations to partial domains, bounded induction for the expanded language and the existence of unrestricted full classes on every countable recursively saturated model in the functional language are outside the statements. The relational result concerns existence of a full class with the stated correctness property. It leaves out the additional extension assertion in Theorem 1.4.
* The two families of instances in Lemma 5.1 use a standard finite list of placeholders. The negative result also applies directly to the library's presentation by arbitrarily named free variables, since both of its families of instances contain all frugal sentences.
* In the Lean version of Construction 5.4, the diagram names the images of elements by constants. The paper uses the numerals of the target model. A successful presentation of a sentence as a substitution instance suffices for inclusion. This matters when a sentence has several presentations, as in Remark 5.7. The obstruction `P0026.no_extension_definable` also works when a presentation is fixed, provided the frugal decisions are retained.
* The internal proof system is Foundation's one-sided sequent calculus. The statement characterizes consistency by a definable collection of sequents closed under its ten rules and omitting the singleton falsehood sequent. The proof identifies this with the absence of a coded proof of falsehood in the model.

## Earlier results and review

For the numeral clause and correctness on **all** sentences the negative result follows from [A. Enayat and F. Pakhomov](https://arxiv.org/abs/1805.09890v1), Theorem 1 and footnote 3, and [B. Wcisło and M. Łełyk](https://arxiv.org/abs/1712.00470v1), Theorem 13. [C. Cieśliński, M. Łełyk and B. Wcisło](https://arxiv.org/abs/2108.13718v1), Theorem 8 and Corollary 18, give sequential induction and the one-direction result. Section 1 of the paper above discusses how their methods give the numeral-clause consistency implication for frugal sentences. [A. Abdul-Quader and M. Łełyk](https://arxiv.org/abs/2303.18069v1), Proposition 43, sketch a local result with further assumptions. The existence theorem of [H. Kotlarski, S. Krajewski and A. H. Lachlan](https://doi.org/10.4153/CMB-1981-045-3) concerns full satisfaction classes in a relational presentation.

AI agents wrote the formal proof, the statement file and this text. A separate agent reviewed the statements and tested their application to the original definitions in the library. No human expert has checked the formalization. [formalization.yaml](formalization.yaml) gives the sources and the scope of the comparison.
