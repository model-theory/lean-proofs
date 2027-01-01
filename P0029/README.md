# Recursively saturated models of Peano arithmetic without full satisfaction classes

This folder contains a proof in [Lean 4](https://lean-lang.org/) of a theorem of the paper

> S. T. Smith, *Nonstandard definability*, [Ann. Pure Appl. Logic 42 (1989)](https://doi.org/10.1016/0168-0072(89)90064-X), 21–43.

It says that there is an uncountable recursively saturated model of Peano arithmetic that has no full satisfaction class.

**The theorem is due to S. T. Smith, and it answers a question of H. Kotlarski, S. Krajewski and A. H. Lachlan.** It follows from Theorem 2.10 of the paper and from theorems of M. Kaufmann and of S. Shelah. Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The theorem in Lean is the answer to the question. The first half of the proof follows a paper of R. Kossak and B. Wcisło. The second half was written for these files**, and it does not use the theorems of Kaufmann and Shelah. Both are described [below](#the-proof-in-lean).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $`M`$ be a model of Peano arithmetic, PA. Formulas can be coded by numbers, and the definition of the codes makes sense in $`M`$, too. So $`M`$ has its own formulas and sentences. If $`M`$ is nonstandard, then some of them have nonstandard length. A *full satisfaction class* on $`M`$ is a set $`S`$ of sentences in the sense of $`M`$, with names for the elements of $`M`$, that satisfies Tarski's conditions for truth for all these sentences:

* a sentence $`a = b`$, $`a + b = c`$ or $`a \cdot b = c`$ belongs to $`S`$ if and only if it is true in $`M`$;
* $`\neg \varphi`$ belongs to $`S`$ if and only if $`\varphi`$ does not;
* $`\varphi \vee \psi`$ belongs to $`S`$ if and only if $`\varphi`$ or $`\psi`$ does;
* $`\exists x\, \varphi(x)`$ belongs to $`S`$ if and only if $`\varphi(a)`$ does for some element $`a`$ of $`M`$.

Induction for formulas that mention $`S`$ is not required.

The model $`M`$ is *recursively saturated* if the following holds for every recursive set of formulas in one variable with finitely many parameters from $`M`$: if every finite part of the set is satisfied by an element of $`M`$, then one element of $`M`$ satisfies all formulas in it. Every nonstandard model with a full satisfaction class is recursively saturated, by a theorem of A. H. Lachlan, *Full satisfaction classes and recursive saturation* ([Canad. Math. Bull. 24 (1981)](https://doi.org/10.4153/CMB-1981-046-0), 295–297). Is the converse true? H. Kotlarski, S. Krajewski and A. H. Lachlan, *Construction of satisfaction classes for nonstandard models* ([Canad. Math. Bull. 24 (1981)](https://doi.org/10.4153/CMB-1981-045-3), 283–293), proved it for countable models. On page 284 they ask whether there is an uncountable recursively saturated model that has no full satisfaction class.

* **The answer** is yes. Some recursively saturated model of PA with $`\aleph_1`$ elements has no full satisfaction class.
* **End extensions.** Every countable recursively saturated model of PA has an elementary end extension of this kind. Moreover, every element of the extension has only countably many predecessors.
* **The countable case.** Every countable recursively saturated model of PA has a full satisfaction class. This is the theorem of Kotlarski, Krajewski and Lachlan for countable models. It also shows that the definition of full satisfaction classes in Lean is not contradictory.
* **Smith's theorem.** Every model of PA with a full satisfaction class has an *undefinable class*. This is a set $`X`$ of elements that is not definable with parameters, although the set $`\{x \in X : x < b\}`$ is definable with parameters for every element $`b`$.

| In the sources | In Lean, in `Challenge.lean` |
|---|---|
| PA and its models (L. Galeotti and B. Löwe, [*Order types of models of fragments of Peano arithmetic*](https://doi.org/10.1017/bsl.2021.48), Section 2.1) | `PA.lang`, `PA.Model` |
| recursive sets of formulas, recursively saturated models | `PA.termCode`, `PA.code`, `PA.IsRecursivelySaturated` |
| formulas in the sense of $`M`$ | `PA.pair`, `PA.Syntax.var`, `PA.Syntax.name`, `PA.Syntax.eq`, `PA.Syntax.add`, `PA.Syntax.mul`, `PA.Syntax.neg`, `PA.Syntax.or`, `PA.Syntax.ex`, `PA.IsTerm`, `PA.ContainsFormulas`, `PA.IsFormula` |
| $`\varphi(a)`$, sentences in the sense of $`M`$ | `PA.substTerm`, `PA.IsSubstitution`, `PA.IsSentence` |
| full satisfaction classes (Kotlarski, Krajewski and Lachlan, page 283) | `PA.IsFullSatisfactionClass` |
| **the question of Kotlarski, Krajewski and Lachlan, page 284** | **`P0029.exists_model_without_satisfactionClass`**, **`P0029.exists_endExtension_without_satisfactionClass`** |
| the theorem of Kotlarski, Krajewski and Lachlan, for countable models | `P0029.exists_satisfactionClass_of_countable` |
| **Theorem 2.10 of Smith** | **`P0029.exists_undefinable_class_of_satisfactionClass`** |

In Lean the formulas in the sense of $`M`$ are elements of $`M`$. An element is a formula if it belongs to all definable sets that contain the atomic formulas and are closed under the rules for the formation of formulas. By induction in $`M`$ this is the same as the arithmetical definition of formulas, applied in $`M`$. As in the paper of Kotlarski, Krajewski and Lachlan, the language has no function symbols, and the logical symbols are $`\neg`$, $`\vee`$ and $`\exists`$.

## The proof in Lean

The main file is [`Formalized/P0029.lean`](../Formalized/P0029.lean). The names below are files in `Formalized/P0029`.

We say that $`w`$ *exceeds* $`u`$ if $`w`$ is larger than every element of $`M`$ that is definable from $`u`$. A *fast class* is a set $`X`$ of pairs $`\langle u, w \rangle`$ of elements of $`M`$ with three properties. Every bounded part of $`X`$ is definable with parameters. For every $`u`$ there is a pair $`\langle u, w \rangle`$ in $`X`$. And for all these pairs $`w`$ exceeds $`u`$. A fast class is not definable: if it could be defined with a parameter $`p`$, then the least $`w`$ with $`\langle p, w \rangle \in X`$ would be definable from $`p`$, and it would exceed $`p`$. So the theorems follow from two facts: a nonstandard model with a full satisfaction class has a fast class, and some uncountable recursively saturated models have no fast class.

* **From a satisfaction class to a fast class** (`FastClass`). This part follows R. Kossak and B. Wcisło, *Disjunctions with stopping conditions*, Bull. Symb. Log. 27 (2021), [arXiv:1810.07437v2](https://arxiv.org/abs/1810.07437v2), Sections 3 to 5; the results of these sections are due to Wcisło. The idea goes back to Lachlan, and Smith used it, too. Let $`S`$ be a full satisfaction class on a nonstandard model $`M`$. A formula $`\gamma(x)`$ in the sense of $`M`$ defines the set of all $`a`$ such that $`\gamma(a)`$ belongs to $`S`$. There is a sequence of conditions, one for every natural number $`i`$, such that this set is a fast class if all of them are true, and each condition can be expressed by a sentence in the sense of $`M`$. Let $`r(\gamma)`$ be the first number whose condition is false. In $`M`$ one can define a function $`\gamma \mapsto \gamma'`$ such that the condition with the number $`r(\gamma)`$ and all earlier ones are true for $`\gamma'`$. The formula $`\gamma'`$ is a long disjunction, which says: look for the first condition that is false for $`\gamma`$, and then take a formula for which this condition and all earlier ones are true. Now one begins with any formula $`\gamma_0`$ and takes $`\gamma_{j+1} = \gamma_j'`$. If none of these formulas defined a fast class, then $`r(\gamma_e) > r(\gamma_{e-1}) > r(\gamma_{e-2}) > \dots`$ would be an infinite descending sequence of natural numbers, for every nonstandard $`e`$.
* **Syntax in the model** (`Syntax`, `Evaluate`). The construction needs a definable function for the substitution, formulas that are built by recursion in $`M`$, and the theorem that $`S`$ contains exactly the true ones among the sentences of standard length.
* **A good cut** (`GoodCut`). Let $`M`$ be a countable recursively saturated model. Then $`M`$ has a proper initial segment $`C`$ that is an elementary submodel isomorphic to $`M`$, such that no element of $`M`$ codes a fast class of $`C`$. To find it, one constructs elements $`a_0 < a_1 < \dots`$ and $`b_0 \ge b_1 \ge \dots`$ such that every $`b_n`$ is larger than every $`a_m`$, and $`a_{n+1}`$ and $`b_n`$ exceed $`a_n`$. The set $`C`$ consists of all elements that are at most $`a_n`$ for some $`n`$. In the step with the number $`n`$ one considers the $`n`$-th element $`s`$ of $`M`$ and the least $`w`$ such that $`\langle a_n, w \rangle`$ belongs to the set that is coded by $`s`$. If $`w`$ exceeds $`a_n`$, then one takes $`b_{n+1} \le w`$. So $`w`$ does not belong to $`C`$, and $`a_n`$ has no partner in $`C`$. If $`w`$ does not exceed $`a_n`$, then $`s`$ does not code a fast class of $`C`$ in any case.
* **A chain of length $`\omega_1`$** (`Chain`, `Model`). The model $`M`$ is a proper end extension of $`C`$, and $`C`$ is isomorphic to $`M`$. This extension is repeated along $`\omega_1`$. At limit steps one uses that the union of a countable chain of copies of $`M`$ is again a copy of $`M`$. The union $`N`$ of the whole chain is recursively saturated and has $`\aleph_1`$ elements. Suppose that $`X`$ is a fast class of $`N`$, and choose for every $`u`$ an element $`w`$ with $`\langle u, w \rangle \in X`$. At some step of the chain the copy of $`C`$ is closed under this function. A bounded part of $`X`$ contains all pairs in $`X`$ of elements of this copy. It is coded by an element of $`N`$, and this element belongs to the copy of $`M`$ of the same step. So an element of $`M`$ codes a fast class of $`C`$, a contradiction. The construction of the chain is the one in the proof of Vaught's two-cardinal theorem.
* **Countable models** (`Countable`). This is the method of A. Enayat and A. Visser, *New constructions of satisfaction classes*, in: Unifying the Philosophy of Truth, Springer, 2015, 321–335. One satisfies Tarski's conditions for finitely many shapes of sentences at a time. By compactness some model with the same theory as $`M`$ has a full satisfaction class. Then $`M`$ has one, too, because countable recursively saturated structures are resplendent (J. Barwise and J. Schlipf, *An introduction to recursively saturated and resplendent models*, J. Symb. Log. 41 (1976), 531–536). Both steps are theorems of the library, in `Formalized/P0026`.
* **The definitions** (`Transfer`, `Sanity`). In the library the models of PA and recursive saturation are those of the projects Foundation and AlphaCentauri. The files in `Formalized/Common/PeanoMathlib` and `Transfer` prove that the definitions in `Challenge.lean` agree with them. In the standard model Smith's theorem is true because there are only countably many definable sets. `Sanity` contains tests of the definitions.

### Where the proof leaves the sources

In the sources the two halves of the proof are theorems on undefinable classes: every model with a full satisfaction class has one (Smith), and some uncountable recursively saturated models have none. The latter is a theorem of M. Kaufmann, *A rather classless model* ([Proc. Amer. Math. Soc. 62 (1977)](https://doi.org/10.1090/s0002-9939-1977-0476498-7), 330–333), with Jensen's principle $`\Diamond`$ as a hypothesis, and of S. Shelah, *Models with second order properties. II. Trees with no undefined branches* ([Ann. Math. Logic 14 (1978)](https://doi.org/10.1016/0003-4843(78)90009-8), 73–87), Theorem 6, without this hypothesis.

In Lean fast classes take the place of undefinable classes. So the second half shows less: nothing is said about other undefinable classes of the model $`N`$. Neither $`\Diamond`$ nor the theorem of Shelah is used.

Not formalized: the theorems of Kaufmann and Shelah; Lachlan's theorem that nonstandard models with full satisfaction classes are recursively saturated; the theorem of Kotlarski, Krajewski and Lachlan for uncountable resplendent models; and the addition to Smith's theorem that the undefinable class can be defined from the satisfaction class.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [Foundation](https://github.com/FormalizedFormalLogic/Foundation) (Peano arithmetic, coding of finite sequences, Gödel numbers) and [TauCeti](https://github.com/TauCetiProject/TauCeti) (saturated structures). Some files in `Formalized/Vendor` are copied from [AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri). All these projects are under the Apache License 2.0.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the sources say was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
