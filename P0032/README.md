# The small index property for recursively saturated models of Peano arithmetic

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.2, of the paper

> *The small index property for recursively saturated models of Peano arithmetic*, version 5 of 1 January 2027, <https://model-theory.github.io/papers/P0032/>.

**The statements in Lean are those of the paper, and the proof is the one of the paper.** Some steps have another form; they are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the three theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $M$ be a countable structure. Its automorphism group $\mathrm{Aut}(M)$ carries the topology of pointwise convergence. A subgroup is open if and only if it contains all automorphisms that fix every element of some finite subset of $M$, and every open subgroup has countable index. The structure $M$ has the *small index property* if, conversely, every subgroup of index less than $2^{\aleph_0}$ is open. Then the abstract group determines its topology.

A model $M$ of Peano arithmetic, PA, is *recursively saturated* if the following holds for every recursive set of formulas in one variable with finitely many parameters from $M$: if every finite part of the set is satisfied by an element of $M$, then one element of $M$ satisfies all formulas in it. R. Kaye, R. Kossak and H. Kotlarski, *Automorphisms of recursively saturated models of arithmetic*, Ann. Pure Appl. Logic 55 (1991), 67–99, [doi:10.1016/0168-0072(91)90098-7](https://doi.org/10.1016/0168-0072(91)90098-7), ask on page 84: *If* $M \models PA$ *is countable and recursively saturated, does it have the small index property?* D. Lascar proved in 1994 that countable models have it if they are *arithmetically saturated*, which is a stronger condition. R. Kossak and J. H. Schmerl, *Arithmetically saturated models of arithmetic*, Notre Dame J. Formal Logic 36 (1995), 531–546, [doi:10.1305/ndjfl/1040136914](https://doi.org/10.1305/ndjfl/1040136914), write on page 532: *It is an interesting open problem whether recursively saturated models of PA that are not arithmetically saturated have the small index property.* They add that one of their results seems to suggest that they might not. In their article the property is stated for subgroups of countable index. The theorems here are about all subgroups of index less than $2^{\aleph_0}$. This is the same under the continuum hypothesis, and it says more without it.

The answer is yes, for all countable recursively saturated models. The continuum hypothesis is not used.

* **Theorem 1.2.** Let $M$ be a countable recursively saturated model of PA, and let $H$ be a subgroup of $\mathrm{Aut}(M)$ of index less than $2^{\aleph_0}$. Then there is a finite subset $A$ of $M$ such that $H$ contains all automorphisms of $M$ that fix every element of $A$.
* **Theorem 1.2 in the language of topology.** Under the same hypotheses, $H$ is open in the topology of pointwise convergence.
* **A check of the hypotheses.** For every model $K$ of PA there is a countable recursively saturated model $M$ that satisfies the same sentences. Moreover, for every finite subset $A$ of $M$ some automorphism other than the identity fixes every element of $A$. So the trivial subgroup is not open. (Some countable recursively saturated models of every completion of PA are not arithmetically saturated, by two remarks on page 533 of the article of Kossak and Schmerl. This is not proved here.)

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| PA and its models | `PA.lang`, `PA.Model` |
| recursive sets of formulas, recursively saturated models (Section 1) | `PA.termCode`, `PA.code`, `PA.IsRecursivelySaturated` |
| $\mathrm{Aut}(M)$ | the group of the bijections that preserve $+$ and $\cdot$, from Mathlib |
| the topology of pointwise convergence (Section 1) | `P0032.pointwiseConvergence` |
| **Question 1.1** and **Theorem 1.2** | **`P0032.exists_finset_forall_mem`**, **`P0032.smallIndexProperty`** |
| (used without comment) | `P0032.exists_countable_model` |

### This entry and P0031

The theorems here are about the group of one model and its topology. They do not say how much of the model the group determines. The entry [P0031](../P0031/README.md) proves that it determines the model: if the automorphism groups of two countable recursively saturated models of PA are isomorphic as abstract groups, then the models are isomorphic. The proof there uses the small index property in its first step. The proof here does not use P0031.

## The proof in Lean

The main file is [`Formalized/P0032.lean`](../Formalized/P0032.lean). It begins with a description of the proof. The names below are files in `Formalized/P0032`, if no other folder is named. Let $G = \mathrm{Aut}(M)$, let $G_a$ be the group of all automorphisms that fix the element $a$, and let $T$ be the group of all automorphisms that fix all elements up to some nonstandard element. Let $H$ be a subgroup of $G$ of index less than $2^{\aleph_0}$.

* **Cuts** (`GoodCut`, `CutTable`, `CutSentence`, `Closure`, `StandardCut`, `ExistsGoodCut`, `Uniform`, `Stabilizer`, `Colouring`, `ClosedPairs`, `StrongCut`). Below every nonstandard element there is a cut whose pointwise stabilizer has the small index property. This is proved with generic tuples of automorphisms, a method of W. Hodges, I. Hodkinson, D. Lascar and S. Shelah. The idea to use other cuts than $\mathbb N$ is that of S. Bahrami, who proved this property for the pointwise stabilizers of all strong cuts ([arXiv:2604.10282v1](https://arxiv.org/abs/2604.10282v1), Theorem A). Here it is proved for the cuts that are needed. The part that does not depend on arithmetic is in `Formalized/Common/WeakAmalgamation.lean`.
* **Reduction to germs** (`Segments`, `LocalIndex`). It follows that $H$ contains $T \cap G_a$ for some element $a$.
* **Actions on small sets** (`Heisenberg`). Let $G_a$ act on a set with fewer than $2^{\aleph_0}$ elements such that $T \cap G_a$ acts trivially. Suppose that an element $Z$ of $G_a$ is the commutator of two elements $p_\sigma$ and $q_\sigma$ for every infinite sequence $\sigma$ of zeros and ones, and that for $\sigma \ne \tau$ the commutator of $p_\sigma$ and $q_\tau$ belongs to $T$. Then $Z$ acts trivially, too, because there are more sequences than points.
* **Enough such automorphisms** (`Stage`, `OneAction`, `CodedAction`, `LimitType`, `Extension`, `Tower`, `Germs`). Every element of $G_a$ is a product of four factors, and each of them is such an automorphism $Z$ or the inverse of one. The automorphisms $Z$ are infinite products, which are constructed step by step. In each step two actions of a finite product of Heisenberg groups are extended, with iterated ultrapowers and with the theorem that countable recursively saturated models are resplendent (`Formalized/Common/IteratedUltrapower.lean`, `Formalized/Common/Resplendent.lean`).
* **The end** (`Main`). The group $G_a$ acts on the cosets of $H \cap G_a$ in $G_a$, and $T \cap G_a$ acts trivially. So $G_a$ acts trivially, and this means that it is contained in $H$.

In the library the models of PA and recursive saturation are those of the projects Foundation and AlphaCentauri. The files in `Formalized/Common/PeanoMathlib` prove that the definitions in `Challenge.lean` agree with them. The formulas of the two libraries are translated into each other, and the Gödel number of the translation is computable. These files also contain the proof of the third theorem.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Good cuts (Definition 7.1) | a truth predicate with induction (C1) and a property of sequences that contain solutions (C4). These are infinitely many first-order sentences | the consequences of (C1) that are used are listed one by one, and two properties take the place of (C4). All of them together are one sentence |
| Generic tuples (Section 7.5) | for the pointwise stabilizer of a good cut | a theorem on all Polish groups with weak amalgamation |
| Products of Heisenberg groups (Section 4, Proposition 6.1) | groups and homomorphisms | only automorphisms that satisfy some of the relations between the generators, and limits of such automorphisms |
| Iterated ultrapowers (Lemma 5.4) | a group with an invariant order acts | the index set is any linear order without a largest element, and all its automorphisms act |
| The extension step (Proposition 5.3) | two elements are found at the same time | they are found one after the other |

The library also contains Corollary 1.3, Theorem 1.4 and Corollary 1.5 of the paper. Not formalized: Remarks 3.3 and 4.2.

Not every file that is loaded is used in the proof. `Corollaries` and `Sanity` contain further theorems. Two files in `Formalized/P0028`, `Basic.lean` and `SimpleTypes.lean`, and fifteen of the copies in `Formalized/Vendor/AlphaCentauri` are loaded by files that the proof needs, but it does not use them.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [Foundation](https://github.com/FormalizedFormalLogic/Foundation) (Peano arithmetic, coding of finite sequences, Gödel numbers), [TauCeti](https://github.com/TauCetiProject/TauCeti) (the topology of permutation groups, Baire category, saturated ultraproducts) and [PaperLib](https://github.com/google-deepmind/formal-papers) (indiscernible sequences, partitions). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. The files in `Formalized/Vendor` are copied from [AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri) and from a later version of TauCeti. All these projects are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
