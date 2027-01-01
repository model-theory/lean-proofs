# Countable recursively saturated models of Peano arithmetic are determined by their automorphism groups

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.2, of the paper

> *Countable recursively saturated models of Peano arithmetic are determined by their automorphism groups*, version 3 of 1 January 2027, <https://model-theory.github.io/papers/P0031/>.

**The statements in Lean are those of the paper, and the proof is the one of the paper.** Some steps have another form; they are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the three theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A model $M$ of Peano arithmetic, PA, is *recursively saturated* if the following holds for every recursive set of formulas in one variable with finitely many parameters from $M$: if every finite part of the set is satisfied by an element of $M$, then one element of $M$ satisfies all formulas in it. Countable models with this property have many automorphisms.

H. Kotlarski, *On elementary cuts in recursively saturated models of Peano arithmetic*, Fund. Math. 120 (1984), 205–222, [doi:10.4064/fm-120-3-205-222](https://doi.org/10.4064/fm-120-3-205-222), Problem 5.1, asked whether the structure of the group $\mathrm{Aut}(M)$ depends on $M$. J. H. Schmerl, *Automorphism groups of countable arithmetically saturated models of Peano arithmetic*, J. Symb. Log. 80 (2015), 1411–1434, [arXiv:1311.0772v3](https://arxiv.org/abs/1311.0772v3), Question 7, asks: *Are there countable, recursively saturated models* $M$, $N$ *of PA such that* $M \not\cong N$ *and* $\mathrm{Aut}(M) \cong \mathrm{Aut}(N)$? Schmerl says that the analogous question for countable arithmetically saturated models is also open; these models are recursively saturated. R. Kaye proved in 1992 that two countable recursively saturated models $M$ and $N$ with the same theory are isomorphic if there is an isomorphism $j$ of their automorphism groups such that, for all $f$ and $g$, the structure $(M, f, g)$ is recursively saturated if and only if $(N, j(f), j(g))$ is (Proc. Lond. Math. Soc. 65 (1992), 225–244; Theorem 17 in the survey of Kotlarski, [doi:10.1305/ndjfl/1040136912](https://doi.org/10.1305/ndjfl/1040136912)). For two arithmetically saturated models with the same theory the answer was known: R. Kossak and J. H. Schmerl showed in 1995 that they are isomorphic if their automorphism groups are.

There were further partial answers; most of them are in the introduction of the paper of Schmerl. If exactly one of two countable recursively saturated models is arithmetically saturated, then their automorphism groups are not isomorphic (R. Kaye, R. Kossak and H. Kotlarski, [1991](https://doi.org/10.1016/0168-0072(91)90098-7), for topological groups, and D. Lascar, [1994](https://doi.org/10.1093/oso/9780198534686.003.0013)). By Kaye's theorem on closed normal subgroups ([1994](https://doi.org/10.1093/oso/9780198534686.003.0014)) the group also shows whether a countable arithmetically saturated model satisfies the same sentences as the standard model. E. S. Nurkhaidarov ([2006](https://doi.org/10.2178/jsl/1140641169)) found four completions of PA such that countable arithmetically saturated models of two different ones among them never have isomorphic automorphism groups. Schmerl proved that the Turing jumps of the theories of two countable arithmetically saturated models are Turing equivalent if the groups are isomorphic (Theorem 4 of the paper named above), and that the group determines the model for the countable arithmetically saturated models of an infinite set of Turing equivalent completions ([2018](https://doi.org/10.1215/00294527-2018-0009)). Nurkhaidarov ([2015](https://doi.org/10.1002/malq.201400008)) also found infinitely many countable recursively saturated models that are not arithmetically saturated and whose automorphism groups are pairwise not isomorphic as topological groups.

There are no models as in the question.

* **Theorem 1.2.** Let $M$ and $N$ be countable recursively saturated models of PA, and let $\alpha \colon \mathrm{Aut}(M) \to \mathrm{Aut}(N)$ be an isomorphism of abstract groups. Then there is exactly one isomorphism $r \colon M \to N$ such that $\alpha(g) = r \circ g \circ r^{-1}$ for all $g \in \mathrm{Aut}(M)$. Nothing is assumed about the theories of $M$ and $N$.
* **The answer to Question 1.1.** If $\mathrm{Aut}(M)$ and $\mathrm{Aut}(N)$ are isomorphic as abstract groups, then $M$ and $N$ are isomorphic.
* **A check of the hypotheses.** For every model $K$ of PA there is a countable recursively saturated model $M$ that satisfies the same sentences. Moreover, for every finite subset $A$ of $M$ some automorphism other than the identity fixes every element of $A$. So $\mathrm{Aut}(M)$ is infinite.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| PA and its models | `PA.lang`, `PA.Model` |
| recursively saturated models (Section 1) | `PA.termCode`, `PA.code`, `PA.IsRecursivelySaturated` |
| $\mathrm{Aut}(M)$ | the group of the bijections that preserve $+$ and $\cdot$, from Mathlib |
| **Theorem 1.2** | **`P0031.existsUnique_conj`** |
| **Question 1.1** | **`P0031.nonempty_ringEquiv`** |
| (used without comment) | `P0031.exists_countable_model` |

### This entry and P0032

The first step of the proof is the *small index property*: every subgroup of $\mathrm{Aut}(M)$ of index less than $2^{\aleph_0}$ is open in the topology of pointwise convergence. The entry [P0032](../P0032/README.md) has this theorem. Its proof is a part of the library and is checked here, too, so the theorems above do not depend on any assumption.

The two entries prove different things. The small index property is about the group of one model. It shows that every isomorphism from $\mathrm{Aut}(M)$ to $\mathrm{Aut}(N)$ is a homeomorphism. It does not show that such an isomorphism comes from an isomorphism of the models. This is proved here.

## The proof in Lean

The main file is [`Formalized/P0031.lean`](../Formalized/P0031.lean). It begins with a description of the proof. The names below are files in `Formalized/P0031`, if no other folder is named. Let $\alpha$ be an isomorphism between the abstract groups $\mathrm{Aut}(M)$ and $\mathrm{Aut}(N)$.

* **The topology** (`Order`, and the files in `Formalized/P0032`). By the small index property, $\alpha$ is a homeomorphism.
* **The order** (`Basic`, `Counting`, `Cuts`, `Kaye`, `OrderIso`, `Order`). Let $K$ be a closed normal subgroup of the stabilizer of an element $b$. By a theorem of R. Kaye there is a cut $J$, closed under exponentiation, such that $K$ consists of all automorphisms that fix $b$ and all elements of $J$. In this way the topological group determines the nonstandard elements up to a standard distance, together with their order. This gives a bijection $\Phi \colon M \to N$ that preserves the order and satisfies $\Phi(g(x)) = \alpha(g)(\Phi(x))$. In general $\Phi$ does not respect the addition.
* **Sequences that do not distinguish elements of the same type** (`Ramsey`, `Indifferent`). Let $c$ be an element of a model. With Ramsey's theorem one finds many increasing sequences $V$ such that the type of a pair $(u, V)$ with $u < c$ depends only on the type of $u$.
* **Images** (`Images`). Let $X$ be a coded set whose elements all have the same type. With two such sequences one shows that the image of $X$ under $\Phi$ is a coded set, too.
* **Counting** (`Arithmetic`). If $X$ has $k$ elements in the sense of $M$, then the number $r(k)$ of elements of its image in the sense of $N$ depends only on $k$. Disjoint unions show that $r$ respects the addition, and products show that it respects the multiplication. So $r$ is an isomorphism, and it is compatible with $\alpha$.
* **Uniqueness** (`Main`). Only the identity commutes with all automorphisms of $M$.

In the library the models of PA and recursive saturation are those of the projects Foundation and AlphaCentauri. The files in `Formalized/Common/PeanoMathlib` prove that the definitions in `Challenge.lean` agree with them. The formulas of the two libraries are translated into each other, and the Gödel number of the translation is computable. These files also contain the proof of the third theorem.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The small index property (Theorem 4.1) | cited from the companion paper | proved, in `Formalized/P0032` |
| Kaye's theorem (Theorem 5.1) | for models with finitely many constants | with one constant, which is one more variable in all formulas |
| Theorem 9.2 on the bijection $\Phi$ | for models with finitely many constants | for models without constants |
| Cuts (Section 6) | all cuts whose setwise stabilizers are open | for each nonstandard element only the two cuts next to it |
| Bounded definable sets | sets | their codes, which are elements of the model |
| Ramsey's theorem (Section 7) | sets with $d$ elements in the sense of $M$. The theorem for nonstandard exponents is quoted (Fact 7.1) | increasing sequences of length $d$. The theorem is proved |
| Corollary 7.7 (ii) | two sequences with suitable coincidences at the elements of a coded set | the same for any two increasing sequences of the same length |

The library also contains Corollary 1.3: every automorphism of the group $\mathrm{Aut}(M)$ is inner, and its centre is trivial. Not formalized: Section 10 on isomorphisms between open subgroups, on saturated models of cardinality $\aleph_1$ and on the lattice of elementary submodels; Example 6.2 and Remark 9.3; and the remarks on bi-interpretations.

Not every file that is loaded is used in the proof. The files `Sanity` in `Formalized/P0031` and `Formalized/P0032` contain further checks of the definitions. Two files in `Formalized/P0028`, `Basic.lean` and `SimpleTypes.lean`, and fourteen of the copies in `Formalized/Vendor/AlphaCentauri` are loaded by files that the proof needs, but it does not use them.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [Foundation](https://github.com/FormalizedFormalLogic/Foundation) (Peano arithmetic, coding of finite sequences, Gödel numbers), [TauCeti](https://github.com/TauCetiProject/TauCeti) (the topology of permutation groups, Baire category, saturated ultraproducts) and [PaperLib](https://github.com/google-deepmind/formal-papers) (indiscernible sequences, partitions). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. The files in `Formalized/Vendor` are copied from [AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri) and from a later version of TauCeti. All these projects are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
