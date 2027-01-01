# The order types of nonstandard models of Peano arithmetic depend on the theory

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorem 1.2, the main theorem, and of Corollary 8.5 for true arithmetic with its consequences, from the paper

> *A model of Peano arithmetic that is not order isomorphic to any model of true arithmetic*, version 2 of 31 December 2026, <https://model-theory.github.io/papers/P0092/>.

The proof in Lean differs in part from the one in the paper; the places are listed [below](#where-the-proof-leaves-the-paper).

**Also proved by others.** X. Zhao has also proved the first statement of the main theorem: *Order-types of uncountable models of Peano arithmetic*, [arXiv:2612.21609v1](https://arxiv.org/abs/2612.21609v1), 2026, Corollary 1.2. The other theorems below on order types can also be derived from the results of that preprint; for example, the theorem on a long interval is a part of its Theorem 1.1. The proof here was found independently and has a similar structure.

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the eight theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Every nonstandard model of Peano arithmetic, PA, has the order type $\mathbb N + \mathbb Z \cdot D$ for some dense linear order $D$ without end points. If the model is countable, then $D$ is isomorphic to $\mathbb Q$, so the order says nothing about the theory of the model. For a consistent extension $T$ of PA let $\mathcal O_T$ be the class of the order types of all nonstandard models of $T$. L. Galeotti and B. Löwe, *Order types of models of fragments of Peano arithmetic*, Bull. Symb. Log. 28 (2022), 182–206, [doi:10.1017/bsl.2021.48](https://doi.org/10.1017/bsl.2021.48), Question 2, ask: *Are there any consistent extensions* $T$ *and* $T'$ *of Peano arithmetic such that* $\mathcal O_T \ne \mathcal O_{T'}$? They call this Friedman's Question, after Problem 14 in H. Friedman, *One hundred and two problems in mathematical logic*, J. Symb. Log. 40 (1975), 113–129. According to their footnote 1, Friedman asks for an extension $T$ with $\mathcal O_T \ne \mathcal O_{\mathrm{Th}(\mathbb N)}$, where $\mathrm{Th}(\mathbb N)$ is true arithmetic. Zhao describes the problem as the question whether $\mathcal O_T = \mathcal O_{\mathrm{PA}}$ for every $T$.

The standard model is left out here, although Galeotti and Löwe do not say so. Its order type is that of a model of $T$ only if $T$ is true in $\mathbb N$, so with it the answer would be yes for a trivial reason.

The answer is that the class $\mathcal O_T$ depends on $T$, in all these forms of the question.

* **The main theorem.** There is a nonstandard model $M$ of PA of cardinality $2^{\aleph_0}$ such that the order of $M$ is not isomorphic to the order of any model of true arithmetic. More generally, every consistent arithmetical extension $T$ of PA has a nonstandard model $M$ with these properties. So $\mathcal O_T \ne \mathcal O_{\mathrm{Th}(\mathbb N)}$ for all these $T$, and in particular $\mathcal O_{\mathrm{PA}} \ne \mathcal O_{\mathrm{Th}(\mathbb N)}$. A theory is *arithmetical* if it has a set of axioms whose Gödel numbers form a definable subset of $\mathbb N$. PA is arithmetical, so the first statement is a special case of the second one; this is also proved.
* **The question of Galeotti and Löwe.** There are consistent extensions $T$ and $T'$ of PA with $\mathcal O_T \ne \mathcal O_{T'}$.
* **The two other forms, with a complete theory.** There is a complete extension $T$ of PA with $\mathcal O_T \ne \mathcal O_{\mathrm{Th}(\mathbb N)}$ and $\mathcal O_T \ne \mathcal O_{\mathrm{PA}}$.
* **A model of true arithmetic with a new order.** There are a complete extension $T$ of PA and a nonstandard model $M$ of true arithmetic such that the order of $M$ is not isomorphic to the order of any model of $T$.
* **A long interval that does not embed in a short one.** There are a model $M$ of true arithmetic and a nonstandard element $B$ of $M$ such that no strictly increasing map, definable or not, takes the elements below $B^2$ to elements below $B$.
* **A check of the definitions.** In Lean, a model of PA is an ordered semiring with induction for definable sets, and PA as a theory is the set of all sentences that are true in all these models. A structure is a model of this theory if and only if it is given by such a semiring.

The main theorem and the theorem on a model of true arithmetic have the two theories the other way round. In the main theorem a nonstandard model of PA has an order that no model of true arithmetic has. In the other theorem a nonstandard model of true arithmetic has an order that no model of $T$ has. Neither of the two statements contains the other.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| the language of arithmetic, PA, its models | `PA.lang`, `PA.theory`, `PA.Model` |
| arithmetical theories, Gödel numbers (Section 1) | `PA.IsArithmetical`, `PA.goedelNumber` |
| nonstandard models | `PA.IsNonstandard` |
| the class of the order types of the nonstandard models of $T$ | `P0092.nonstandardOrderTypes` |
| **Theorem 1.2**, the first statement | **`P0092.exists_forall_not_orderIso`** |
| **Theorem 1.2**, the second statement | **`P0092.exists_forall_not_orderIso_of_isArithmetical`** |
| PA is arithmetical (used in Section 7) | `P0092.isArithmetical_PA` |
| **Question 1.1**, the answer | **`P0092.exists_nonstandardOrderTypes_ne`** |
| the form of the question with $\mathrm{Th}(\mathbb N)$ (Section 1), the answer | **`P0092.exists_isComplete_ne_trueArithmetic`** |
| **Corollary 8.5** for $T = \mathrm{Th}(\mathbb N)$ | **`P0092.exists_isComplete_forall_not_orderIso`** |
| a part of Proposition 1.4, for models of true arithmetic | **`P0092.exists_sq_not_embeds`** |
| (not in the paper) | `P0092.models_PA_iff` |

## The proof in Lean

The main file is [`Formalized/P0092.lean`](../Formalized/P0092.lean). It begins with a description of the proof. The names below are files in `Formalized/P0092`.

Let $B$ be a nonstandard element of a model of PA. The *logarithm* of an element $y$ with $1 \le y \le B$ to the base $B$ is the standard part of the quotient $\log y / \log B$. This is a real number between $0$ and $1$. For a set $D$ of natural numbers let $r_D$ be the real number $\sum_{m \in D} 4^{-(m+1)}$.

* **The order determines logarithms** (`LogOrder`). Let $B$ be a nonstandard element of a model $M$ such that no strictly increasing map takes the elements below $B^2$ to elements below $B$, and let $e$ be an isomorphism between the orders of $M$ and of another model $N$. If $r$ is the logarithm of $e(y)$ to the base $e(B)$ in $N$, then $r$ is the logarithm of $y$ to the base $B$ in $M$. The reason is that the interval below $uv$ is the lexicographic product of the intervals below $v$ and $u$, by division with remainder.
* **Models with given logarithms** (`Overspill`, `Theory`). If $D$ is an arithmetical set, then in every model of true arithmetic and for every nonstandard $B$ the number $r_D$ is the logarithm of some $y \le B$. Moreover, for every countable set $\Lambda$ of real numbers there are a real number $r \notin \Lambda$ and a consistent extension of PA such that $r$ is such a logarithm in all its models. This extension says which of the sentences $\delta(0), \delta(1), \delta(2), \dots$ are true, for a fixed formula $\delta(x)$. By a form of the incompleteness theorem there is a formula $\delta$ such that no countable set contains all patterns of truth values that are consistent with PA.
* **The model** (`Main/Model`). Let $K_n$ be a model of PA for every natural number $n$. An ultraproduct of these models has an elementary substructure $M$ of cardinality $2^{\aleph_0}$ with a nonstandard element $B$ such that no strictly increasing map takes the elements below $B^2$ to elements below $B$. Only countably many real numbers are logarithms of elements $y \le B$. If $r_D$ is one of them, then $D$ is *internal*: there is a formula $\chi$ such that, for every $m$, we have $m \in D$ if and only if $\chi(n,m)$ holds in $K_n$ for almost all $n$. The model is generated by elements below $B^2$, one for every branch in a set $S$ of branches of a tree. Every node has an interval of candidates for the generators and a bound for the distances of their images under an increasing map, and the nodes are split in such a way that a given definable function cannot give the image of a generator. The finite combinatorics is in the files `Thick`, `Stage`, `Finite`, `Split` and `Step`. The files `Main/Internal`, `Main/Search`, `Main/Candidate`, `Main/IntSplit`, `Main/IntStep` and `Main/Tower` show that the tree can be constructed by formulas in the models $K_n$. The generators and the elements that they generate are in `ModelDefs`, `Model`, `Main/Hull` and `Main/Logs`.
* **The choice of the branches** (`BranchSpace`, `Choice`, `Branches`). The set $S$ is chosen by a recursion of length $2^{\aleph_0}$ that destroys all strictly increasing maps from the elements below $B^2$ to the elements below $B$. For every such map there is a branch whose generator has no possible image. This uses Baire's category theorem and the perfect set theorem for analytic sets.
* **The models** $K_n$ (`Main/Arith`, `Main/Sequence`). For a consistent arithmetical extension $T$ of PA there are models $K_n$ of $T$, an ultrafilter and an arithmetical set $D$ that is not internal.
* **The theorems** (`Formalized/P0092.lean`, `Assembly`). For the main theorem, take $D$ and $K_n$ as in the last step. Then $r_D$ is not a logarithm in $M$. If the order of $M$ were isomorphic to the order of a model $N$ of true arithmetic, then $r_D$ would be a logarithm in $N$, and so in $M$. For the other theorems take $K_n = \mathbb N$ for all $n$. Then $M$ is a model of true arithmetic. Let $\Lambda$ be the set of the logarithms in $M$, and let $T$ be a complete theory that forces a logarithm $r \notin \Lambda$. If the order of $M$ were isomorphic to the order of a model of $T$, then $r$ would be a logarithm in $M$.

The library defines PA by a list of axioms from PaperLib, in a language that has $\le$ in place of $<$. `Solution.lean` translates the formulas of the two languages into each other, and it proves that the models of PA in `Challenge.lean` are exactly the models of these axioms. The translation of the Gödel numbers is a primitive recursive function, and so arithmetical theories correspond to arithmetical theories.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| What the order of $M$ determines (Section 2) | the standard system of $M$. Models of true arithmetic are recognized by standard systems | the set of the logarithms. Standard systems do not occur |
| Embeddings of intervals (Lemma 2.1) | a lemma on lexicographic powers of a linear order | an embedding of intervals is iterated |
| The second theory (Fact 8.4) | from a theorem of A. Mostowski on independent formulas, which is cited | a weaker statement that is enough, proved with the methods of J. B. Rosser |
| Where the model is constructed (Sections 3 to 6) | an elementary extension of a given countable model $P$ with the same standard system, by compactness. The finite combinatorics takes place in $P$ | in an ultraproduct of models $K_n$. The generators are given by sequences of natural numbers, and the combinatorics is about finite sets of natural numbers that depend on $n$. These sets are defined in $K_n$ by one formula with the parameter $n$ |
| The model for an arithmetical theory (Section 7) | a countable nonstandard model $P$ of $T$ whose standard system does not contain a given arithmetical set, from a Henkin construction | the models $K_n$ and the ultrafilter are chosen by diagonalization against all formulas $\chi$ |
| The construction of the tree | the candidates for a generator form a definable set. Pairs with the wrong order of the values are removed by deleting elements with the largest and the smallest values, and a separate step divides every node into two | the candidates form an interval. Such pairs are removed by one threshold for the values, and the other steps already divide every node |

Not formalized: Propositions 1.3 and 1.4 on standard systems, the models of larger cardinality (Corollary 8.3), and Corollary 8.5 for other theories than $\mathrm{Th}(\mathbb N)$.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [PaperLib](https://github.com/google-deepmind/formal-papers) (Peano arithmetic, coding of finite sequences, provability) and [TauCeti](https://github.com/TauCetiProject/TauCeti) (the perfect set theorem for analytic sets). The proof of one theorem in [`Formalized/P0092/Theory.lean`](../Formalized/P0092/Theory.lean), on normal forms of formulas, is adapted from PaperLib; the head of the file says which. The files of PaperLib that the proof needs are in the folder [`PaperLib`](../PaperLib), without changes. All three projects are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
