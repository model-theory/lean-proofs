# The chain condition for uniformly definable subgroups in NTP₂ theories does not need normality

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main results, Theorem 1.2 and Corollaries 1.3, 1.4 and 1.5, of the paper

> *The chain condition for uniformly definable subgroups in NTP₂ theories does not need normality*, version 2 of 1 January 2027, <https://model-theory.github.io/papers/P0047/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the five theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $G$ be a group that is definable in a model $M$ of an NTP₂ theory, and let $`(H_i)_{i \in I}`$ be a uniformly definable family of subgroups of $G$. This means that there are a formula $\varphi(x; y)$ and tuples $a_i$ in $M$ such that $H_i = \varphi(M; a_i)$ for all $i$. Let $H$ be the intersection of all $H_i$, and let $H_{\ne j}$ be the intersection of all $H_i$ with $i \ne j$.

A. Chernikov, I. Kaplan and P. Simon, *Groups and fields with NTP₂*, [arXiv:1212.6213v2](https://arxiv.org/abs/1212.6213v2), Lemma 2.1, proved the following chain condition. If $I$ is the set of natural numbers and all $H_i$ are normal subgroups of $G$, then there is some $j$ such that the index $[H_{\ne j} : H]$ is finite. They use it to show that an infinite field of positive characteristic that is definable in an NTP₂ theory has only finitely many Artin–Schreier extensions. After the lemma they ask (Problem 2.2): "Is the same result true without the normality assumption?"

The NTP₂ theories include all NIP theories and all simple theories. For NIP theories the answer yes follows from a theorem of J. T. Baldwin and J. Saxl (see I. Kaplan and S. Shelah, [arXiv:1112.0807v2](https://arxiv.org/abs/1112.0807v2), Lemma 1.3), and for simple theories from F. O. Wagner, *Groups in simple theories*, [arXiv:math/9704233v1](https://arxiv.org/abs/math/9704233v1), Theorem 1.9. The answer was also known for all rosy theories, which include the simple ones (N. Hempel, Ph.D. thesis, Lyon 2016, [HAL:tel-01393652v1](https://theses.hal.science/tel-01393652v1), Fact 2.3). Chernikov, Kaplan and Simon show it also for the smaller class of strong² theories, in the proof of their Theorem 4.12.

The answer is yes for all NTP₂ theories.

* **Theorem 1.2.** Let $T$ be an NTP₂ theory. For all formulas that define a group and a family of subgroups there is a number $n$ with the following property. Whenever these formulas, with parameters in a model of $T$, define a group $G$ and subgroups $H_i$, there are fewer than $n$ indices $j$ for which $[H_{\ne j} : H]$ is infinite or at least $n$.
* **Corollary 1.3.** The index $[H_{\ne j} : H]$ is finite for all but finitely many $j$.
* **Corollary 1.4.** If $I$ is finite, then there is a set $J \subseteq I$ with fewer than $n$ elements such that the intersection $K$ of all $H_j$ with $j \in J$ satisfies $[K : K \cap H_i] < n$ for all $i \in I$. So $H$ has finite index in $K$, and this index is at most $n^{|I|}$.
* **Corollary 1.5.** Suppose that $\varphi(M; a)$ is a subgroup of $G$ for every tuple $a$, and that the intersection of any two of these subgroups is again one of them. Then $\varphi$ does not have the independence property. T. Clausen, *Dp-minimal profinite groups and valuations on the integers*, [arXiv:2008.08797v1](https://arxiv.org/abs/2008.08797v1), proved this for normal subgroups and for single variables $x$ and $y$ (Proposition 6.13) and asks (Question 6.14): "Does Proposition 6.13 hold even without any normality assumption?" So the answer is yes.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Definition 2.1: TP₂, NTP₂ theories | `Formula.HasTreePropertyTwoIn`, `Theory.HasTreePropertyTwo`, `Theory.IsNTP2` |
| Section 2: the independence property | `Formula.HasIndependencePropertyAt`, `Theory.HasIndependenceProperty` |
| groups that are defined by formulas with parameters, in $M$ or in $`M^{\mathrm{eq}}`$ | `GroupFormulas`, `GroupFormulas.Defines` |
| **Question 1.1**: the answer | **`P0047.exists_finite_index`** |
| **Corollary 1.3**, for any set of indices | **`P0047.finite_setOf_infinite_index`** |
| **Theorem 1.2** | **`P0047.exists_uniform_bound`** |
| **Corollary 1.4** | **`P0047.exists_small_subfamily`** |
| **Corollary 1.5** | **`P0047.not_hasIndependenceProperty_of_inter_closed`** |

The paper allows languages with several sorts, and so its theorems contain the groups that are definable in $`M^{\mathrm{eq}}`$. In Lean a language has one sort. The first theorem is about definable groups in the literal sense: a definable set of tuples with a definable group operation. The others are stated for the groups that are definable in $M$ or in $`M^{\mathrm{eq}}`$. The number $n$ in Corollary 1.4 is that of Theorem 1.2 in the paper. In Lean each of the two theorems says that there is such a number; this is the same, because both remain true for every larger number.

## The proof in Lean

The main file is [`Formalized/P0047.lean`](../Formalized/P0047.lean); the names below are files in `Formalized/P0047`. Suppose that $[H_{\ne i} : H]$ is large for many indices $i$.

1. **A sequence with prescribed changes** (`Uniform`). If an element $g$ of $G$ is multiplied from the right by an element of $H_{\ne i}$, then the left cosets $gH_l$ with $l \ne i$ do not change, but the left coset $gH_i$ can change. Normality plays no role here. So one can construct elements $g_1, \dots, g_N$ of $G$ step by step such that for each of the indices $i$ in question one can decide, independently of the others, at which steps the left coset of $H_i$ changes. Because the indices are large, no old coset has to come back. So the left cosets of $H_i$ divide the sequence into intervals, and if there are at least $2^N$ such indices, then all divisions of the sequence into intervals occur in this way.
2. **Equivalence relations in NTP₂ theories** (`Words`). This part does not mention groups. Let $E(x, x'; v)$ be a formula that defines an equivalence relation for every $v$. In an NTP₂ theory there is a number $N$ such that on no sequence of $N$ tuples all divisions into intervals come from such equivalence relations. Otherwise there is an indiscernible sequence with this property for all lengths. Then NTP₂ allows one to pass from intervals to more complicated partitions, and in the end to all partitions. But this gives an array which shows that a formula has TP₂.
3. **The consequences.** The number $n = 2^N$ depends only on the theory and on the formula which says that two elements lie in the same left coset. This is Theorem 1.2, and it gives Corollary 1.3. Corollary 1.4 follows from it by the choice of a set $J$ for which $n^{|J|} \cdot [K : H]$ is as small as possible (both in the main file), and Corollary 1.5 with an array of $n^2$ elements (`IntersectionClosed`).

The definitions of NTP₂, of the independence property and of the groups are in `Formalized/Common` (`Forking`, `IndependenceProperty`, `DefinableGroupFamily`), and so are indiscernible sequences (`Indiscernible`) and the finite arrays for TP₂ (`FiniteArrays`).

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The sequence in step 2 | indexed by the rational numbers. All words that describe an interval division are read on all finite parts, and a word that is read on one part is read on all parts of the same length | an indiscernible sequence that is indexed by the natural numbers |
| TP₂ in step 2 | an infinite array | finite arrays of all sizes |
| The formula for the left cosets | distinguishes whether the parameters define a group and a subgroup | says that the two left cosets have the same elements. This is an equivalence relation in all cases |
| Corollary 1.5 | proved directly from Theorem 1.2 | the condition of Baldwin and Saxl for such families is proved first, with a bound that depends only on the theory and on the formulas |
| The independence property | the finite set that is divided in all possible ways belongs to $x$ | it belongs to $y$. It is well known that this gives the same formulas |

The library also contains a variant of Corollary 1.4 with another bound, and the condition of Baldwin and Saxl that the table mentions. These results are not compared. Remark 4.1 of the paper, which shows that the bound for $[K : H]$ has to depend on the size of the family, and Section 5, which shows that it is not enough to assume that the formula for the cosets does not have TP₂, are not formalized. Neither are the examples in the introduction of the paper.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) (saturated structures) and [PaperLib](https://github.com/google-deepmind/formal-papers) (the definition of indiscernible sequences, and Ramsey's theorem). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes, and some lemmas of TauCeti are copied to `Formalized/Vendor`. All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
