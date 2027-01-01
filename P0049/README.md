# Adler's conjecture on two-cardinal type-counting functions

This folder contains a proof in [Lean 4](https://lean-lang.org/) of two theorems of the paper

> A. Chernikov and C. Jiang, *Fractional Helly property and combinatorics of forking in NTP₂ theories*, 2026, [arXiv:2605.18123v1](https://arxiv.org/abs/2605.18123v1), Corollaries 10.17 and 10.18.

**The theorems are due to A. Chernikov and C. Jiang. They answer two questions of H. Adler, the first one under the generalized continuum hypothesis.** The first theorem, as joint work of A. Chernikov and S. Shelah, and the values of the functions from which the second one follows are also stated on slides of a talk of Chernikov, [*On the number of Dedekind cuts*](https://chernikov.umd.edu/slides/ded_nopause.pdf), Évora 2013, pages 15 and 16. The functions $f_T$ of simple theories were studied before by S. Shelah, E. Casanovas and O. Lessmann; see [below](#what-is-proved). Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The theorems in Lean are those of the paper. The proof considers the same classes of theories as the paper, but it also proves the facts that the paper cites, and several steps have other proofs.** The places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the five theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $T$ be a complete theory. For infinite cardinals $\kappa \le \lambda$ let $f_T(\kappa, \lambda)$ be the supremum of the cardinalities of families of pairwise inconsistent partial types in finitely many variables, each of size at most $\kappa$, over a common set of $\lambda$ parameters. S. Shelah introduced these functions in *Simple unstable theories*, [Ann. Math. Logic 19 (1980)](https://doi.org/10.1016/0003-4843(80)90009-1), 177–203, to characterize simple theories. H. Adler, *Combinatorics and geometry in an unstable world*, [slides](https://www.birs.ca/workshops/2009/09w5113/files/adler.pdf), Banff 2009, conjectured that the answers to the following two questions are positive. This is Conjecture 10.6 in the paper of Chernikov and Jiang.

1. Are there only finitely many functions of the form $f_T$ with $T$ countable?
2. Can one tell from $f_T$ whether $T$ is NTP₂, that is, without the tree property of the second kind?

In the following a *countable theory* is a complete theory in a countable language that has infinite models.

* **The first question, Corollary 10.17.** Under the generalized continuum hypothesis there are only finitely many functions $f_T$, where $T$ is a countable theory.
* **The second question, Corollary 10.18.** There are countable theories $T_1$ and $T_2$ such that $`f_{T_1} = f_{T_2}`$, although $T_1$ is NTP₂ and $T_2$ is not.
* **Theories that are neither simple nor NIP, Proposition 10.15(7).** For every countable theory $T$ of this kind $f_T(\kappa, \lambda) = \lambda^\kappa$ for all infinite cardinals $\kappa \le \lambda$. This is the largest possible value.
* **Simple theories.** For every countable simple theory $T$ the function $f_T$ is one of five functions, which map the pair $(\kappa, \lambda)$ to $\lambda$, $\lambda + 2^{\aleph_0}$, $\lambda^{\aleph_0}$, $\lambda + 2^\kappa$ and $\lambda^{\aleph_0} + 2^\kappa$. This is a part of Proposition 10.15(1)–(5). Chernikov and Jiang derive it from theorems of S. Shelah, E. Casanovas and H. J. Keisler. O. Lessmann, *Counting partial types in simple theories*, [Colloq. Math. 83 (2000)](https://doi.org/10.4064/cm-83-2-201-208), 201–208, also determines the largest size of such families of partial types for countable simple theories.
* **Theories that are not simple, under the generalized continuum hypothesis.** For every countable theory $T$ that is not simple $f_T(\kappa, \lambda) = \lambda^\kappa$ for all infinite cardinals $\kappa \le \lambda$.

The generalized continuum hypothesis is an assumption of the first and of the last theorem only. Chernikov and Jiang conjecture upper bounds for the functions $f_T$ of NIP theories, from which a positive answer to the first question would follow without this hypothesis (Conjecture 10.16). Nothing is proved here on this conjecture.

| In the paper of Chernikov and Jiang | In Lean, in `Challenge.lean` |
|---|---|
| partial types, families of pairwise inconsistent partial types | `IsPartialType`, `IsTypeFamily` |
| countable theories with infinite models | `Theory.IsCountableComplete` |
| Definition 10.3: the function $f_T$ | `Theory.typeCount`, `InfinitePairs`, `Theory.countingFunction` |
| simple theories, NIP theories, NTP₂ theories | `Theory.IsSimple`, `Theory.IsNIP`, `Theory.IsNTP2` and the definitions before them |
| the five functions for simple theories | `P0049.fiveFunctions` |
| **Corollary 10.17** | **`P0049.finitely_many_functions_of_gch`**, `P0049.function_eq_power_of_gch` |
| **Corollary 10.18** | **`P0049.exists_ntp2_not_ntp2_same_function`** |
| Proposition 10.15(7) | `P0049.function_eq_power` |
| Proposition 10.15(1)–(5), in part | `P0049.function_mem_fiveFunctions` |

## The proof in Lean

The main file is [`Formalized/P0049.lean`](../Formalized/P0049.lean); the names below are files in `Formalized/P0049`. In the following $T$ is a countable theory and $\kappa \le \lambda$ are infinite cardinals. The file `Values` contains more than the statement file:

| $T$ | $f_T(\kappa, \lambda)$ |
|---|---|
| ω-stable | $\lambda$ |
| superstable, not ω-stable | $\lambda + 2^{\aleph_0}$ |
| stable, not superstable | $\lambda^{\aleph_0}$ |
| supersimple, not stable | $\lambda + 2^\kappa$ |
| simple, neither supersimple nor stable | $\lambda^{\aleph_0} + 2^\kappa$ |
| neither simple nor NIP | $\lambda^\kappa$ |
| not simple, if $2^\kappa < \lambda^\kappa$ | $\lambda^\kappa$ |

* **Upper bounds for simple theories** (`LocalCharacter`, `Amalgamation`, `Closure`, `Upper`). A family of partial types gives a model $A$ of size $\lambda$ in a monster model, tuples $b_i$, and subsets $C_i$ of $A$ with at most $\kappa$ elements, such that the types of $b_i$ over $C_i$ are pairwise inconsistent. The type of $b_i$ over $A$ does not fork over some countable subset of $A$. If $T$ is supersimple, it does not fork over a finite one. Such a subset is contained in a countable elementary submodel $M$ of $A$. So $\lambda^{\aleph_0}$ submodels $M$ are enough, or $\lambda$ of them if $T$ is supersimple. It remains to count, for each $M$, the indices $i$ for which $b_i$ is independent from $A$ over $M$. There are at most $2^\kappa$ of them. Otherwise one finds a subset $N$ of $A$ with at most $2^\kappa$ elements that is closed under certain operations, a model $E \subseteq N$ of size $\kappa$, and two indices $i \ne j$ such that $C_j \subseteq N$, such that $C_i$ is independent from $N$ over $E$, and such that $b_i$ and $b_j$ have the same type over $E$. By the independence theorem over $E$ the types of $b_i$ over $C_i$ and of $b_j$ over $C_j$ have a common realization, a contradiction. If $T$ is NIP, then a type over $M$ has only one extension to $A$ that does not fork over $M$, again by the independence theorem. So there are at most as many indices as types over $M$: at most $2^{\aleph_0}$, and $\aleph_0$ if $T$ is ω-stable.
* **Lower bounds for simple theories** (`Pattern`, `Lower`, `ForkingTree`, `NotSupersimple`). The formulas $x = a$ show that $\lambda \le f_T(\kappa, \lambda)$. The independence property gives $2^\kappa \le f_T(\kappa, \lambda)$, and if $T$ is not ω-stable, then there are $2^{\aleph_0}$ types over a countable set. Let $T$ be simple, but not supersimple. Then there are formulas $\varphi_0, \varphi_1, \dots$, numbers $k_0, k_1, \dots$ and a tree of parameters, in which every node has $\lambda$ children, such that the formulas along every branch are consistent, but no $k_j$ of the formulas $\varphi_j$ that belong to children of the same node are consistent with each other. Consider the maximal ones among the sets of nodes that are closed under predecessors and whose formulas are consistent. Any two of them are inconsistent with each other, and every branch is contained in one of them. In such a set every node has only finitely many children, so the set is countable and contains at most $2^{\aleph_0}$ branches. Hence there are $\lambda^{\aleph_0}$ of these sets if $2^{\aleph_0} < \lambda^{\aleph_0}$. In the other case the lower bound $2^{\aleph_0}$ is enough, because ω-stable theories are supersimple.
* **Stable theories** (`Stable`). A theory is stable if and only if it is simple and NIP. If a formula of a simple NIP theory had the order property, then an indiscernible sequence of pairs, which can be chosen as a Morley sequence over a model, would give a type over this model with two nonforking extensions.
* **Theories that are not simple** (`Tree`, `Dichotomy`, `Box`, `Cardinals`, `NotSimple`). If $T$ has the property SOP₁, then there is a tree of parameters for a formula $\varphi(x; y)$ such that the formulas along every branch are consistent, and the formulas of two children of the same node are inconsistent. Otherwise $T$ has TP₂. Indeed, take a formula with the tree property and rows of siblings in the tree, such that the members of every row are children of the first member of the previous row. By a criterion for SOP₁, for every choice of one member in each row the formulas of many of the chosen members are consistent. By the finite Ramsey theorem for products one finds many rows and large parts of them in which all choices are consistent. In the case of TP₂ there are $\lambda^\kappa$ pairwise inconsistent partial types. In the first case every tree with at most $\kappa$ levels and at most $\lambda$ nodes gives as many of them as it has branches. If $2^\kappa < \lambda^\kappa$, then there is such a tree with $\lambda^\kappa$ branches. If $\lambda^\kappa \le 2^\kappa$, then the independence property gives $2^\kappa$ partial types. Under the generalized continuum hypothesis one does not need the independence property, because there is always a tree with at most $\kappa$ levels, at most $\kappa$ nodes and more than $\kappa$ branches.
* **The examples** (`Examples`). Both theories are neither simple nor NIP. $T_1$ is the theory of the generic coloured ultrametric spaces from the entry [P0045](../P0045), which is NTP₂. $T_2$ is the theory of the graph whose vertices are the finite sequences of natural numbers and the pairs of natural numbers, in which a sequence $(l_0, \dots, l_{n-1})$ and a pair $(i, j)$ are joined by an edge if $i < n$ and $l_i = j$.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The bounds for simple theories (Facts 10.2 and 10.5) | are cited, from S. Shelah's *Simple unstable theories*, from E. Casanovas, *The number of types in simple theories*, [Ann. Pure Appl. Logic 98 (1999)](https://doi.org/10.1016/s0168-0072(98)00050-5), 69–86, and, for stable theories and for the lower bound $2^\kappa$, from H. J. Keisler, *Six classes of theories*, [J. Austral. Math. Soc. 21 (1976)](https://doi.org/10.1017/s1446788700018541), 257–266, and other articles | are proved with nonforking, as described above |
| Simple theories that are not stable have the independence property | is cited from Shelah | is proved with nonforking |
| Theories that are not simple (Facts 2.18 and 2.19) | have the tree property of the first or of the second kind, for a formula $\varphi(x; y)$ in which $x$ is a single variable. This is cited, from Shelah, from Chernikov, and from Chernikov and N. Ramsey | have the tree property of the second kind, or trees in which the formulas of two children of the same node are inconsistent. Here $x$ can be a tuple. This is proved with a criterion for SOP₁ and the finite Ramsey theorem for products |
| Trees with many branches (Proposition 10.9) | the sequences of length less than $\theta$ with members in $\mu$, where $\mu$ is the least cardinal with $\lambda \le \mu^\kappa$ and $\theta$ its cofinality | the functions from $\kappa$ to the same $\mu$; the levels of the tree are the values of an unbounded function from $\kappa$ to $\mu$ |
| The case $\lambda^\kappa \le 2^\kappa$ under the generalized continuum hypothesis (Corollary 10.17) | uses the number of Dedekind cuts of linear orders | uses the tree of all sequences of length less than $\theta$ with the members $0$ and $1$, where $\theta$ is the least cardinal with $2^\theta > \kappa$ |
| The theories for Corollary 10.18 | are not named | are $T_1$ and $T_2$ above |

Not formalized: the functions for a fixed number of variables, and the bounds of Proposition 10.15(6), (8) and (9) for theories that are not simple, if $\lambda^\kappa \le 2^\kappa$.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. Parts of other files of TauCeti and PaperLib are copied to `Formalized/Vendor`. All of them are under the Apache License 2.0.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the sources say was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
