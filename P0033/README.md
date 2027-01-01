# An expansion of the standard model of arithmetic without conservative extensions

This folder contains a proof in [Lean 4](https://lean-lang.org/) of a theorem of A. Enayat, which answers a question of A. Blass on expansions of the standard model of Peano arithmetic. The theorem is in the article

> A. Enayat, *A standard model of Peano arithmetic with no conservative elementary extension*, [Ann. Pure Appl. Logic 156 (2008), 308–318](https://doi.org/10.1016/j.apal.2008.07.005), Theorem A.

(The numbers of this article are cited after the author's preprint of 2006.)

**The theorem is due to A. Enayat**, and its version for other cardinalities, the second theorem here, follows from a theorem of S. Shelah (see below). Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The statements in Lean are those of the articles. The proof is a different one**; it is described [below](#the-proof-in-lean).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the two theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $`S`$ be a family of sets of natural numbers, and let $`\mathbb N_S = (\mathbb N, 0, 1, +, \cdot, <, A)_{A \in S}`$ be the expansion of the standard model of Peano arithmetic by predicates for all members of $`S`$. Definable means definable with parameters. A proper elementary extension $`N`$ of $`\mathbb N_S`$ is *conservative* if the set $`D \cap \mathbb N`$ is definable in $`\mathbb N_S`$ for every subset $`D`$ of $`N`$ that is definable in $`N`$.

By the theorem of R. MacDowell and E. Specker, in the form of H. Gaifman and of R. G. Phillips, every model of Peano arithmetic in a countable language has a conservative elementary extension. So $`\mathbb N_S`$ has one if $`S`$ is countable. G. Mills, [*A model of Peano arithmetic with no elementary end extension*](https://doi.org/10.2307/2273532) (J. Symb. Log. 43 (1978), 563–567), shows that this fails for uncountable languages, with an expansion of a nonstandard model. Blass asked whether there is also an expansion $`\mathbb N_S`$ of the standard model without conservative extensions. This is Question 7 in R. Kossak and J. H. Schmerl, *The Structure of Models of Peano Arithmetic* (2006), cited after the article of Enayat.

* **There is such a family $`S`$, of cardinality $`\aleph_1`$.** It can be taken *arithmetically closed*: it contains every set that is definable in $`\mathbb N_S`$. This is the theorem of Enayat.
* **There is such a family in every cardinality $`\kappa`$ with $`\aleph_1 \le \kappa \le 2^{\aleph_0}`$**, and it can be taken arithmetically closed. This also follows from S. Shelah, [*Models of expansions of $`\mathbb N`$ with no end extensions*](https://doi.org/10.1002/malq.200910129) (Math. Log. Q. 57 (2011), 341–365), Theorem 3.6 and Proposition 5.6 (Theorem 1.6 and Proposition 3.7 in [arXiv:0808.2960v2](https://arxiv.org/abs/0808.2960v2)). There is a perfect set of sets of natural numbers such that, for every uncountable subset $`A`$ of it, the arithmetic closure of $`A`$ carries no nonprincipal ultrafilter that is definable in a certain weak sense. By Lemma 2.1 of the article of Enayat this means that the expansion by the arithmetic closure of $`A`$ has no conservative elementary extension.

| In the articles | In Lean, in `Challenge.lean` |
|---|---|
| The language of the structure $`\mathbb N_S`$, and the meaning of its symbols in $`\mathbb N`$ | `PA.lang`, `PA.setLang`; `PA.instStructure`, `PA.instStructureSetLang` |
| Arithmetically closed families | `PA.ArithmeticallyClosed` |
| Conservative extensions | `PA.IsConservative` |
| **Theorem A of Enayat** | **`P0033.exists_arithmeticallyClosed_forall_not_isConservative`** |
| The same for the cardinalities from $`\aleph_1`$ to $`2^{\aleph_0}`$ (Shelah, Theorem 3.6 and Proposition 5.6, with Lemma 2.1 of Enayat) | `P0033.exists_forall_not_isConservative_of_le` |

Not formalized are the other results of these articles. In the one of Enayat these are a theorem on strong cuts, a model of cardinality $`\aleph_1`$ in a language of cardinality $`\aleph_1`$ without elementary end extensions, and the theorem that the family can be chosen such that forcing with $`S/\mathrm{Fin}`$ collapses $`\aleph_1`$. The main theorem of Shelah says that for a suitable $`S`$ there is a model with the same theory as $`\mathbb N_S`$ that has no elementary end extension at all.

## The proof in Lean

The main file is [`Formalized/P0033.lean`](../Formalized/P0033.lean). The family is constructed in the files of [`Formalized/Common/CorrelatedArrays`](../Formalized/Common/CorrelatedArrays), whose names are given below.

* **Arrays** (`Meagre`). Let $`C_0, C_1, \dots`$ be clopen subsets of $`2^\omega`$ among which every clopen set occurs infinitely often. For $`y = (i, a)`$, where $`i \in 2^\omega`$ and $`a = (a_0, a_1, \dots)`$ is a sequence of elements of $`2^\omega`$ that are constant from some place on, and for a sequence $`t = (t_0, t_1, \dots)`$ of elements of $`2^\omega`$ consider the array $`G_y`$ of zeros and ones whose row $`s`$ is $`t_s + a_s`$, modulo two, if $`i \in C_s`$, and $`0`$ otherwise. In a common row of two arrays their sum does not depend on $`t`$, and it is constant from some place on.
* **The main lemma** (`Meagre`). Let $`f`$ and $`h`$ be Borel functions of the arrays of $`y_0, \dots, y_{n+1}`$, with sets of natural numbers as values. Suppose that $`f`$ does not depend on $`y_1`$, and that $`h`$ does not depend on $`y_0`$. Then the following relation between $`t`$ and $`y_0, \dots, y_{n+1}`$ is meagre: in every common row $`s`$ of the arrays of $`y_0`$ and $`y_1`$, the sum of the two values at the place $`s`$ is the number that the sum of these rows is equal to from some place on. For the proof change $`t_s`$ and $`a_{1,s}`$ by the same sequence $`0 \dots 0 1 1 1 \dots`$, in a row $`s`$ that belongs to the arrays of $`y_0`$ and $`y_1`$ only. This does not change $`h`$, so it has to change the value of $`f`$ at the place $`s`$. But this value has the property of Baire, and if the sequence begins with many zeros, then the change is small.
* **The family** (`Expr`, `Family`, `Arithmetic`). By the theorem of Kuratowski and Ulam and by Mycielski's theorem there are one $`t`$ and a set of $`2^{\aleph_0}`$ points $`y`$ that satisfy none of countably many such relations. Take $`\kappa`$ of these points, and let $`S`$ be the closure of the codes of their arrays under arithmetical definability. So every member of $`S`$ depends on finitely many of these points, its *support*. If the sum of two members $`q`$ and $`q'`$ of $`S`$ has the values of the main lemma in all common rows of the arrays of $`y \ne y'`$, then $`y'`$ is in the support of $`q`$, or $`y`$ is in the support of $`q'`$.
* **Conservative extensions** (`P0033`). Let $`N`$ be a proper elementary extension of $`\mathbb N_S`$ that is conservative, and let $`h \in N`$ be an element that is not in $`\mathbb N`$. It is larger than all natural numbers. For a point $`y`$ let $`q_y`$ be the set of all $`s \in \mathbb N`$ such that the array $`G_y`$, continued in $`N`$, has the entry $`1`$ at the place $`(s, h)`$. Then $`q_y`$ belongs to $`S`$. In a common row $`s`$ of two arrays the sum is constant from some place on, and since this can be expressed by a formula, it is also true at the place $`h`$. Hence $`y'`$ is in the support of $`q_y`$, or $`y`$ is in the support of $`q_{y'}`$, for all $`y \ne y'`$. This is impossible for uncountably many points, because the supports are finite.

The proofs in the articles are different. Enayat constructs the family from a countable model of second order arithmetic in which no nonprincipal ultrafilter on the sets of natural numbers is definable, by an omitting types argument with the combinatorial principle $`\Diamond_{\aleph_1}`$, and then removes this principle by an absoluteness theorem of Shelah. Shelah constructs a perfect set of trees on $`\mathbb N`$ with a forcing notion made of creatures, over a countable model.

The arrays and the idea to compare two changes of them come from E. Glazer, [*Two counterexamples to Scott's problem*](https://github.com/elliotglazer/astra-6-3-math/blob/986e34cf799f20af2a1f197e60cf91301cff6f3d/scotts-problem/paper/scott.pdf), version 3 (2026), Section 3, where the points are generic in the sense of forcing. The two ideas for the use of Baire category in the place of forcing are in research notes of Glazer (2026), [*A Scott set consisting of all the reals of L(X)*](https://github.com/elliotglazer/astra-6-3-math/blob/7d8dc05908c163d22ff80a19d69dae0a183529e0/research/scotts-problem/notes/scott_inner_reals_v1.tex), version 1, Lemma 4, and [*PA standard systems from finite Cohen coordinates*](https://github.com/elliotglazer/astra-6-3-math/blob/7d8dc05908c163d22ff80a19d69dae0a183529e0/research/scotts-problem/notes/scott-cohen-coordinate-functor.md). A third note, [*Realized Scott sets without an amenable ultrafilter at prescribed cardinalities*](https://github.com/elliotglazer/astra-6-3-math/blob/b0e534772053d3766b22128ce2c1ddbe370377fd/research/scotts-problem/notes/scott-correlated-forest-cardinalities.md), constructs families of any uncountable cardinality without conservative extensions from similar arrays, in forcing extensions of the universe.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) (the theorem of Kuratowski and Ulam, Mycielski's theorem, rules for definable sets) and [PaperLib](https://github.com/google-deepmind/formal-papers) (the standard model and its definable sets). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. All three projects are under the Apache License 2.0.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the sources say was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
