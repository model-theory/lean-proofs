# A dp-minimal theory without a linear bound on the number of types

This folder contains a proof in [Lean 4](https://lean-lang.org/) of a part of the main theorem, 1.3, of the paper

> *A dp-minimal theory without a linear bound on the number of types*, version 4 of 1 January 2027, <https://model-theory.github.io/papers/P0050/>.

This part answers the question of the paper. **The proof in Lean is not the one in the paper**, and the example is another one; the differences, and what is not formalized, are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $T$ be a complete first-order theory, and let $p(x)$ be a partial type, where $x$ is a tuple of variables. For a formula $\varphi(x; y)$ and a finite set $B$ of tuples let $S_\varphi(B) \cap [p]$ be the set of all types over $B$ in the formula $\varphi$ that are consistent with $p$. The formula $\varphi$ has VC-density at most $\ell$ *with respect to* $p$ if there is a constant $K$ such that $|S_\varphi(B) \cap [p]| \le K \cdot |B|^\ell$ for all finite nonempty sets $B$. The *dp-rank* of $p$ is at most $n$ if there are no formulas $\varphi_0(x; y_0), \dots, \varphi_n(x; y_n)$ and tuples $b_{i,j}$, for $i \le n$ and $j < \omega$, such that for every function $\eta$ from $0, \dots, n$ to $\omega$ some realization $a$ of $p$ satisfies $\varphi_i(x; b_{i,j})$ exactly for $j = \eta(i)$. A theory is *dp-minimal* if the partial type $x = x$ in a single variable $x$ has dp-rank at most $1$.

V. Guingona and C. D. Hill, *On Vapnik–Chervonenkis density over indiscernible sequences*, Math. Log. Q. 60 (2014), [arXiv:1108.2554v4](https://arxiv.org/abs/1108.2554v4), Open Question 1.3, ask: "Fix $`n < \omega`$. Is it true that $`p(x)`$ has dp-rank $`\le n`$ if and only if, for all formulas $`\varphi(x; y)`$, $`\varphi`$ has VC-density $`\le n`$ with respect to $`p`$? In particular, is it true that $`T`$ is dp-minimal if and only if the VC-density of any formula $`\varphi(x; y)`$ is $`\le |x|`$?" It was known that the condition on the VC-density implies the one on the dp-rank (Proposition 1.4 there). Guingona and Hill prove that both are equivalent if one counts only types over finite indiscernible sequences (Theorem 1.7).

The answer is no, already for $n = 1$ and for dp-minimal theories.

1. There is a complete dp-minimal theory of graphs in which the formula $E(x; y)$, where $x$ and $y$ are single variables, does not have VC-density at most $1$.
2. The two conditions in the question are not equivalent for $n = 1$.
3. It is not true that a complete theory is dp-minimal if and only if every formula $\varphi(x; y)$ has VC-density at most the length of $x$.
4. If every formula has VC-density at most $n$ with respect to $p$, then $p$ has dp-rank at most $n$. This is the known Proposition 1.4 of Guingona and Hill, which is proved here, too.

This is the question as it is stated, with the exponent $n$ itself and an arbitrary constant $K$. Other authors define the VC-density as the infimum of the exponents for which there is such a constant. Then the question asks for less, and it is not answered here. For dp-minimal theories and a single variable $x$ it is Question 5.6 of I. Kaplan, A. Onshuus and A. Usvyatsov, *Additivity of the dp-rank*, [arXiv:1109.1601v2](https://arxiv.org/abs/1109.1601v2). With this definition the answer is yes for every $n$: A. Chernikov, [*Bounding VC density by dp-rank*](https://github.com/archernikov/vc-density-dp-rank/tree/104fdf8c45ddc68061bb06145d59516e007522cd), 2026, a proof in Lean (`VC.main`, and as an equivalence `VC.density_le_nat_iff` in the library of that project). This answers Question 6.1 of the paper. The entry [P0158](../P0158/README.md) has another proof for $n = 1$ in theories without the independence property.

The same answer to the question of Guingona and Hill, as they state it, can also be derived from published results. By Theorem 5(2) of M. Pilipczuk, S. Siebertz and S. Toruńczyk, [arXiv:1705.09336v2](https://arxiv.org/abs/1705.09336v2), every class of finite graphs that is closed under subgraphs and has unbounded expansion has a formula in two single variables without a linear bound on the number of types, and there are nowhere dense classes of this kind. J. Dreier, N. Mählmann, R. McCarty, M. Pilipczuk and S. Toruńczyk, [arXiv:2607.10941v1](https://arxiv.org/abs/2607.10941v1), footnote 1, name a nowhere dense class that has no such bound for the formula $E(x; y)$ itself. The disjoint union of the graphs in a nowhere dense class has a dp-minimal theory, by Theorem 7 of H. Adler and I. Adler, [arXiv:1011.4016v1](https://arxiv.org/abs/1011.4016v1), and Theorem 1.1 of S. Braunfeld and M. C. Laskowski, [arXiv:2104.12989v3](https://arxiv.org/abs/2104.12989v3). That these theories are dp-minimal is also a theorem in the Ph.D. thesis of A. Bobkov (*Computations of Vapnik–Chervonenkis density in various model-theoretic structures*, University of California, Los Angeles, 2017). For classes of finite graphs in place of complete theories, J. Dreier, N. Mählmann and S. Toruńczyk, [arXiv:2611.08143v2](https://arxiv.org/abs/2611.08143v2), have both parts: Lemma 6.3 says that monadically dependent classes are dp-minimal, and by a remark after Conjecture 6.10 the number of types need not have a linear bound, even for nowhere dense classes. The introduction of the paper has the details. A. Chernikov and S. Starchenko, [arXiv:2606.08740v1](https://arxiv.org/abs/2606.08740v1), Proposition 6.10, use a disjoint union of regular graphs of growing degree and girth, like the example below, for another purpose: they show that a formula in a stable theory can satisfy an almost linear, but not a linear, bound in the problem of Zarankiewicz.

Other examples, with a proof in Lean, are in the project of Chernikov that is named above (`VC.Endpoint.sharp`). For every function $h \ge 1$ with $h(m) = m^{o(1)}$ there is a countable graph with an $\omega$-stable, dp-minimal theory in which the largest number of types over $m$ elements in the formula $E(x; y)$ grows faster than $m \cdot h(m)$. So in this theory, too, the formula $E(x; y)$ does not have VC-density at most $1$. The graphs there are similar to those in the proof below: they are disjoint unions of explicit finite graphs of growing degree and girth, which consist of several sheets, and every vertex is determined by its neighbours in a few of the sheets. That the theory is dp-minimal is proved in another way.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| types over $B$ in one formula, and the set $S_\varphi(B) \cap [p]$ | `Formula.typeOver`, `Formula.typesOver` |
| Definition 1.1: VC-density with respect to a partial type | `Theory.HasVCDensityLEOn` |
| dp-rank (Section 1) | `Theory.DpRankLE` |
| the formula $E(x; y)$ | `P0050.edge` |
| **Theorem 1.3**, part (ii), and dp-minimality from part (i) | **`P0050.exists_dpMinimal_not_vcDensityLE_one`** |
| **the answer to Question 1.2**, for $n = 1$ | **`P0050.not_forall_dpRankLE_one_iff`** |
| **the answer to Question 1.2**, for dp-minimal theories | **`P0050.not_forall_dpMinimal_iff`** |
| the known implication, cited after Question 1.2 | `P0050.dpRankLE_of_forall_vcDensityLE` |

Guingona and Hill define both notions in a monster model, and the dp-rank with indiscernible sequences. In Lean the conditions are required in all models of the theory, and the dp-rank is defined with patterns of formulas, as usual. The file [`Formalized/P0050/Source.lean`](../Formalized/P0050/Source.lean) contains the definitions of Guingona and Hill as they stand in their paper. It proves that they agree with those in `Challenge.lean`, it states the answers in these terms, and it proves that for $n = 0$ the two conditions are equivalent.

## The proof in Lean

The main file is [`Formalized/P0050.lean`](../Formalized/P0050.lean); the names below are files in `Formalized/P0050`. The example is the complete theory of a graph $M$. This graph is the disjoint union of finite graphs $\Gamma_d$, one for every natural number $d$. In $\Gamma_d$ every vertex has $d$ neighbours, and there is no cycle of length at most $d$.

1. *The graphs* (`Family`). They are written down explicitly. The vertices of $\Gamma_d$ are the pairs of one of $d + 1$ sheets and a permutation of a certain finite set of words, and every vertex has exactly one neighbour in each of the other sheets.
2. *There is no linear bound* (`Family`, `Transfer`). Let $B$ be the set of all vertices of $\Gamma_d$ in three of the sheets. Every vertex of $\Gamma_d$ has two neighbours in $B$. If $d \ge 4$, then there are no cycles of length four, and so these two neighbours determine the vertex. Hence there are at least $\frac{d+1}{3} |B|$ types over $B$ in the formula $E(x; y)$.
3. *Forests and strong sets* (`Potential`). A small set of vertices with large $d$ contains no cycle. A finite set $A$ of vertices is called *strong* if adding a few vertices to it does not make the difference between the number of vertices and the number of edges smaller. Every finite set lies in a strong set that is not much larger, apart from the vertices of the first graphs.
4. *Types over strong sets* (`Game`, `Count`). By an Ehrenfeucht–Fraïssé game, the truth of the formulas of quantifier rank at most $k$ with parameters in a strong set $A$ depends for a vertex $x$ only on this: is $x$ reached from an element of $A$ by a path of at most $2^k$ new vertices, and if so, from which element and by a path of which length? So if $A$ consists of the vertices of the first graphs and of $a$ further vertices, then the vertices of all other graphs have at most $C \cdot (a + 1)$ types over $A$, where $C$ depends only on $k$.
5. *The theory is dp-minimal* (`Count`, `Transfer`). A pattern of two formulas with $n$ rows and $n$ columns contains $n^2$ elements with different types over the parameters of the pattern, and these lie in a strong set for which $a$ is linear in $n$. So the size of the patterns in $M$ is bounded. One sentence says that there is a pattern of a given size, so the same bound holds in all models of the theory of $M$.
6. *The known implication* is in `Formalized/Common/DpRank.lean`.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The finite graphs | $`d`$-regular graphs without cycles of length less than $d$, whose existence is a theorem of H. Sachs and of P. Erdős and H. Sachs; every edge is subdivided once | explicit graphs, and no edge is subdivided. So the theory is not that of the paper |
| The set $B$ | all vertices of one of the graphs before the subdivision | all vertices in three sheets of one of the graphs |
| dp-minimality | theorems of K.-P. Podewski and M. Ziegler, of H. Adler and I. Adler, and of S. Braunfeld and M. C. Laskowski | the count in steps 3 to 5, without these theorems |

The following parts of the paper are not formalized: its theory is monadically stable (Theorem 1.3 (i)); it has at most $(7 + \ln |B|) |B|$ types over $B$ in the formula $E(x; y)$ (Theorem 1.3 (iii)); the two conditions in the question are not equivalent for any $n \ge 1$ (Corollary 5.1); and Section 6 on the VC-density as an infimum of exponents.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [TauCeti](https://github.com/TauCetiProject/TauCeti). The four theorems do not use `Formalized/P0050/Source.lean` and the files that are there only for its sake: `Formalized/Common/Indiscernible.lean`, `Formalized/Common/Forking.lean`, `Formalized/Common/SameType.lean`, `Formalized/Common/Monster.lean`, three files in `Formalized/Common/Monster`, and `Formalized/Vendor/TauCeti/ModelTheory/Saturation/Supplement.lean`. These files also use [PaperLib](https://github.com/google-deepmind/formal-papers); the files of PaperLib that they need are in the folder [`PaperLib`](../PaperLib), without changes. They are here because they contain the comparison with the definitions of Guingona and Hill. Mathlib, TauCeti and PaperLib are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
