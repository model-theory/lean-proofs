# Topological dimension is a dimension function in d-minimal expansions of ordered groups

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.3, and of Corollary 1.4 of the paper

> *Topological dimension is a dimension function in d-minimal expansions of ordered groups*, version 3 of 1 January 2027, <https://model-theory.github.io/papers/P0080/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the two theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $M$ be a structure with a dense linear order. We give $M$ the order topology and $M^n$ the product topology. The *topological dimension* of a nonempty definable set $X \subseteq M^n$ is the largest $d$ such that the projection of $X$ to some $d$ of the $n$ coordinates has nonempty interior. The empty set has the dimension $-\infty$. "Definable" always means definable with parameters.

A *dimension function* on $M$ is a function $\dim$ that assigns a natural number or $-\infty$ to every definable subset of every power of $M$ and has the following properties. The axioms go back to L. van den Dries; in this form they are Definition 1.1 of M. Fujita, *Cardinality of the sets of dimension functions in ordered structures*, [arXiv:2512.10154v2](https://arxiv.org/abs/2512.10154v2).

1. The empty set has dimension $-\infty$, the set $M$ has dimension $1$, and every point of $M$ has dimension $0$.
2. The dimension of a union $X \cup Y$ is the maximum of $\dim X$ and $\dim Y$.
3. A permutation of the coordinates does not change the dimension.
4. Let $X \subseteq M^{n+1}$ be definable, where $n \ge 1$, and let $i$ be $0$ or $1$. Let $X(i)$ be the set of all points $a$ in the projection of $X$ to $M^n$ such that the fibre of $X$ over $a$ has dimension $i$. Then $X(i)$ is definable, and the part of $X$ that lies above $X(i)$ has dimension $\dim X(i) + i$.

The structure $M$ is *definably complete* if every definable subset of $M$ has a supremum and an infimum in $M \cup \lbrace \pm\infty \rbrace$. It is *d-minimal* if it is definably complete and, in every structure that is elementarily equivalent to $M$, every definable set of elements is the union of an open set and finitely many discrete sets. This notion comes from C. Miller. All o-minimal structures are d-minimal. Another example is the ordered field of real numbers with a predicate for the powers of $2$ with integer exponents.

M. Fujita proved that a d-minimal expansion of an ordered group has at most one dimension function (Theorem 3.10 there). By the proof it can only be the topological dimension. In a [talk of 28 August 2026](https://researchmap.jp/masatofujita/presentations/54765905), slide 13, Fujita posed the open problem whether there is always exactly one. So the question is whether the topological dimension satisfies the axioms. For expansions of ordered fields this was known by A. Fornasiero, *D-minimal structures*, [arXiv:2107.04293v1](https://arxiv.org/abs/2107.04293v1), Lemma 4.5. For expansions of the ordered group of real numbers it follows from E. Walsberg, *Externally definable quotients and NIP expansions of the real ordered additive group*, [arXiv:1910.10572v3](https://arxiv.org/abs/1910.10572v3), Theorems 2.17, 10.10 and 10.16. Fujita also proved it for all definably complete expansions of ordered groups that are definably Baire and in which every definable set is a finite Boolean combination of open sets (*Constructible structures and constructible open cores*, [Arch. Math. Logic 65 (2026)](https://doi.org/10.1007/s00153-025-00989-y)).

The answer is yes.

* **Theorem 1.3.** Let $M$ be a d-minimal expansion of a densely ordered group. Then the topological dimension is a dimension function on $M$.
* **Corollary 1.4.** Every d-minimal expansion of a densely ordered group has exactly one dimension function, the topological dimension. In Lean this has the following form: a function is a dimension function on $M$ if and only if it agrees with the topological dimension on all definable sets.

The group has more than one element. It is not assumed to be commutative.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| definably complete and d-minimal structures (Section 1.1) | `P0080.DefinablyComplete`, `P0080.IsDMinimal` |
| Definition 1.2: the topological dimension | `P0080.dimTop` |
| Definition 1.1: dimension functions | `P0080.IsDimensionFunction`, with `P0080.fiber` for a fibre and `P0080.fiberDimEq` for the set $X(i)$ |
| **Theorem 1.3** | **`P0080.dimTop_isDimensionFunction`** |
| **Corollary 1.4** | **`P0080.isDimensionFunction_iff_eq_dimTop`** |

In Lean the axioms are also required for the subsets of $M^0$, which has one point. This adds only that this set has dimension $0$ and that its empty subset has dimension $-\infty$.

## The proof in Lean

The main file is [`Formalized/P0080.lean`](../Formalized/P0080.lean); the names below are files in `Formalized/P0080`. Call a definable subset of $M$ *small* if its interior is empty.

1. *A uniform bound* (`Uniform`). If one removes the isolated points of a small set, and repeats this, then nothing is left after finitely many steps. For a definable family of small sets the number of steps is bounded, by the compactness theorem. The rest of the proof uses only this and definable completeness (`Basic`).
2. *Chains* (`Chain`). The union of a definable chain of small sets is small. This is the main step, and it takes the place of the Baire category theorem. Statements like this one are known under other hypotheses, by A. Dolich and J. Goodrick, M. Fujita, P. Andújar Guerrero and A. Fornasiero; the sources are in [`formalization.yaml`](formalization.yaml). By step 1 it is enough to consider chains of closed discrete sets. Suppose that such a chain covers an interval. Order the points of the interval according to when they enter the chain, and points that enter together according to $<$. Every open subinterval has a least element for this second order. With the help of these least elements one defines two disjoint sets that are both dense in the interval. In a d-minimal structure this is impossible.
3. *Unions over small index sets* (`Union`). If the index set of a definable family of small sets is a small subset of $M$, then the union of the family is small. The same holds if the index set consists of $n$-tuples and each of the $n$ coordinate functions maps it to a small set.
4. *Boxes* (`Box`). Three statements about definable subsets of $M^n$ are proved together by induction on $n$, in a way that is similar to a proof of Fujita (*Locally o-minimal open core*, [arXiv:2111.08197v1](https://arxiv.org/abs/2111.08197v1), Lemma 3.2 and Corollary 3.5). If the union of two definable sets contains a box, then one of them does. If the union of a definable chain contains a box, then some member of the chain does. If all fibres $E_x$ of a definable set over the points $x$ of a box contain an interval, then one interval is contained in all $E_x$ with $x$ in some smaller box. Among the steps 1 to 5, the last statement here is the only place where the group is used: one compares the lengths of intervals. For closed bounded sets, the step from intervals of a fixed length to a box is due to A. Dolich, C. Miller and C. Steinhorn (*Structures having o-minimal open core*, Trans. Amer. Math. Soc. 362 (2010), 2.8(2)).
5. *The axioms* (`Dimension`). Axiom 2 follows from step 4, and so does axiom 4 for $i = 1$. For $i = 0$ one has to show that the small fibres of a set $X$ can cover an interval only if one more coordinate of the points below them runs through an interval. This follows from steps 3 and 4.
6. *Uniqueness* (`Unique`). Let $\dim$ be any dimension function. It has the value $1$ on intervals and a value of at most $0$ on small sets. To see this, one computes the dimension of a set of pairs in two ways, from its fibres over the first coordinate and over the second one. For intervals one also needs the group, because translations do not change the dimension. So $\dim$ agrees with the topological dimension on the definable subsets of $M$, and by axiom 4 on all definable sets.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Definable families and chains | indexed by any definable set | indexed by $M$, by a definable subset of $M$, or by all $`n`$-tuples |
| Step 2: the two dense sets | defined with the two closest predecessors of a point, one on each side | defined with least elements of open intervals |
| Step 3 | uses the group, to compare the distances between the points of a discrete set | from local to global, without the group. Call a point bad if, for every open interval $I$ around it, the union of the sets with index in $I$ is not small. The set of the bad points is small and has no isolated points, so it is empty |
| Step 4 | for a length $r$ one chooses $\varepsilon$ with $2\varepsilon < r$ | this is not needed |
| Step 5 | projections to some of the coordinates | the cylinders over them, which are again sets of $`n`$-tuples |
| Step 6 | cited from Fujita | proved; the proof for discrete sets is not that of Fujita |

Section 7 of the paper is not formalized. It shows that the group cannot be left out, because some d-minimal expansion of a dense linear order has no dimension function (Theorem 7.1), but that no group is needed for d-minimal expansions of the ordered set of real numbers (Theorem 7.7). The remarks of the paper are not formalized either, nor the consequence that definable maps do not raise the topological dimension.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [TauCeti](https://github.com/TauCetiProject/TauCeti), both under the Apache License 2.0. The file `Formalized/Common/DefinableMap.lean` has a calculus in which Lean finds the proofs that sets are definable.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
