# Uniform local character over finite sets in NTP₂ theories

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorems, 1.2 and 1.4, and of Corollary 1.3 of the paper

> *Uniform local character over finite sets in NTP₂ theories*, version 3 of 1 January 2027, <https://model-theory.github.io/papers/P0103/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the five theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A complete theory $T$ is simple if and only if dividing has local character: every type in finitely many variables over a set $B$ does not divide over some subset $C$ of $B$ with at most $|T|$ elements. For finite sets $B$ this says nothing, unless the bound does not depend on $B$. A. Chernikov and C. Jiang ([arXiv:2605.18123v1](https://arxiv.org/abs/2605.18123v1), Section 9) define such a property. A formula $`\varphi(x;y)`$ has **ULCFS**, uniform local character over finite sets, if for every $k$ there are a finite set $\Delta$ of formulas and a number $n$ with the following property. For every finite set $B$ and every complete $`\varphi`$-type $p$ over $B$ there is a set $C \subseteq B$ with at most $n$ elements such that no formula $`\varphi(x;b)`$ in $p$ divides over $C$ inside $B$. This means that there is no $`\Delta(C)`$-indiscernible sequence $`b=b_0,\dots,b_{n-1}`$ in $B$ along which the formulas $`\varphi(x;b_i)`$ are $k$-inconsistent, that is, no $k$ of them have a common solution. It has **strong ULCFS** if this is true even for sequences that need not lie in $B$. A theory has one of these properties if all formulas have it. Conjecture 9.17 of Chernikov and Jiang says:

> If φ(x, y) is NTP₂ (or even T is NTP₂), then φ(x, y) satisfies ULCFS. If φ(x, y) is resilient (or even T is resilient), then φ(x, y) satisfies strong ULCFS.

They proved this for NIP formulas and for formulas without the tree property, and they proved the converse: formulas with ULCFS are NTP₂, and formulas with strong ULCFS are resilient. Resilient theories were introduced by I. Ben Yaacov and Chernikov ([arXiv:1207.0289v2](https://arxiv.org/abs/1207.0289v2), Definition 4.8).

**Theorem 1.2.** For every complete theory $T$ the following are equivalent.

1. $T$ is NTP₂.
2. $T$ is resilient.
3. $T$ has strong ULCFS.
4. $T$ has ULCFS.
5. All formulas $`\varphi(x;y)`$ in which $x$ is a single variable have ULCFS for $k=2$.

So the conjecture is true for theories. That NTP₂ theories are resilient is a theorem of Chernikov, which is public as a [proof in Lean](https://github.com/archernikov/ntp2-resilience); the proof here contains a copy of it.

**Corollary 1.3.** Let $A$ be a set with $`\ell \ge 1`$ elements, and consider families of consistent sets of at most $k$ formulas $`\varphi(x;a)`$ with $a \in A$ such that for any two of these sets there are a formula $`\varphi(x;a)`$ in the first one and a formula $`\varphi(x;a')`$ in the second one without a common solution. Let $`f_\varphi(k,\ell)`$ be the largest size of such a family, for all sets $A$ with $`\ell`$ elements. A complete theory is NTP₂ if and only if for every formula $`\varphi(x;y)`$ there is a number $d$ such that for every $k$ the function $`\ell \mapsto f_\varphi(k,\ell)`$ is bounded by a constant multiple of $`\ell^d`$. Chernikov and Jiang conjectured the bounds for NTP₂ theories (the last statement of their Conjecture 9.25), and they proved that a theory with such bounds is NTP₂ (Proposition 9.21(1)).

**Theorem 1.4.** There are a complete theory and a formula $`\varphi(x;y)`$ that does not have ULCFS for $k=2$, although the formula $`\varphi(x;y_1) \wedge \dots \wedge \varphi(x;y_t)`$ is resilient for every $t$.

So both statements of the conjecture are false for single formulas.

**Also proved by others.** A. Chernikov has also proved these answers, in a project with the same title: [*Uniform local character over finite sets in NTP₂ theories*](https://github.com/archernikov/ulcfs/tree/e24b3f58ace069e09e5ec96b68018b409dd36d2a), 2027, a proof in Lean. There the five conditions of Theorem 1.2 are equivalent, too (`ULCFS.theory`). There is also an atomic formula $`\varphi(x;y)`$ in two single variables that has neither ULCFS nor strong ULCFS for any $k \ge 2$, although the formula $`\varphi(x;y_1) \wedge \dots \wedge \varphi(x;y_t)`$ is NTP₂ and resilient for every $t \ge 1$ (`ULCFS.counterexample`). Corollary 1.3 is also among the theorems in the files of that project (`TupleTheory.equivalences`). The end of Section 1.4 of the paper compares the proofs.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| **Theorem 1.2**: the conjecture for theories, and the answer to Problem 9.5 of Chernikov and Jiang | **`P0103.tfae_ntp2_resilient_ulcfs`** |
| Corollary 1.3 | `P0103.ntp2_iff_polynomial_bounds` |
| **Theorem 1.4**, with the bound of Proposition 5.8 | **`P0103.exists_resilient_formula_not_ulcfs`** |
| Conjecture 9.17 is false for single formulas: the first statement | `P0103.not_forall_ntp2_formula_ulcfs` |
| Conjecture 9.17 is false for single formulas: the second statement | `P0103.not_forall_resilient_formula_strong_ulcfs` |
| ULCFS and strong ULCFS for $k$ | `Theory.HasULCFSFor`, `Theory.HasStrongULCFSFor` |
| $`\Delta(C)`$-indiscernible sequences; $`(\Delta,n,k)`$-dividing over $C$ inside $B$ | `IsIndiscernibleFor`, `Formula.DividesInside` |
| NTP₂ and resilient theories | `Theory.IsNTP2`, `Theory.IsResilient` |
| $`\varphi(x;y_1) \wedge \dots \wedge \varphi(x;y_t)`$ | `Formula.conjCopies` |
| the bounds in Corollary 1.3 | `Theory.HasPolynomialBound` |

In Lean the tuples lie in arbitrary models of the theory and not in a monster model. The file [`Formalized/P0103/OneModel.lean`](../Formalized/P0103/OneModel.lean) shows that for complete theories one model is enough, and that sets $B$ and $C$ of elements, in place of sets of tuples, give the same notions.

## The proof in Lean

The main file is [`Formalized/P0103.lean`](../Formalized/P0103.lean); the names below are files in `Formalized/P0103`, unless another folder is named.

**Theories.** The main step is that NTP₂ theories have strong ULCFS (`Strong`).

* Let $T$ be NTP₂, and let $`\varphi(x;y)`$ and $k$ be given. NTP₂ theories are resilient (`Formalized/Common/ResilienceTransfer.lean`, with the copied files in `Formalized/Vendor/NTP2Resilience`). By compactness there is a finite test for dividing, that is, a finite set $\Delta$ and a number $m$, such that among any $r$ formulas $`\varphi(x;b_i)`$ with a common solution there is one that does not divide over the parameters of the others by this test.
* A tuple $c$ *protects* $b$ if $`\varphi(x;b)`$ does not divide over the entries of $c$ by this test. This is expressed by a formula $`\psi(c;b)`$ (`Definable`). If $`\varphi(x;b)`$ divides over a set, then $`\psi(z;b)`$ divides over this set as well. Indeed, if $c$ protects many terms of a sequence along which $`\varphi`$ is inconsistent, then by Ramsey's theorem (`Ramsey`) some of these terms form a sequence that is indiscernible enough over $c$, and $c$ does not protect its first term.
* If $`\varphi(x;y)`$ does not have strong ULCFS for $k$, then a combinatorial argument with the lemma of Sauer and Shelah (`Selection`) gives for every $d$ tuples $`c_0,\dots,c_{d-1}`$ and for every set $S$ of indices a tuple $`b_S`$ such that $`c_i`$ protects $`b_S`$ for $i \notin S$, and $`\varphi(x;b_S)`$ divides over the tuples $`c_i`$ with $i \in S$.
* So $`\psi(c_i;b_S)`$ is true for $i \notin S$, and $`\psi(z;b_S)`$ divides over the tuples $`c_i`$ with $i \in S$. In an NTP₂ theory the size of such patterns is bounded (`Formalized/Common/SetsPattern.lean`). This is a finite form of a theorem of I. Kaplan and P. Simon ([arXiv:1707.05087v2](https://arxiv.org/abs/1707.05087v2), Corollary 4.7).

Conversely, a theory that is not NTP₂ has a formula $`\varphi(x;y)`$ with a single variable $x$ and an array of parameters whose paths are consistent and whose rows are $2$-inconsistent (`Formalized/Common/NTP2OneVariable.lean`, `TwoInconsistent`), and such a formula does not have ULCFS for $k=2$ (`Converse`). Corollary 1.3 is in `Counting`.

**The formula without ULCFS.** Its variable $x$ stands for the elements of a free group $F$.

* The basis of $F$ is a directed graph $V$ without closed walks of length at most $4$, and for every $n$ there is a finite set of vertices in which any $n$ vertices have a common in-neighbour (`Digraph`).
* A parameter $y$ consists of a vertex $v$ and a coset $D$ of a certain subgroup, and $`\varphi(x;y)`$ says that $x$ belongs to a set $`Q_y`$ that contains $D$ (`Words`, `Hulls`, `Convex`). Multiplication by powers of a vertex $w$ fixes certain parameters that belong to the out-neighbours of $w$, and it moves a parameter that belongs to $w$ to infinitely many others whose sets are pairwise disjoint. Hence $`\varphi(x;y)`$ does not have ULCFS (`Structure`, `Example`).
* Finitely many sets $`Q_y`$ have a common point if any two of them do (`Helly`). Among many sets $`Q_y`$ with a common point there is one that contains a nonempty set which is defined from a few of the others (`Median`, `Pairs`). By a general criterion both together imply that all conjunctions $`\varphi(x;y_1) \wedge \dots \wedge \varphi(x;y_t)`$ are resilient (`Criterion`).
* For these conjunctions the families in Corollary 1.3 have at most $`t\ell(t\ell+1)`$ members, for all $k$ (`Types`).

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Tuples that protect many elements (Lemma 3.4) | a random tuple, by the minimax theorem of von Neumann | tuples that are chosen one after the other; the elements that were not protected so far get more weight |
| The pattern (Proposition 3.5) | infinite | of every finite size |
| Resilient theories have strong ULCFS | does not need that NTP₂ theories are resilient | uses it, for the bound for the size of the patterns |
| The tree property of the second kind with $k=2$ and a single variable $x$, and both directions of Corollary 1.3 | cited | proved |
| The directed graph (Lemma 5.1) | a disjoint union of finite graphs | one infinite graph; vertices and arrows are defined in the same way |
| Sets that are defined from a few parameters (Lemma 5.4) | the median of three subtrees | one of three sets that are defined by paths; the proof uses the prefix order on the free group |
| The conjunctions are resilient (Proposition 5.7) | in a monster model | a statement on finitely many pairs of parameters is proved in the example itself and then transferred to all models |

Not formalized are the explicit exponent in the proof of Corollary 1.3, and the remarks of the paper on theories with several sorts and on Problems 9.12 and 9.30(2) of Chernikov and Jiang.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers), and it contains a part of [ntp2-resilience](https://github.com/archernikov/ntp2-resilience) by A. Chernikov. The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. The part of ntp2-resilience and some lemmas of TauCeti are copied to `Formalized/Vendor`. All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean, except for the copied files, was written by AI agents as well, and so were the statement file and this text. The files that are copied from ntp2-resilience were written by another AI agent, according to the metadata of that project. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
