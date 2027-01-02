# Quasi-isometry of finitely generated groups is a universal K_σ equivalence relation

This folder contains a proof in [Lean 4](https://lean-lang.org/) of two theorems of the paper

> M. Lupini, *Quasi-isometry of finitely generated groups is universal among* $K_\sigma$ *equivalence relations*, 2026, [Zenodo 24614278](https://zenodo.org/records/24614278).

They are Theorem A there and the first part of Corollary B, which follows from it. **The theorems are due to M. Lupini.** Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The theorems in Lean are those of the paper. The proof is another one**: it uses other groups, and another property distinguishes them. It is described [below](#the-proof-in-lean).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the five theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

An equivalence relation $E$ on a Polish space $X$ is $K_\sigma$ if it is, as a subset of $X \times X$, a union of countably many compact sets. A relation $E$ on $X$ is *Borel reducible* to a relation $F$ on $Y$ if there is a Borel map $f \colon X \to Y$ such that $x$ and $y$ are related by $E$ if and only if $f(x)$ and $f(y)$ are related by $F$.

Let $\mathcal G$ be the Polish space of finitely generated groups with a marked finite tuple of generators, where a tuple is identified with the one that is obtained by appending the identity. Two such groups are *quasi-isometric* if there are a map $\varphi$ between them and constants $A \ge 1$ and $B \ge 0$ with $`A^{-1} d(g, h) - B \le d(\varphi(g), \varphi(h)) \le A\, d(g, h) + B`$ for the word metrics $d$, such that every element has distance at most $B$ from the image of $\varphi$.

S. Thomas, *On the complexity of the quasi-isometry and virtual isomorphism problems for finitely generated groups* ([Groups Geom. Dyn. 2 (2008)](https://doi.org/10.4171/GGD/41)), proved that quasi-isometry is a $K_\sigma$ equivalence relation on $\mathcal G$ (Theorem 3.2). Conjecture 1.9 there says that it is a *universal* one:

* **Corollary B (1) of Lupini.** Every $K_\sigma$ equivalence relation on a Polish space is Borel reducible to quasi-isometry of finitely generated groups.
* **Theorem A of Lupini.** Let $X$ be the product of the sets $`\{0, \dots, i\}`$. There are a number $d$ and a continuous map $F$ from $X$ into the space of groups with $d$ marked generators, such that $F(x)$ and $F(y)$ are quasi-isometric if and only if the numbers $|x_i - y_i|$ are bounded. In this case there is even a bi-Lipschitz bijection between $F(x)$ and $F(y)$. In Lean $d = 5$.

C. Rosendal proved that the relation of bounded difference on $X$ is a universal $K_\sigma$ equivalence relation (see below). So Corollary B (1) follows from Theorem A, and this is its proof in the paper. In Lean both are proved from the same construction.

| In the sources | In Lean, in `Challenge.lean` |
|---|---|
| word metrics, quasi-isometries and bi-Lipschitz bijections (Thomas, Definition 1.1; Lupini, Section 1.1 and Theorem A) | `wordLength`, `wordDist`, `QuasiIsometric`, `BiLipschitzEquivalent` |
| the space $\mathcal G$ of the finitely generated marked groups (Thomas, Section 2; it goes back to R. I. Grigorchuk) | `MarkedGroup`, `MarkedGroup.withGenerators`, and the topology on `MarkedGroup` |
| $\mathcal G$ is a Polish space | `P0017.markedGroup_polishSpace` |
| quasi-isometry is an equivalence relation | `P0017.quasiIsometric_equivalence` |
| Theorem 3.2 of Thomas: this relation is $K_\sigma$ | `P0017.quasiIsometric_isSigmaCompact` |
| **Corollary B (1) of Lupini, Conjecture 1.9 of Thomas** | **`P0017.quasiIsometric_universal`** |
| **Theorem A of Lupini** | **`P0017.boundedDifference_reduction`** |

The other theorems of the paper are not formalized here, among them those on virtual isomorphism.

## The proof in Lean

The main file is [`Formalized/P0017.lean`](../Formalized/P0017.lean); the names below are files in `Formalized/P0017`. The note [*Taut loops and quasi-isometry of finitely generated groups*](https://model-theory.github.io/notes/N008/) of the same project has a proof with the groups $G_f$ below in ordinary mathematical language.

* **The groups** (`Groups`). Fix a fast growing sequence of numbers $L_j$. Let $f$ be a sequence of natural numbers with $f_j \le j + 1$. The group $G_f$ has the generators $a, b, p, q, t$. The generator $t$ commutes with $a$, $p$ and $q$, and for every $j$ the generator $b$ commutes with its conjugate by $e_j = u_j t^{L_j f_j}$. Here $u_j$ is a product of three conjugates of $a^{L_j}$ by words in $p$ and $q$, and these words are different for all factors of all $u_j$.
* **Short words need only short relations** (`Groups`). If a short word is trivial in $G_f$, then its triviality follows from the first finitely many relations. For the proof let $G'$ be the group that has only these relations. Let $a, p, q, t$ act on $G'$ by left multiplication. Let $b$ act by left multiplication on the elements whose exponent sums of $a$ and $t$ are small, and trivially on the other elements. All relations of $G_f$ hold for these permutations, and the short word never leaves the region where $b$ acts by left multiplication. Moreover, no relation with a number $j$ follows from the others: this is shown by an action on $`\mathbb Z^2 \times \{1, 2, 3\}`$.
* **Sequences with a bounded difference** (`Weight`, `Hol`, `Shear`). If $|f_j - g_j| \le D$ for all $j$, then $G_f$ and $G_g$ are bi-Lipschitz equivalent. Replace every letter $a$ in a word by $a t^m$, where the number $m$ with $|m| \le D$ depends on the position of the letter. Here a *position* is a point of a set on which $p$ and $q$ act. The three conjugating words in $u_j$ lead from a given position to three other ones, and the numbers $m$ at these three positions have the sum $g_j - f_j$. So the product $u_j t^{L_j f_j}$ becomes $u_j t^{L_j g_j}$. To find such a set one starts with a countable set and three functions with values between $-D$ and $D$ whose sum is $g_j - f_j$, for example $v$, $-v$ and $g_j - f_j$.
* **Quasi-isometric groups** (`Loops`). If $G_f$ and $G_g$ are quasi-isometric, then $g$ is bounded on every set of indices on which $f$ is bounded. The relation with the number $j$ is a loop whose length is about $4 L_j (3 + f_j)$, and it is not filled by shorter loops. If $f_j$ is small and $g_j$ is large, then $G_g$ has a loop of this kind at a scale at which all loops in $G_f$ are filled by much shorter ones, and a quasi-isometry cannot change this. Instead of fillings the proof uses functions $c$ of two points with $c(x, y) c(y, z) = c(x, z)$ for all points that are close to each other. This is the idea of the taut loops of B. H. Bowditch, *Continuously many quasiisometry classes of 2-generator groups* ([Comment. Math. Helv. 73 (1998)](https://doi.org/10.1007/s000140050053)). S. Thomas used taut loops in the same way for connected 4-regular graphs (Groups Geom. Dyn. 2 (2008), Theorem 4.6).
* **Sequences for an equivalence relation** (`Reduction`). For a $K_\sigma$ equivalence relation $E$ on a Polish space $X$ there are Borel functions that attach to every $x$ a sequence $f^x$ as above with the following properties. If $x$ and $y$ are equivalent, then $f^x - f^y$ is bounded. If they are not, then on some infinite set of indices $f^x$ is bounded and $f^y$ is not. The construction is that of C. Rosendal, *Cofinal families of Borel equivalence relations and quasiorders* ([J. Symb. Log. 70 (2005)](https://doi.org/10.2178/jsl/1129642127)), Theorem 17 and Proposition 19. Rosendal attributes Theorem 17 to A. S. Kechris and to A. Louveau and C. Rosendal. So $x \mapsto G_{f^x}$ is the reduction. Its values are groups with five marked generators. It is a Borel map because the triviality of a word depends on finitely many terms of the sequence. For the relation of bounded difference on the product of the sets $`\{0, \dots, i\}`$ the sequences are explicit (`Product`): $f^x_j = 1 + |x_i - c|$ if the number $j$ codes the pair $(i, c)$. They depend continuously on $x$, and this gives Theorem A.
* **Quasi-isometry is a** $K_\sigma$ **relation** (`KSigma`, `Space`). The pairs of groups with at most $m$ generators that have a quasi-isometry with the constant $K$ are a projection of a closed set in a compact space of triples, which consist of the two groups and a map of words.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The groups | are fundamental groups of stars of groups. The central vertex group is the product of a free abelian group and the group of a closed hyperbolic 3-manifold that maps onto a free group. One of the edge groups is the graph of a homomorphism, and the sequence is contained in the values of this homomorphism on the relators of a small cancellation presentation | have five generators and the explicit relations above. The sequence stands in exponents of the generator $t$ |
| A bounded change of the sequence | changes the homomorphism by a function that extends to a Lipschitz function on the free group | is distributed over many letters $a$, with a set of positions on which $p$ and $q$ act |
| Groups that are not quasi-isometric | are distinguished by the periods of the homomorphism, which a quasi-isometry respects up to a bounded error: coarse separation and the rigidity of patterns of geodesics recognize the parts of the group | are distinguished by the lengths of loops that are not filled by shorter ones |
| The sequences | The group of a point $x$ of the product of the sets $`\{0, \dots, i\}`$ is made from the sequence $x$ itself, and two groups are quasi-isometric if and only if the difference of the two sequences is bounded | The group of $x$ is made from another sequence $f^x$. Two groups $G_f$ and $G_g$ are compared only if the difference of $f$ and $g$ is bounded, or if one of the two sequences is bounded and the other one unbounded on a common infinite set of indices. This is enough for the sequences $f^x$ |

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) only, which is under the Apache License 2.0.

## How it was made

The proof in Lean, which is not the one of the paper, was found and written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the sources say was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
