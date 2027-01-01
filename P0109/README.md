# Finite central extensions of o-minimal groups are definable

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.2, and of Corollary 1.4 of the paper

> *Finite central extensions of o-minimal groups are definable*, version 2 of 30 December 2026, <https://model-theory.github.io/papers/P0109/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the two theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $M$ be an o-minimal structure, for example the field of real numbers. A group is *definable* in $M$ if its elements form a definable subset of some power $M^n$ and its multiplication is definable. Definable always means definable with parameters. Let $1 \to \Gamma \to E \to G \to 1$ be a central extension of a definable group $G$ by a finite group $\Gamma$, where $E$ is only an abstract group. When is this extension equivalent to an extension $1 \to \Gamma \to X \to G \to 1$ in which $X$ is a definable group and the homomorphism from $X$ to $G$ is definable? A. Berarducci, Y. Peterzil and A. Pillay asked this for definably connected groups $G$ (*Group covers, o-minimality, and categoricity*, Confluentes Math. 2 (2010), [arXiv:1009.5097v1](https://arxiv.org/abs/1009.5097v1), Problem 2.1): "When is $(G, \pi, M)$ (naturally) interpretable in $M$?" Here $\pi : G \to H$ is their name for the homomorphism from the extension to the given group.

For definably connected groups it was known that this is always so if $G$ is commutative (Theorem 2.9 of their article) or solvable (E. Baro and D. Palacín, [arXiv:2407.16440v2](https://arxiv.org/abs/2407.16440v2), Theorem 3.4). For many groups that are definable in o-minimal expansions of the field of real numbers it was known from the work on a conjecture of J. Milnor on the homology of Lie groups, above all from a theorem of C.-H. Sah ([Comment. Math. Helv. 61 (1986)](https://doi.org/10.1007/BF02621918), page 309). It leaves out the groups that involve one of ten simple groups of the types E and F. For the three compact ones among these the answer follows with a theorem of M. V. Borovoi ([Funct. Anal. Appl. 18 (1984)](https://doi.org/10.1007/BF01077826)); Section 1.1 of the paper explains how. I. Amrani, *The Friedlander-Milnor conjectures*, [arXiv:1511.06101v4](https://arxiv.org/abs/1511.06101v4) (preprint, 2021), states this conjecture as a theorem for all Lie groups (Theorem 1.7). From it the answer follows for all definably connected groups in such expansions.

The answer is that it is always so.

* **Central extensions.** Let $M$ be an o-minimal expansion of a dense linear order without end points, let $G$ be a group that is definable in $M$, and let $\Gamma$ be a finite commutative group. Every central extension of $G$ by $\Gamma$, as abstract groups, is equivalent to a definable one.
* **Kernels that are not central.** Let $M$ and $G$ be as before, and let $\pi$ be a homomorphism from an abstract group $E$ onto $G$ with a finite kernel. Then there are a definable group $X$, an isomorphism $\varphi : E \to X$ and a definable homomorphism $\rho : X \to G$ such that $\rho(\varphi(e)) = \pi(e)$ for all $e$ in $E$.

The group $G$ need not be definably connected.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| o-minimal structures (Section 1) | `FirstOrder.Language.IsOMinimal` |
| definable groups, definable homomorphisms (Section 2.1) | `P0109.DefinableGroup`, `P0109.DefinableMap` |
| central extensions and their equivalence (Section 1) | the definitions of Mathlib; they are explained under "Conventions" |
| **Theorem 1.2**, the answer to Question 1.1 | **`P0109.exists_equiv_definable_extension`** |
| **Corollary 1.4** | **`P0109.exists_definable_group_of_finite_kernel`** |

## The proof in Lean

The main file is [`Formalized/P0109/General/Answer.lean`](../Formalized/P0109/General/Answer.lean). It begins with a description of the proof. The names below are files and folders in `Formalized/P0109/General`.

* **The induction** (`Basic`, `Main`, `Cases`). A *tame* group is the quotient of a definable group by a definable normal subgroup without elements of finite order. By induction on the dimension it is shown for every tame group $Q$ that every central extension of $Q$ by a finite group is given by a definable cocycle, and that every abstract subgroup of finite index of a definable extension of $Q$ by a finite group is definable. By the second property the definable structure on an extension is unique.
* **Reduction** (`Groups`, `OMinimal`, `Criterion/Components`, `Solvable`, `SolvableSplitting`). One can pass to the smallest definable subgroup of finite index, and then to the quotient by a maximal definable normal solvable subgroup without elements of finite order. Every extension of such a subgroup by a finite group splits in a unique way.
* **The structure of the group** (`Structure`, `Linear`, `Field`). What is left is a group that is commutative, or that is generated by two smaller groups that commute with each other, or that has a semisimple quotient. In the last case there are a definable real closed field $F$, a semisimple Lie algebra $\mathfrak{s}$ over $F$ and a definable homomorphism from the group to $\mathrm{Aut}(\mathfrak{s})$ whose image has finite index. If $M$ is not an expansion of a field, then $F$ is constructed from the group (`Field/OfGroup`, `Field/OfNiceFamily`).
* **Commutative groups** (`Solvable`). If $\Gamma$ has $m$ elements, then the $`m`$-th power of a lift of $x$ depends only on $x$. This gives a definable section up to finitely many elements, because the group is divisible.
* **Groups that are not compact** (`Criterion`, `Noncompact`). Suppose that the Killing form of $\mathfrak{s}$ is not negative definite. Then there are definable subgroups $H$ and $K_0, \dots, K_r$ of smaller dimension, which are found with the help of parabolic subgroups, such that the $K_i$ generate the group and finitely many double cosets of $H$ and $K_i \cap K_{i+1}$ contain almost all elements. By induction the extension is definable over each of these subgroups. The definable structures on the double cosets agree, and together they give a definable structure on the whole extension.
* **Compact groups** (`Twist`, `Compact`). Suppose that the Killing form is negative definite. Fix elements $b_1, \dots, b_N$ with the product $1$, and lifts of them. A product of conjugates $x_1 b_1 x_1^{-1} \cdots x_N b_N x_N^{-1}$ then has a lift that depends only on the $x_i$. There are moves that change the $x_i$ but neither the product nor its lift, and for suitable $b_i$ they connect all tuples near $1$ with the same product. So the lift depends only on the product, and this is a section near $1$ that is a local homomorphism. The properties of the moves are proved over the field of real numbers (`Twist`), for all compact Lie algebras of a given dimension at once, and then transferred to all real closed fields. Finitely many translates of the neighbourhood of $1$ cover the group.
* **Kernels that are not central** (`FiniteKernel`). The centralizer $C$ of the kernel has finite index in $E$. It is a central extension of its image, and so it has a definable structure. This structure is unique, so the conjugation by an element of $E$ is definable on $C$, and $E$ is a union of finitely many cosets of $C$.

### Where the proof leaves the paper

The two main ideas, structures on double cosets and moves on products of conjugates, are the same.

| | In the paper | In Lean |
|---|---|---|
| Facts on definable groups: definable choice, products of $`n`$-th powers, definably simple groups, groups without elements of finite order (Facts 2.1, 2.2, 2.9, 2.10 and 6.1), commutative groups (Lemma 2.7) | cited | what is needed of them is proved. In particular, a definable real closed field is constructed from the group |
| Uniqueness of the definable structure (Lemma 2.5) | from the fact that every element is a product of a bounded number of $`n`$-th powers | in the same induction it is shown that the subgroups of finite index are definable |
| Reduction (Section 6) | the group is divided by its centre, and the definably simple factors are treated one by one | the quotient is a group of automorphisms of a semisimple Lie algebra, or the group is generated by two smaller groups that commute with each other. The induction is about tame groups |
| Killing form not negative definite (Proposition 3.4, Section 4) | three subgroups. Finitely many double cosets cover the group. They are found with the Bruhat decomposition | there can be more subgroups, and it is enough that finitely many double cosets contain almost all elements |
| Killing form negative definite (Section 5) | the moves are studied for one compact Lie group, and their properties are transferred to other real closed fields | the same for all compact Lie algebras of a given dimension at once |
| Why the moves do not change the lift | the preimage of a maximal torus is commutative | there are no maximal tori. There is a number $m$ such that $x^m$ and $y$ commute if the images of $x$ and $y$ in the quotient commute, and the moves use $`m`$-th powers |

The paper contains more. If $G$ is definably connected and definable without parameters, then the extension is given by a cocycle that is definable without parameters (Theorem 1.3). If a group has a homomorphism with a finite kernel onto a Lie group, then it is a Lie group itself, in exactly one way, such that the homomorphism is a covering map (Corollary 1.5). Theorem 1.6 is about central extensions of compact connected semisimple Lie groups with arbitrary kernels. None of these three results is formalized. The file [`Twist/Covering.lean`](../Formalized/P0109/General/Twist/Covering.lean) contains a related theorem that the two theorems here do not use, `P0109.Twist.exists_local_section`: every central extension of the group of automorphisms of a compact semisimple Lie algebra over the field of real numbers by a finite group, as abstract groups, has a section near $1$ that is a local homomorphism. There the Lie algebra is given by a bracket on a Euclidean space.

Six files in `Formalized/P0109` are loaded with the proof and not used by it: `Admissible`, `Criterion`, `DefinableCentralQuotient`, `DefinableDoubleCover`, `FiniteProduct` and `UnitQuaternions`. They belong to results on special groups, which are not a part of this repository.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) (semisimple Lie algebras, polynomials over real closed fields, group extensions) and [PaperLib](https://github.com/google-deepmind/formal-papers) (definable functions of one variable in o-minimal structures, real closed fields). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. The files in `Formalized/Vendor` are copied from TauCeti and PaperLib; among them are those on the decomposition of definable sets into cells, which come from a later version of TauCeti. The definition of o-minimal structures in `Challenge.lean` is that of PaperLib. All three projects are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
