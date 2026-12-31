# Noncommutative groups with a homogeneous pregeometry

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.2, and of Theorem 1.3 of the paper

> *Noncommutative groups with a homogeneous pregeometry*, contributed by Yawara Ishida and Kota Takeuchi, hexagon:2612.12377v1, <https://hexagonmath.org/2612.12377>.

The main theorem answers a question of T. Hyttinen, O. Lessmann and S. Shelah (*Interpreting groups and fields in some nonelementary classes*, J. Math. Log. 5 (2005), [arXiv:math/0406481v1](https://arxiv.org/abs/math/0406481v1), Question 1.12): *Are there non-classical groups?* The answer is yes, in every infinite cardinality. The question goes on: *And if there are, can they arise in the model-theoretic contexts we consider in this paper?* This second question is open, and nothing is claimed about it here.

**The statements in Lean are those of the paper. The proof that such a group exists is not the one of the paper**; the differences are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the five theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. For the main theorem and the answer to the question the first half of the file is enough. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A *pregeometry* on a set $X$ is a map $\mathrm{cl}$ from the subsets of $X$ to the subsets of $X$ with the following properties of the linear span in a vector space, for all $A \subseteq X$ and $x, y \in X$.

* $A \subseteq \mathrm{cl}(A) = \mathrm{cl}(\mathrm{cl}(A))$.
* The set $\mathrm{cl}(A)$ is the union of the sets $`\mathrm{cl}(A_0)`$ for all finite subsets $`A_0`$ of $A$.
* If $x$ is in $\mathrm{cl}(A \cup \lbrace y \rbrace)$, but not in $\mathrm{cl}(A)$, then $y$ is in $\mathrm{cl}(A \cup \lbrace x \rbrace)$.

As in a vector space there are *bases*, that is, sets with the closure $X$ in which no element is in the closure of the other ones, and all bases have the same cardinality, the *dimension*.

An infinite group $G$ is *non-classical* if it is not abelian and if there is a pregeometry $\mathrm{cl}$ on $G$ whose dimension is the cardinality of $G$ such that, for every finite set $A \subseteq G$ and all $x, y \in G \setminus \mathrm{cl}(A)$, some automorphism of the group $G$ preserves $\mathrm{cl}$, fixes $A$ pointwise and maps $x$ to $y$. A vector space of infinite dimension over the field of rational numbers, with the linear span as the closure, has all these properties except that it is abelian.

**Theorem 1.** Let $\kappa$ be an infinite cardinal, for example $`\aleph_0`$. There are a group $G$ of cardinality $\kappa$ that is not abelian and a pregeometry $\mathrm{cl}$ on $G$ of dimension $\kappa$ with the following properties.

1. For every finite set $A \subseteq G$ and all $x, y \in G \setminus \mathrm{cl}(A)$ there is an automorphism of $G$ that fixes $A$ pointwise and maps $x$ to $y$.
2. Every automorphism of $G$ preserves $\mathrm{cl}$.
3. The closure of the empty set is $\lbrace 1 \rbrace$, and any two elements of $G$ other than $1$ are conjugate. Moreover, $G$ is simple, torsion-free and divisible.

So for every infinite cardinal $\kappa$ there is a non-classical group of cardinality $\kappa$.

The other theorems are about first-order model theory, in the language of groups. An uncountable group is *quasi-minimal* if every subset that is definable with parameters is countable or has a countable complement. H. Maesono wondered whether quasi-minimal groups are abelian ([*On quasi-minimal ω-stable groups*](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1555-11.pdf), RIMS Kôkyûroku 1555 (2007), page 70), and T. Gogacz and K. Krupiński conjectured it (*On regular groups and fields*, J. Symb. Log. 79 (2014), [arXiv:1211.3852v1](https://arxiv.org/abs/1211.3852v1), Conjecture 1). A group $C$ is *regular* if it is sufficiently saturated and has a *generic type*: a complete type $p$ over $C$ in one variable $x$ that contains the formula $x \ne c$ for every $c \in C$, that is invariant under all automorphisms, and such that for every small set $B \subseteq C$ and every $a \in C$ either $a$ realizes $`p|_B`$, or $`p|_B`$ implies $`p|_{B \cup \lbrace a \rbrace}`$. Here $`p|_B`$ is the set of all formulas in $p$ with parameters from $B$. A. Pillay and P. Tanović asked whether regular groups are abelian (*Generic stability, regularity, and quasiminimality*, 2011, [arXiv:0912.1115v2](https://arxiv.org/abs/0912.1115v2), Section 3).

**Theorem 2.** Let $G$ be a countable non-classical group.

* $G$ has an elementary extension of cardinality $`\aleph_1`$ that is a quasi-minimal group.
* Every sufficiently saturated elementary extension of $G$ is a regular group. It has only one generic type, and this type is definable over the empty set and generically stable. (`Challenge.lean` explains the last two notions.)

These extensions contain a copy of $G$, so they are not abelian. By Theorem 1 there is such a group $G$. **So quasi-minimal groups need not be abelian, and regular groups need not be abelian.**

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| **Theorem 1.2** (Theorem 1) | **`P0038.exists_group_with_homogeneous_pregeometry`** |
| the answer to the question of Hyttinen, Lessmann and Shelah | **`P0038.exists_nonclassical`** |
| **Theorem 1.3** (Theorem 2), with the last statement of Proposition 2.5 | **`P0038.extensions_of_nonclassical`** |
| Conjecture 1 of Gogacz and Krupiński is false (Section 1.3) | `P0038.exists_quasiMinimal_not_comm` |
| the answer to the question of Pillay and Tanović (Section 1.3) | `P0038.exists_regular_not_comm` |
| pregeometries, bases, dimension (Section 1.2) | `P0038.IsPregeometry`, `P0038.IsBasis`, `P0038.HasDimension` |
| non-classical groups (Definition 1.1) | `P0038.Nonclassical` |
| quasi-minimal groups (Section 1.1) | `P0038.QuasiMinimal` |
| sufficiently saturated groups, global types (Section 2.3) | `P0038.Saturated`, `P0038.IsGlobalType`, `P0038.Realizes` |
| strongly regular pairs, generic types and regular groups (Definition 2.4) | `P0038.IsGenericType`, `P0038.Regular` |
| types that are definable over the empty set or generically stable (Definition 2.4) | `P0038.DefinableOverEmpty`, `P0038.GenericallyStable` |

In the statement file a formula $\varphi(x)$ with parameters in $C$ is given by the set of all elements that satisfy it. So a type over $C$ is a set of definable subsets of $C$, and that a formula follows from another one means that one set is contained in the other. "Sufficiently saturated" means $\mu$-saturated and strongly $\mu$-homogeneous for an uncountable cardinal $\mu$, and the theorems hold for every such $\mu$; small sets are those with fewer than $\mu$ elements.

### What others have proved

(See Section 1.4 of the paper for the details and the sources.) Non-classical groups are the exceptional case in theorems of Hyttinen, Lessmann and Shelah and of K. Kangas on groups and fields that are interpreted by structures outside of first-order logic. If $G$ is non-classical, then any two elements of $G/Z(G)$ other than $1$ are conjugate, $G/Z(G)$ is torsion-free and divisible, and the theory of $G$ has the strict order property. L. Haykazyan proved that a group with a locally modular homogeneous pregeometry is abelian. The two questions on first-order model theory were known to be equivalent (S. Moconja; Haykazyan): there is a quasi-minimal group that is not abelian if and only if there is such a regular group. The way from a homogeneous pregeometry to a generically stable regular type is close to a theorem of Pillay and Tanović.

Whether the results of this entry are new is not known.

### What is not part of this entry

* The second question of Hyttinen, Lessmann and Shelah, whether non-classical groups can arise in stable homogeneous models or in excellent classes. It is open.
* Theorem 1.4 and Proposition 4.8, on the groups $G(S)$ that the paper constructs for all infinite sets $S$.
* Theorem 1.5, by which every locally indicable group is $L^2$-subgroup rigid.
* Remarks 2.6 and 4.9, and Remark 2.7 in its general form; see [More in the library](#more-in-the-library).

## The proof in Lean

The main file is [`Formalized/P0038.lean`](../Formalized/P0038.lean); the names below are folders and files in `Formalized/P0038`. The explanations in the files also name some files that are not here, because nothing in this entry needs them.

**One countable group.**

1. *The closure* (`Group/Closure`). Let $G$ be a group, $D$ a division ring of characteristic zero, and $\gamma$ a homomorphism from $G$ to the multiplicative group of $D$ whose image generates $D$. A *derivation* is a map $c : G \to D$ with $`c(xy) = c(x) + \gamma(x)\, c(y)`$. An element is in the closure of $A$ if every derivation that vanishes on $A$ vanishes at this element. This is a form of linear dependence, and so it is a pregeometry.
2. *One step* (`Group/Type`, `Amalgam`). Let $A \subseteq G$ be finite with the closure $F$, and let $x$ and $y$ be outside of $F$. If the pair $(G, D)$ is *good*, then there is an isomorphism from the subgroup generated by $F$ and $x$ to the subgroup generated by $F$ and $y$ that is the identity on $F$ and maps $x$ to $y$, and it extends to the generated division subrings. Two copies of $G$ are amalgamated along this isomorphism. The new group has to belong to a good pair again, and the closure must not change on the old group.
3. *The division ring of the new group* (`Field`). It is constructed from two copies of $D$ over a common division subring, and it plays the role of the universal field of fractions of their coproduct. To see that the new pair is good, one has to carry along all division rings that arise from $D$ when bimodules with an action of $G$ are added, one after another (`Frame`). They play the role of the universal fields of fractions of tensor rings. In Lean these division rings are characterized by properties of additive maps. For example, a division ring $L$ that is generated by $P$ and $Q$ belongs to the coproduct of $P$ and $Q$ over $E$ if every left $E$-linear map $L \to L$ is the sum of a left $P$-linear and a left $Q$-linear one. That they exist follows from a theorem on Sylvester matrix rank functions on algebras over a field, by which every such function comes from a homomorphism to a von Neumann regular ring. Its proof in Lean is copied from another project (see [Libraries](#libraries)).
4. *The union* (`Group/Round`, `Group/Stages`, `Group/Main`). The group is the union of a sequence of good pairs that begins with an infinite cyclic group (`Amalgam/Cyclic`). Every step extends countably many partial isomorphisms and adds an element that is independent of the old group. So the partial isomorphisms grow to automorphisms of the union, and the dimension becomes infinite.
5. *Conjugacy* (`Group/Further`, `OneClass`). For $a \ne 1$ and $b$ outside of the closure of $a$, the element $bab^{-1}$ is outside of this closure, too. So the centre is trivial, and by homogeneity any two elements other than $1$ are conjugate. It follows by elementary group theory that the group is simple, torsion-free and divisible.

**All infinite cardinalities** (`Cardinalities`, `Invariant`, `Existence`). The countable group has elementary extensions $N$ of all infinite cardinalities $\kappa$ that contain an independent set with $\kappa$ elements, for the closure operator that belongs to the generic type, and that have enough automorphisms. An element $x$ is outside of the closure of $A$ if and only if it lies in all sets $X$ that are definable with parameters from $A$ and satisfy $XX = N$. So all automorphisms preserve this closure operator.

**The quasi-minimal group** (`BackForth`, `Copies`, `Chain`, `QuasiMinimal`). It is the union of a chain of $`\omega_1`$ copies of $G$ in which every copy is a proper closed subset of all later ones.

**The regular groups** (`LargeSets`, `GenericType`, `Unique`). A subset $X$ of $G$ that is definable with parameters $b$ contains the complement of the closure of $b$ if and only if $XX = G$. So this property is expressed by a formula in $b$. The formulas $\varphi(x)$ with parameters in $C$ such that every element of $C$ is a product of two elements that satisfy $\varphi$ form the generic type of $C$.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Theorem 1.2: the division ring | the Hughes-free division ring of a locally indicable group, from the literature (Fact 3.1) | constructed together with the group; it is not used or claimed that the group is locally indicable |
| Theorem 1.2: one step | many copies of the group are glued along a tree, for all partial isomorphisms at the same time | two copies are amalgamated, for one partial isomorphism after the other |
| Theorem 1.2: control over the new groups | with the homology of groups and Betti numbers over the division rings (Sections 5 to 9) | with extension properties of modules and bimodules over the division rings |
| Theorem 1.2: uncountable groups | the same construction, which begins with a free group with $\kappa$ generators | elementary extensions of the countable group, as in Remark 2.7 |
| Theorem 1.3 (a) | a chain of abstract copies of $G$ | the whole chain lies in one large elementary extension of $G$ |
| Theorem 1.3 (b), only one generic type | the generic type consists of the formulas whose solutions have all elements as products | two generic types have a common realization over every small set, for every saturated group |

We claim nothing about the novelty of the arguments that are not in the paper.

### More in the library

The following results are proved without a hypothesis as well, but they are not compared: Lemma 2.1 and Proposition 2.5 of the paper for every group with a homogeneous pregeometry (`P0038.IsHomogeneousPregeometry.compl_subset_iff_mul_eq_univ`, `P0038.regular_extension`); for every non-classical group there is an elementarily equivalent one of each infinite cardinality (`P0038.IsNonclassical.exists_isNonclassical`), and some regular groups are themselves non-classical (`P0038.exists_isNonclassical_isRegularGroup`), both from Remark 2.7; no elementary extension of a group that is not abelian is both quasi-minimal and $`\aleph_1`$-saturated (`P0038.not_isSaturated_of_isQuasiMinimal`); and the theory of a non-classical group has the strict order property, which was known (`P0038.IsNonclassical.not_isNSOP`).

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers), which are under the Apache License 2.0. The file of PaperLib that it needs is in the folder [`PaperLib`](../PaperLib), without changes. Parts of other files of TauCeti and PaperLib are copied to `Formalized/Vendor`, and two short definitions of TauCeti, the symbols and the language of groups, are repeated in the statement file.

The theorem on Sylvester matrix rank functions is copied from the project [math](https://github.com/clareLab/math) of clareLab (commit `5b9b74b10407`, batch B0177): 34 files in [`Formalized/Vendor/ClareLabMath`](../Formalized/Vendor/ClareLabMath), under the MIT licence, of which the folder has a copy. Every file says where it comes from and what was changed.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. (The files in `Formalized/Vendor` are copied from other projects.) Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
