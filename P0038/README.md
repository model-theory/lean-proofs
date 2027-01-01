# Noncommutative groups with a homogeneous pregeometry

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.2, of Theorems 1.3, 1.4 and 1.5 and of Proposition 4.8 of the paper

> *Noncommutative groups with a homogeneous pregeometry*, contributed by Yawara Ishida and Kota Takeuchi, hexagon:2612.12377v1, <https://hexagonmath.org/2612.12377>.

The main theorem answers a question of T. Hyttinen, O. Lessmann and S. Shelah (*Interpreting groups and fields in some nonelementary classes*, J. Math. Log. 5 (2005), [arXiv:math/0406481v1](https://arxiv.org/abs/math/0406481v1), Question 1.12): *Are there non-classical groups?* The answer is yes, in every infinite cardinality. The question goes on: *And if there are, can they arise in the model-theoretic contexts we consider in this paper?* This second question is open, and nothing is claimed about it here.

**The statements in Lean are those of the paper. The proof that such a group exists is not the one of the paper, and the proofs of Theorems 1.4 and 1.5 differ from those of the paper in some places**; the differences are listed [below](#where-the-proof-leaves-the-paper). The construction of the countable group in the proof follows a note of the same project, *Non-classical groups from universal fields of fractions*, version 2 of 1 January 2027, <https://model-theory.github.io/notes/N006/>; Section 9 of the note says where the proof in Lean is different.

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the eight theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. For the main theorem and the answer to the question the first 150 lines of the file are enough. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A *pregeometry* on a set $`X`$ is a map $`\mathrm{cl}`$ from the subsets of $`X`$ to the subsets of $`X`$ with the following properties of the linear span in a vector space, for all $`A \subseteq X`$ and $`x, y \in X`$.

* $`A \subseteq \mathrm{cl}(A) = \mathrm{cl}(\mathrm{cl}(A))`$.
* The set $`\mathrm{cl}(A)`$ is the union of the sets $`\mathrm{cl}(A_0)`$ for all finite subsets $`A_0`$ of $`A`$.
* If $`x`$ is in $`\mathrm{cl}(A \cup \lbrace y \rbrace)`$, but not in $`\mathrm{cl}(A)`$, then $`y`$ is in $`\mathrm{cl}(A \cup \lbrace x \rbrace)`$.

As in a vector space there are *bases*, that is, sets with the closure $`X`$ in which no element is in the closure of the other ones, and all bases have the same cardinality, the *dimension*.

An infinite group $`G`$ is *non-classical* if it is not abelian and if there is a pregeometry $`\mathrm{cl}`$ on $`G`$ whose dimension is the cardinality of $`G`$ such that, for every finite set $`A \subseteq G`$ and all $`x, y \in G \setminus \mathrm{cl}(A)`$, some automorphism of the group $`G`$ preserves $`\mathrm{cl}`$, fixes $`A`$ pointwise and maps $`x`$ to $`y`$. A vector space of infinite dimension over the field of rational numbers, with the linear span as the closure, has all these properties except that it is abelian.

**Theorem 1.** Let $`\kappa`$ be an infinite cardinal, for example $`\aleph_0`$. There are a group $`G`$ of cardinality $`\kappa`$ that is not abelian and a pregeometry $`\mathrm{cl}`$ on $`G`$ of dimension $`\kappa`$ with the following properties.

1. For every finite set $`A \subseteq G`$ and all $`x, y \in G \setminus \mathrm{cl}(A)`$ there is an automorphism of $`G`$ that fixes $`A`$ pointwise and maps $`x`$ to $`y`$.
2. Every automorphism of $`G`$ preserves $`\mathrm{cl}`$.
3. The closure of the empty set is $`\lbrace 1 \rbrace`$, and any two elements of $`G`$ other than $`1`$ are conjugate. Moreover, $`G`$ is simple, torsion-free and divisible.

So for every infinite cardinal $`\kappa`$ there is a non-classical group of cardinality $`\kappa`$.

The other theorems are about first-order model theory, in the language of groups. An uncountable group is *quasi-minimal* if every subset that is definable with parameters is countable or has a countable complement. H. Maesono wondered whether quasi-minimal groups are abelian ([*On quasi-minimal ω-stable groups*](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1555-11.pdf), RIMS Kôkyûroku 1555 (2007), page 70), and T. Gogacz and K. Krupiński conjectured it (*On regular groups and fields*, J. Symb. Log. 79 (2014), [arXiv:1211.3852v1](https://arxiv.org/abs/1211.3852v1), Conjecture 1). A group $`C`$ is *regular* if it is sufficiently saturated and has a *generic type*: a complete type $`p`$ over $`C`$ in one variable $`x`$ that contains the formula $`x \ne c`$ for every $`c \in C`$, that is invariant under all automorphisms, and such that for every small set $`B \subseteq C`$ and every $`a \in C`$ either $`a`$ realizes $`p|_B`$, or $`p|_B`$ implies $`p|_{B \cup \lbrace a \rbrace}`$. Here $`p|_B`$ is the set of all formulas in $`p`$ with parameters from $`B`$. A. Pillay and P. Tanović asked whether regular groups are abelian (*Generic stability, regularity, and quasiminimality*, 2011, [arXiv:0912.1115v2](https://arxiv.org/abs/0912.1115v2), Section 3).

**Theorem 2.** Let $`G`$ be a countable non-classical group.

* $`G`$ has an elementary extension of cardinality $`\aleph_1`$ that is a quasi-minimal group.
* Every sufficiently saturated elementary extension of $`G`$ is a regular group. It has only one generic type, and this type is definable over the empty set and generically stable. (`Challenge.lean` explains the last two notions.)

These extensions contain a copy of $`G`$, so they are not abelian. By Theorem 1 there is such a group $`G`$. **So quasi-minimal groups need not be abelian, and regular groups need not be abelian.**

The last two theorems are about the constructions in the paper. A group $`G`$ is *locally indicable* if every nontrivial finitely generated subgroup of $`G`$ has an infinite cyclic quotient. By theorems of Hughes and of A. Jaikin-Zapirain and D. López-Álvarez, the group algebra $`\mathbb{Q}[G]`$ of such a group is contained in a canonical division ring $`D_G`$, its *Hughes-free* division ring. A *derivation* is a map $`\delta`$ from $`G`$ to a vector space over $`D_G`$ with $`\delta(gh) = \delta(g) + g\,\delta(h)`$ for all $`g, h \in G`$. The *closure* of a subset $`A`$ of $`G`$ is the set of all $`g \in G`$ such that every derivation that vanishes on $`A`$ vanishes at $`g`$.

For a group $`Q`$ the paper constructs a larger group $`Q^+`$. Let $`\Phi`$ be the free group on the set of all triples $`\lambda = (A, x, y)`$ of a finite set $`A \subseteq Q`$ and two elements $`x, y`$ of $`Q`$ outside of the closure of $`A`$. The group $`Q^+`$ is generated by copies $`Q_u = \lbrace q_u : q \in Q \rbrace`$ of $`Q`$, for $`u \in \Phi`$, with the relations of these groups and the relations $`f_u = f_{u\lambda}`$ for $`f`$ in the closure of $`A`$, and $`y_u = x_{u\lambda}`$. For a set $`S`$ let $`Q_0(S)`$ be the free group with the basis $`S`$, let $`Q_{n+1}(S) = Q_n(S)^+`$, and let $`G(S)`$ be the union of these groups.

**Theorem 3.** Let $`S \subseteq T`$ be infinite sets. Then $`G(S)`$ is, in a natural way, an elementary subgroup of $`G(T)`$, in the language of groups. If $`T`$ is uncountable, then the closure of every element of $`G(T)`$ other than $`1`$ has the cardinality of $`T`$, and $`G(T)`$ is not quasi-minimal.

For a subgroup $`H`$ of $`G`$ let $`I_H`$ be the augmentation ideal of $`\mathbb{Q}[H]`$, which is spanned by the elements $`h - 1`$. The *torsion* of a $`\mathbb{Q}[G]`$-module $`N`$ is the kernel of the map $`N \to D_G \otimes_{\mathbb{Q}[G]} N`$.

**Theorem 4.** Let $`G`$ be a locally indicable group and $`H`$ a subgroup of $`G`$ with the closure $`H'`$. Then the torsion of the $`\mathbb{Q}[G]`$-module $`I_G / \mathbb{Q}[G] I_H`$ is $`\mathbb{Q}[G] I_{H'} / \mathbb{Q}[G] I_H`$. In particular, $`G`$ is *$`L^2`$-subgroup rigid*. This was a conjecture of Jaikin-Zapirain (*Free groups are $`L^2`$-subgroup rigid*, J. Eur. Math. Soc., 2026, [arXiv:2403.09515v2](https://arxiv.org/abs/2403.09515v2), Conjecture 4), who proved it for free groups and finitely generated subgroups $`H`$. It was also known for free groups over every field (L. V. H. Le, *Free groups are subgroup rigid over every field*, 2026, [hexagon:2612.04132v1](https://hexagonmath.org/2612.04132)), for finitely generated torsion-free virtually free-by-cyclic groups (A. Jaikin-Zapirain, M. Kudlinska and P. Sánchez-Peralta, [arXiv:2606.31774v2](https://arxiv.org/abs/2606.31774v2), Theorem 7.7) and, under an assumption on Hughes-free division rings, for locally indicable groups that have a free normal subgroup with an amenable quotient (P. Wang, [arXiv:2612.32295v1](https://arxiv.org/abs/2612.32295v1), Theorem 1.1).

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| **Theorem 1.2** (Theorem 1) | **`P0038.exists_group_with_homogeneous_pregeometry`** |
| the answer to the question of Hyttinen, Lessmann and Shelah | **`P0038.exists_nonclassical`** |
| **Theorem 1.3** (Theorem 2), with the last statement of Proposition 2.5 | **`P0038.extensions_of_nonclassical`** |
| Conjecture 1 of Gogacz and Krupiński is false (Section 1.3) | `P0038.exists_quasiMinimal_not_comm` |
| the answer to the question of Pillay and Tanović (Section 1.3) | `P0038.exists_regular_not_comm` |
| **Theorem 1.4** (Theorem 3) | **`P0038.gGroup_elementaryEmbedding`** |
| **Proposition 4.8** (Theorem 3) | **`P0038.gGroup_not_quasiMinimal`** |
| **Theorem 1.5** (Theorem 4) | **`P0038.subgroup_rigid`** |
| pregeometries, bases, dimension (Section 1.2) | `P0038.IsPregeometry`, `P0038.IsBasis`, `P0038.HasDimension` |
| non-classical groups (Definition 1.1) | `P0038.Nonclassical` |
| quasi-minimal groups (Section 1.1) | `P0038.QuasiMinimal` |
| sufficiently saturated groups, global types (Section 2.3) | `P0038.Saturated`, `P0038.IsGlobalType`, `P0038.Realizes` |
| strongly regular pairs, generic types and regular groups (Definition 2.4) | `P0038.IsGenericType`, `P0038.Regular` |
| types that are definable over the empty set or generically stable (Definition 2.4) | `P0038.DefinableOverEmpty`, `P0038.GenericallyStable` |
| locally indicable groups, Hughes-free division rings (Section 3.2, Fact 3.1) | `P0038.LocallyIndicable`, `P0038.IsHughesFree` |
| derivations and the closure (Section 3.3, Definition 3.2) | `P0038.IsDerivation`, `P0038.hughesClosure` |
| the group $`Q^+`$ (Section 4.3) | `P0038.Triple`, `P0038.Plus`, `P0038.Plus.copy` |
| the groups $`Q_n(S)`$ and $`G(S)`$ (Section 4.4) | `P0038.QGroup`, `P0038.GGroup`, `P0038.GGroup.of` |
| the torsion of a module, and the left ideal $`\mathbb{Q}[G] I_H`$ (Section 1.7) | `P0038.IsTorsion`, `P0038.augIdeal` |

In the statement file a formula $`\varphi(x)`$ with parameters in $`C`$ is given by the set of all elements that satisfy it. So a type over $`C`$ is a set of definable subsets of $`C`$, and that a formula follows from another one means that one set is contained in the other. "Sufficiently saturated" means $`\mu`$-saturated and strongly $`\mu`$-homogeneous for an uncountable cardinal $`\mu`$, and the theorems hold for every such $`\mu`$; small sets are those with fewer than $`\mu`$ elements.

The paper defines the closure for locally indicable groups. In the statement file it is defined for every group $`G`$, with the derivations for all Hughes-free division rings of $`\mathbb{Q}[G]`$. For a locally indicable group there is only one such division ring, and the definitions agree; the library proves this (`P0038.exists_ringHom`, `P0038.mem_hughesClosure_iff_of_isHughesFree`). The paper proves that all groups $`Q_n(S)`$ are locally indicable. This is **not** proved in Lean, and Theorem 3 does not need it. If one of these groups had no Hughes-free division ring, then the closure of every subset of it would be the whole group; by the paper this does not happen. Theorem 4 holds for every Hughes-free division ring $`D_G`$ of $`\mathbb{Q}[G]`$; that there is one for every locally indicable group is a theorem from the literature, which is not proved in Lean either.

### What others have proved

(See Section 1.4 of the paper for the details and the sources.) Non-classical groups are the exceptional case in theorems of Hyttinen, Lessmann and Shelah and of K. Kangas on groups and fields that are interpreted by structures outside of first-order logic. If $`G`$ is non-classical, then any two elements of $`G/Z(G)`$ other than $`1`$ are conjugate, $`G/Z(G)`$ is torsion-free and divisible, and the theory of $`G`$ has the strict order property. L. Haykazyan proved that a group with a locally modular homogeneous pregeometry is abelian. The two questions on first-order model theory were known to be equivalent (S. Moconja; Haykazyan): there is a quasi-minimal group that is not abelian if and only if there is such a regular group. The way from a homogeneous pregeometry to a generically stable regular type is close to a theorem of Pillay and Tanović. K. Zh. Kudaibergenov proved that every group can be embedded into a group that is not abelian and has a homogeneous pregeometry in a weaker sense: one of the axioms of a pregeometry is relaxed, or the homogeneity is (*On groups carrying homogeneous weakened pregeometries*, Siberian Adv. Math. 30 (2020)).

Some steps of the proofs were known, too. In the proof of Theorem 3 a closed subgroup $`F`$ and an element $`x`$ outside of $`F`$ generate the free product of $`F`$ and an infinite cyclic group. This is a lemma of D. Kielak and M. Linton on groups whose group ring is contained in a division ring (*Virtually free-by-cyclic groups*, Geom. Funct. Anal. 34 (2024), [arXiv:2302.11500v3](https://arxiv.org/abs/2302.11500v3), Lemma 3.2), after an observation of J. Peterson and A. Thom (*Group cocycles and the ring of affiliated operators*, Invent. Math. 185 (2011), [arXiv:0708.4327v2](https://arxiv.org/abs/0708.4327v2), Lemma 4.3). In the proof of Theorem 1 the condition on additive maps that describes the division rings comes from a criterion for universal fields of fractions, which in a homological form is due to A. Jaikin-Zapirain ([*An explicit construction of the universal division ring of fractions of E⟨⟨x₁, …, x_d⟩⟩*](https://doi.org/10.4171/jca/47), J. Comb. Algebra 4 (2020), Theorem 1.1).

Whether the results of this entry are new is not known.

### What is not part of this entry

* The second question of Hyttinen, Lessmann and Shelah, whether non-classical groups can arise in stable homogeneous models or in excellent classes. It is open.
* The other properties of the groups $`G(S)`$ in Theorem 4.5 of the paper: that they are locally indicable, that $`S`$ is independent, that the closure operator is a pregeometry of dimension $`|S|`$ in which the closure of the empty set is $`\lbrace 1 \rbrace`$, that any two elements other than $`1`$ are conjugate, and that $`G(S)`$ is simple, torsion-free and divisible. So the group of Theorem 1 is not claimed to be one of the groups $`G(S)`$. (Of Theorem 4.5 the library proves that $`G(S)`$ has the cardinality of $`S`$ and is not abelian, that all automorphisms preserve the closure, and that $`G(S)`$ is homogeneous: if $`x`$ and $`y`$ are outside of the closure of the finite set $`A`$, then some automorphism fixes $`A`$ pointwise and maps $`x`$ to $`y`$. See `P0038.mk_gGroup`, `P0038.exists_mul_ne_gGroup`, `P0038.image_hughesClosure` and `P0038.GGroup.exists_mulEquiv`.)
* The good groups of the paper (Theorem 4.1 and Sections 6 to 9).
* Remarks 2.6 and 4.9, and Remark 2.7 in its general form; see [More in the library](#more-in-the-library).

## The proof in Lean

The main file is [`Formalized/P0038.lean`](../Formalized/P0038.lean); the names below are folders and files in `Formalized/P0038`. The explanations in the files also name some files that are not here, because nothing in this entry needs them.

**One countable group.**

1. *The closure* (`Group/Closure`). Let $`G`$ be a group, $`D`$ a division ring of characteristic zero, and $`\gamma`$ a homomorphism from $`G`$ to the multiplicative group of $`D`$ whose image generates $`D`$. A *derivation* is a map $`c : G \to D`$ with $`c(xy) = c(x) + \gamma(x)\, c(y)`$. An element is in the closure of $`A`$ if every derivation that vanishes on $`A`$ vanishes at this element. This is a form of linear dependence, and so it is a pregeometry.
2. *One step* (`Group/Type`, `Amalgam`). Let $`A \subseteq G`$ be finite with the closure $`F`$, and let $`x`$ and $`y`$ be outside of $`F`$. If the pair $`(G, D)`$ is *good*, then there is an isomorphism from the subgroup generated by $`F`$ and $`x`$ to the subgroup generated by $`F`$ and $`y`$ that is the identity on $`F`$ and maps $`x`$ to $`y`$, and it extends to the generated division subrings. Two copies of $`G`$ are amalgamated along this isomorphism. The new group has to belong to a good pair again, and the closure must not change on the old group.
3. *The division ring of the new group* (`Field`). It is constructed from two copies of $`D`$ over a common division subring, and it plays the role of the universal field of fractions of their coproduct. To see that the new pair is good, one has to carry along all division rings that arise from $`D`$ when bimodules with an action of $`G`$ are added, one after another (`Frame`). They play the role of the universal fields of fractions of tensor rings. In Lean these division rings are characterized by properties of additive maps. For example, a division ring $`L`$ that is generated by $`P`$ and $`Q`$ belongs to the coproduct of $`P`$ and $`Q`$ over $`E`$ if every left $`E`$-linear map $`L \to L`$ is the sum of a left $`P`$-linear and a left $`Q`$-linear one. That they exist follows from a theorem on Sylvester matrix rank functions on algebras over a field, by which every such function comes from a homomorphism to a von Neumann regular ring. Its proof in Lean is copied from another project (see [Libraries](#libraries)).
4. *The union* (`Group/Round`, `Group/Stages`, `Group/Main`). The group is the union of a sequence of good pairs that begins with an infinite cyclic group (`Amalgam/Cyclic`). Every step extends countably many partial isomorphisms and adds an element that is independent of the old group. So the partial isomorphisms grow to automorphisms of the union, and the dimension becomes infinite.
5. *Conjugacy* (`Group/Further`, `OneClass`). For $`a \ne 1`$ and $`b`$ outside of the closure of $`a`$, the element $`bab^{-1}`$ is outside of this closure, too. So the centre is trivial, and by homogeneity any two elements other than $`1`$ are conjugate. It follows by elementary group theory that the group is simple, torsion-free and divisible.

**All infinite cardinalities** (`Cardinalities`, `Invariant`, `Existence`). The countable group has elementary extensions $`N`$ of all infinite cardinalities $`\kappa`$ that contain an independent set with $`\kappa`$ elements, for the closure operator that belongs to the generic type, and that have enough automorphisms. An element $`x`$ is outside of the closure of $`A`$ if and only if it lies in all sets $`X`$ that are definable with parameters from $`A`$ and satisfy $`XX = N`$. So all automorphisms preserve this closure operator.

**The quasi-minimal group** (`BackForth`, `Copies`, `Chain`, `QuasiMinimal`). It is the union of a chain of $`\omega_1`$ copies of $`G`$ in which every copy is a proper closed subset of all later ones.

**The regular groups** (`LargeSets`, `GenericType`, `Unique`). A subset $`X`$ of $`G`$ that is definable with parameters $`b`$ contains the complement of the closure of $`b`$ if and only if $`XX = G`$. So this property is expressed by a formula in $`b`$. The formulas $`\varphi(x)`$ with parameters in $`C`$ such that every element of $`C`$ is a product of two elements that satisfy $`\varphi`$ form the generic type of $`C`$.

**The groups $`G(S)`$** (`Hughes`, `Plus`, `GroupsOnSets`). A bijection of sets gives an isomorphism of the groups $`Q_n(S)`$, and isomorphisms preserve the closure. Every element of $`Q_n(T)`$ depends only on finitely many elements of $`T`$, its support, and for a finite subset $`B`$ of $`T`$ and an infinite subset $`S`$ there is an injection of $`S \cup B`$ into $`S`$ that fixes any given finite subset of $`S`$. Two general properties of the closure are needed: it is monotone for subgroups (a Hughes-free division ring of the group algebra of $`G`$ contains one for every subgroup), and if $`x`$ is in the closure of $`A`$ in a directed union of subgroups, then this holds already in one of them (`Hughes/Ultraproduct`; otherwise one takes an ultraproduct of derivations). With this it follows by induction on $`n`$ that the groups $`Q_n(S)`$ are embedded into the groups $`Q_n(T)`$, and that the closure of $`Q_n(T)`$ extends that of $`Q_n(S)`$ (`Plus/Functor`, `Plus/Stages`). That $`Q`$ is embedded into $`Q^+`$ follows from the fact that the closure $`F`$ of $`A`$ and an element $`x`$ outside of $`F`$ generate the free product of $`F`$ and an infinite cyclic group (`Hughes/FreeProduct`), and from HNN extensions. That $`G(S)`$ is an elementary subgroup is the criterion of Tarski and Vaught, as in the paper (`Plus/Elementary`). For Proposition 4.8 one needs a Hughes-free division ring for free groups (`Hughes/FreeGroup`), which comes from the pairs $`(G, D)`$ in the proof of Theorem 1.

**Subgroup rigidity** (`Rigid`, `Rigidity`). Let $`G`$ be locally indicable and $`D`$ a Hughes-free division ring of $`\mathbb{Q}[G]`$. By a theorem of Gräter there is a linear order on $`G`$, invariant under multiplication from the left, such that $`D`$ acts on the space of all functions $`G \to \mathbb{Q}`$ with well-ordered support. This theorem is proved here in another way.

1. *The order* (`Rigid/Order`). By compactness there is a left-invariant order such that for every nontrivial finitely generated subgroup $`K`$ there is a nontrivial homomorphism $`h : K \to \mathbb{R}`$ for which $`h(k) > 0`$ implies $`k > 1`$.
2. *Expansions* (`Rigid/Independent`, `Rigid/Expansion`). For such a homomorphism $`h`$ the elements of the division subring that is generated by $`K`$ have expansions as series with real exponents. This uses that the crossed product of the division ring of the kernel with a free abelian group has common multiples, which is shown by counting dimensions.
3. *Tame pairs* (`Rigid/Tame`, `Rigid/Inverse`). One considers pairs of an element $`d`$ of $`D`$ and an operator on the space of functions. A pair is *tame* if it is a rational number, or, inductively, if the coefficients of its expansions are tame. Sums, products and inverses of tame pairs are tame, and if $`d = 0`$, then the operator is $`0`$. So every element of $`D`$ belongs to exactly one tame pair, and $`D`$ acts on the space of functions. This also shows that two Hughes-free division rings are isomorphic (`Rigid/Action`).

The rest is the proof of the paper (`Rigid/Closed`, `Rigidity`).

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Theorem 1.2: the division ring | the Hughes-free division ring of a locally indicable group, from the literature (Fact 3.1) | constructed together with the group; it is not used or claimed that the group is locally indicable |
| Theorem 1.2: one step | many copies of the group are glued along a tree, for all partial isomorphisms at the same time | two copies are amalgamated, for one partial isomorphism after the other |
| Theorem 1.2: control over the new groups | with the homology of groups and Betti numbers over the division rings (Sections 5 to 9) | with extension properties of modules and bimodules over the division rings |
| Theorem 1.2: uncountable groups | the same construction, which begins with a free group with $`\kappa`$ generators | elementary extensions of the countable group, as in Remark 2.7 |
| Theorem 1.3 (a) | a chain of abstract copies of $`G`$ | the whole chain lies in one large elementary extension of $`G`$ |
| Theorem 1.3 (b), only one generic type | the generic type consists of the formulas whose solutions have all elements as products | two generic types have a common realization over every small set, for every saturated group |
| Theorem 1.4: $`Q_n(S)`$ is a subgroup of $`Q_n(T)`$, and the closure of the larger group extends that of the smaller one | from the theory of good groups (Lemma 4.6 and Theorem 4.1) | because the construction is a functor on infinite sets and injections, and all elements have finite supports |
| Theorem 1.5: the Hughes-free division ring is unique | from the literature (Fact 3.1, Hughes) | proved |
| Theorem 1.5: the division ring acts on formal series | from the literature (Fact 5.1, Gräter) | proved, with tame pairs |

We claim nothing about the novelty of the arguments that are not in the paper.

### More in the library

The following results are proved without a hypothesis as well, but they are not compared: Lemma 2.1 and Proposition 2.5 of the paper for every group with a homogeneous pregeometry (`P0038.IsHomogeneousPregeometry.compl_subset_iff_mul_eq_univ`, `P0038.regular_extension`); for every non-classical group there is an elementarily equivalent one of each infinite cardinality (`P0038.IsNonclassical.exists_isNonclassical`), and some regular groups are themselves non-classical (`P0038.exists_isNonclassical_isRegularGroup`), both from Remark 2.7; no elementary extension of a group that is not abelian is both quasi-minimal and $`\aleph_1`$-saturated (`P0038.not_isSaturated_of_isQuasiMinimal`); and the theory of a non-classical group has the strict order property, which was known (`P0038.IsNonclassical.not_isNSOP`).

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers), which are under the Apache License 2.0. The file of PaperLib that it needs is in the folder [`PaperLib`](../PaperLib), without changes. Parts of other files of TauCeti and PaperLib are copied to `Formalized/Vendor`, and two short definitions of TauCeti, the symbols and the language of groups, are repeated in the statement file.

The theorem on Sylvester matrix rank functions is copied from the project [math](https://github.com/clareLab/math) of clareLab (commit `5b9b74b10407`, batch B0177): 34 files in [`Formalized/Vendor/ClareLabMath`](../Formalized/Vendor/ClareLabMath), under the MIT licence, of which the folder has a copy. Every file says where it comes from and what was changed.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. (The files in `Formalized/Vendor` are copied from other projects.) Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
