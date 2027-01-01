# Finitely axiomatizable ω-categorical supersimple theories from alternating forms

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.4, of Theorems 1.2, 1.3 and 7.1, of Corollary 1.5 and of Propositions 6.4 and 6.5 of the paper

> *Finitely axiomatizable ω-categorical supersimple theories from alternating forms*, anonymath:JMVPDMB1VR2Bv1, <https://anonymath.ai/papers/JMVPDMB1VR2B>.

They answer the question with which the paper begins: a finitely axiomatizable ω-categorical theory can be simple, and so a conjecture of D. Macpherson is false.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the ten theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A theory is *finitely axiomatizable* if some sentence has the same models, and it is *ω-categorical* if it has an infinite model and any two of its countably infinite models are isomorphic. The theory of dense linear orders without endpoints has both properties, and there the order excludes finite models. D. Macpherson conjectured in 1991 that every finitely axiomatizable ω-categorical theory has the strict order property ([*Finite axiomatizability and theories with trivial algebraic closure*](https://doi.org/10.1305/ndjfl/1093635744), Notre Dame J. Form. Log. 32 (1991), Conjecture 1.1). This was known in special cases; see Section 8.1 of the paper. Simple theories do not have the strict order property. D. Lippel wrote in 2005 that it was not known whether there are simple theories among the complete, finitely axiomatizable ω-categorical ones ([*Finitely axiomatizable ω-categorical theories and the Mazoyer hypothesis*](https://doi.org/10.2178/jsl/1120224723), J. Symb. Log. 70 (2005), abstract). There are such theories, and so the conjecture is false.

Let $F$ be a finite field and let $n, m \ge 0$. An $(n, m)$-*space* is a vector space $V$ over $F$ with $n$ alternating bilinear forms $`B_1, \dots, B_n`$ and $m$ linear functionals $`f_1, \dots, f_m`$. We consider the spaces that satisfy

(S) for all $`a_1, \dots, a_n \in V`$ and $`l_1, \dots, l_m \in F`$, not all $0$, there is an $x \in V$ with $`B_1(x, a_1) + \dots + B_n(x, a_n) + l_1 f_1(x) + \dots + l_m f_m(x) \ne 0`$.

Let $`T_{n,m}`$ be the set of all sentences that are true in all infinite $(n, m)$-spaces with (S).

**Main theorem** (Theorem 1.4 of the paper). The theory $`T_{n,m}`$ is complete, ω-categorical, supersimple of SU-rank one and one-based. It is finitely axiomatizable or pseudofinite, but not both, according to the following table.

| | $m = 0$ | $m \ge 1$ |
|---|---|---|
| $n = 0$ | pseudofinite | pseudofinite |
| $n = 1$ | pseudofinite | **finitely axiomatizable** |
| $n \ge 2$ | **finitely axiomatizable** | **finitely axiomatizable** |

In the finitely axiomatizable cases the axioms say that $V \ne 0$ is an $(n, m)$-space that satisfies (S). So the axioms need not say that $V$ is infinite. Moreover, $`T_{n,m}`$ has quantifier elimination, algebraic closure is linear span, and independence is linear independence (Propositions 3.2 and 4.3 and Corollary 3.3).

**A graph** (Theorem 1.2). Let $\Gamma$ be the graph whose vertices are all finite sets of natural numbers, and in which two different sets $X$ and $Y$ are joined by an edge if and only if $X \cap Y$ has an odd number of elements. The theory of $\Gamma$ is finitely axiomatizable, ω-categorical, supersimple of SU-rank one and one-based.

**A group** (Theorem 1.3). Let $p$ be an odd prime, let $M$ be the nonabelian group of order $p^3$ and exponent $p^2$, and let $M(\omega)$ be the central product of countably infinitely many copies of $M$ over its centre. The group $M(\omega)$ is not pseudofinite. Its theory is finitely axiomatizable, ω-categorical, supersimple of SU-rank one and one-based.

This theorem answers a question of D. Macpherson and K. Tent, whether all infinite central products of this kind are pseudofinite ([*Omega-categorical pseudofinite groups*](https://arxiv.org/abs/2403.17684v1), J. Symb. Log. (2025), Question 2.15). The theories are one-based, and so they also refute a conjecture of T. de Piro, B. Kim and J. Young, by which no one-based ω-categorical theory is finitely axiomatizable (B. Kim, [abstract](http://math.univ-lyon1.fr/~wagner/simpleton.html) of a talk at the workshop Simpleton 2002).

**The other two parts of this question** (Proposition 6.4). Let $M(r)$ be the central product of $r$ copies of $M$ over its centre. The group $M(\omega)$ does not satisfy the limit theory of the groups $M(r)$, which consists of all sentences that are true in $M(r)$ for all but finitely many $r$. And $M(\omega)$ is not smoothly approximated: it is not the union of an increasing sequence of finite homogeneous subgroups. So the answer to the question is no in all its parts.

**Baudisch's groups** (Corollary 1.5 and Proposition 6.5). Let $p$ be an odd prime and $n \ge 2$. A. Baudisch constructed a generic countable group $D(n)$ of exponent $p$ in which all commutators lie in a central subgroup of order $p^n$ ([arXiv:1406.2964](https://arxiv.org/abs/1406.2964v1)), and asked for an easier axiomatization of its theory. This theory is finitely axiomatizable. It is ω-categorical, not pseudofinite, supersimple of SU-rank one and one-based.

**Independence in the groups** (Proposition 6.5). In the models of the theories of $M(\omega)$ and of $D(n)$ let $\langle S \rangle$ be the subgroup that is generated by $S$ and by the centre. Then $A$ and $B$ are independent over $C$ if and only if $\langle A \cup C \rangle \cap \langle B \cup C \rangle = \langle C \rangle$. Moreover, $\langle S \rangle$ is the algebraic closure of $S$; this is not written down in the proposition.

**Forms in more variables, and infinitely many forms** (Theorem 7.1). Let $V$ and $W$ be vector spaces over $F$ and let $k \ge 2$. An alternating $k$-linear map $C : V^k \to W$ is *generic* if $V$ is infinite and if for every finite subspace $A$ of $V$ every alternating $(k-1)$-linear map from $A^{k-1}$ to $W$ has the form $C(x, \cdot)$ for some $x \in V$. For $k = 2$ and $W = F^n$ this is the same as $n$ alternating forms on an infinite space that satisfy (S). Let $1 \le w \le \infty$. The theory of all generic maps for which $W$ has dimension $w$ is finitely axiomatizable if and only if $k = 2$ and $2 \le w < \infty$, and it is pseudofinite if and only if $k = 2$ and $w = 1$. So the main theorem does not extend to forms in three or more variables or to infinitely many forms.

An example with short axioms (Proposition 5.3 of the paper) is almost the graph. Let $R(X, Y)$ say that $X \cap Y$ has an odd number of elements, now also for $X = Y$. The theory of the finite sets of natural numbers with this relation has three axioms, where `⊕` is the exclusive "or".

```text
∀ x y, R(x, y) → R(y, x)
∀ x y, ∃! z, ∀ t, R(t, z) ↔ (R(t, x) ⊕ R(t, y))
∀ a, ∃ x, R(x, x) ⊕ R(x, a)
```

The first two axioms describe a vector space over the field with two elements with a nondegenerate symmetric bilinear form. In a finite space the third one is false, by linear duality. The library contains this example (`Formalized/P0128/Parity.lean`), but it is not one of the compared theorems.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| **Theorem 1.4**, with Proposition 3.2 | **`P0128.theory_of_spaces`** |
| a finitely axiomatizable ω-categorical theory can be simple (the question of Lippel in Section 1.1) | `P0128.exists_finitely_axiomatizable_simple` |
| Conjecture 1.1 (Macpherson) is false | `P0128.not_forall_strictOrderProperty` |
| the first part of Corollary 3.3, and Proposition 4.3 | `P0128.independent_iff` |
| Theorem 1.2 | `P0128.theory_of_graph` |
| Theorem 1.3 | `P0128.theory_of_group` |
| Proposition 6.4 | `P0128.not_approximated_by_finite_central_products` |
| Corollary 1.5, with the first part of Proposition 6.5 for the groups $D(n)$ | `P0128.theory_of_baudisch_group` |
| the second part of Proposition 6.5 | `P0128.independent_iff_of_group` |
| Theorem 7.1 | `P0128.theory_of_generic_maps` |
| finitely axiomatizable, ω-categorical and pseudofinite theories, the strict order property (Sections 1.1, 1.2 and 1.4) | `P0128.FinitelyAxiomatizable`, `P0128.OmegaCategorical`, `P0128.Pseudofinite`, `P0128.StrictOrderProperty` |
| simple and supersimple theories, theories of SU-rank one, one-based theories (Section 4.1) | `P0128.Simple`, `P0128.Supersimple`, `P0128.SURankOne`, `P0128.OneBased` |
| dividing and independence (Section 4.1), algebraic closure (Section 3) | `P0128.Divides`, `P0128.Forks`, `P0128.Independent`, `P0128.acl` |
| $(n, m)$-spaces with (S) and the theory $`T_{n,m}`$ (Section 1.4), and their language (Section 2.1) | `P0128.IsSpace`, `P0128.spaceTheory`, `P0128.mixedLang` |
| the graph $\Gamma$ (Section 1.1) and the central products $M(\omega)$ and $M(r)$ (Sections 1.2 and 6.2) | `P0128.graphStructure`, `P0128.IsCentralProduct`, `P0128.IsFiniteCentralProduct` |
| limit theory and smooth approximation (Section 6.2) | `P0128.centralProductLimitTheory`, `P0128.IsSmoothlyApproximated`, `P0128.IsHomogeneous` |
| the groups $D(n)$ (Section 6.3) | `P0128.InBaudischClass`, `P0128.IsBaudischGroup` |
| generic alternating maps, their languages and their theories (Section 7.1) | `P0128.IsGenericMap`, `P0128.altLang`, `P0128.mapStructure`, `P0128.genericTheory`, `P0128.sortsLang`, `P0128.twoSortedStructure`, `P0128.infiniteGenericTheory` |

In the definition of one-based theories, the algebraic closures are taken in the model itself and not in its extension by imaginary elements. This is a stronger condition than the usual one, which follows from it by the criterion in Section 4.1 of the paper. For example, the theory of an equivalence relation with infinitely many infinite classes satisfies only the usual one.

If $W$ has infinite dimension, then $(V, W, C)$ is a structure with two sorts. In Mathlib a structure has only one sort. As usual, its elements are those of the disjoint union of $V$ and $W$, there is a predicate for the elements of $V$, and a function that is given an argument from the wrong sort takes $0$ in its place. This does not change the meaning of finitely axiomatizable and of pseudofinite.

### What others have proved

Most of these structures are known from the work of others, and so are some of their properties (Sections 1.5 and 8.2 of the paper). A counterexample to the conjecture of Macpherson is among them: for the theories of the groups $D(n)$ in the first point, with $n \ge 2$, only the finite axiomatization was missing.

* A. Baudisch constructed a countable group $D(n)$ for every odd prime $p$ and every $n \ge 1$ and proved that its theory is ω-categorical and supersimple of SU-rank one. The description of independence in $D(n)$ by subgroups is proved there, too ([arXiv:1406.2964v1](https://arxiv.org/abs/1406.2964v1), Theorem 5.1). The quotient of $D(n)$ by its centre, with the forms that are given by the commutator, is the countable model of $`T_{n,0}`$ over the field with $p$ elements. Macpherson and Tent proved that $D(n)$ is not pseudofinite for $n \ge 2$, and they remarked that $D(n)$ is one of the groups that A. B. Apps constructed in 1983. The group $M(\omega)$ belongs to the family of Apps, too, and its theory was known to be ω-categorical.
* Results of N. Harman and A. Snowden on spaces with several forms contain the countable model of $`T_{n,m}`$, its homogeneity, its ω-categoricity and its quantifier elimination, for all finite fields of odd characteristic.
* C. Milliet proved that $`T_{1,0}`$ is complete, ω-categorical and supersimple of SU-rank one and has quantifier elimination ([*Definable envelopes in groups having a simple theory*](https://hal.science/hal-00657716v2), J. Algebra 492 (2017), appendix).
* The space that belongs to the graph $\Gamma$ is one of the spaces with a bilinear form that M. Kamsma studies, and so it was known that its theory is simple and ω-categorical. I. Kaplansky proved that it is, up to isomorphism, the only space of countably infinite dimension over the field with two elements with a nondegenerate symmetric bilinear form $b$ for which no $a$ satisfies $b(x, x) = b(x, a)$ for all $x$; see J. P. Labute ([*Demuškin groups of rank ℵ₀*](https://doi.org/10.24033/bsmf.1640), Bull. Soc. Math. France 94 (1966), Proposition 11). H. West noted that this space is not pseudofinite, because finite spaces with a nondegenerate form do contain such an $a$, and that no order is involved ([answer on MathOverflow](https://mathoverflow.net/a/377442), 2020). T. Bar-On and N. Nikolov wrote down first-order axioms for spaces of this kind, and used them to show that there are $2^\mu$ such spaces in every uncountable dimension $\mu$ ([arXiv:2309.04007v3](https://arxiv.org/abs/2309.04007v3), proof of Theorem 13).
* For a field with a prime number of elements, Proposition 10 of the article of Labute shows that $`T_{1,1}`$ has only one countable model up to isomorphism. If this number is an odd prime $p$, then this model is the space that belongs to the group $M(\omega)$.
* A. Chernikov and N. Hempel proved for a single form in three or more variables, that is, for $k \ge 3$ and $w = 1$ in Theorem 7.1, that the theory is not pseudofinite ([arXiv:2412.19921v3](https://arxiv.org/abs/2412.19921v3), Proposition 2.20).
* For the field with two elements and $n \ge 1$ the countable model of $`T_{n,0}`$ comes from another group of Apps, which has the exponent $4$ ([*On ℵ₀-categorical class two groups*](https://doi.org/10.1016/0021-8693%2883%2990164-3), J. Algebra 82 (1983), Theorem C): it is the quotient of this group by its centre, again with the forms that are given by the commutator. They satisfy (S) because of Property 3.1 there and Lemma 2.1 of the paper. The paper does not say this.
* A. Ivanov and K. Majcher consider the central products $G(\omega; K)$ of infinitely many copies of a finite group $G$ of nilpotency class $2$ over a central subgroup $K$ that contains all commutators ([*Nice enumerations of ω-categorical groups*](https://doi.org/10.1080/00927870802620134), Comm. Algebra 37 (2009)). The group $M(\omega)$ is one of them. By Proposition 2.3 of the first version of the article ([arXiv:math/0611515v1](https://arxiv.org/abs/math/0611515v1)), $G(\omega; K)$ with names for the elements of $K$ is smoothly approximable in the sense of the definition there. This is another notion than the usual one in Proposition 6.4: the condition on types in this definition is about lists of all elements of a finite substructure, and the one in the usual definition is about all tuples of its elements. A [later version](https://web.archive.org/web/20120712182522/http://www.math.uni.wroc.pl/~ivanov/Maj14gr.pdf) has the usual definition, and it asks on page 9 whether $G(\omega; K)$ is a reduct of a smoothly approximable structure.

Whether the results of this entry are new is not known.

### What is not part of this entry

* The second part of Corollary 3.3, on the independence property.
* Proposition 5.3, on the three axioms above.
* More groups for which the answer to the question of Macpherson and Tent is no (Remark 6.6).

## The proof in Lean

The main file is [`Formalized/P0128.lean`](../Formalized/P0128.lean); the names below are files in `Formalized/P0128`. The main file explains the proof for spaces without functionals over a field with a prime number of elements. The same proof is then carried out for all spaces, in the files `Functionals`, `FunctionalCopies`, `MixedLanguage`, `MixedTheory`, `Spaces`, `SpacesForking` and `Pseudofinite`. Some explanations name files that are not here, because the theorems of this entry do not need them.

* **One axiom gives infinitely many** (`Functionals`). Let $A$ be a finite subspace of an infinite space $V$ that satisfies (S). For all linear maps $`g_1, \dots, g_n`$ from $A$ to $F$ and all $`s_1, \dots, s_m \in F`$ there is an $x \in V$ with $`B_i(x, a) = g_i(a)`$ for all $a \in A$ and all $i$, and with $`f_j(x) = s_j`$ for all $j$. Otherwise some linear functional would vanish on all these families of values, and its coefficients would contradict (S).
* **The axiom excludes finite models.** By (S) the map that sends $`(a_1, \dots, a_n, l_1, \dots, l_m)`$ to $`\sum_i B_i(\cdot, a_i) + \sum_j l_j f_j`$ is injective from $V^n \times F^m$ to the dual space of $V$. This is impossible for finite $V \ne 0$ if $n \ge 2$, or if $n = 1$ and $m \ge 1$.
* **The axiom as a sentence** (`MixedLanguage`). It is written down explicitly for all $F$, $n$ and $m$.
* **There are models** (`Existence`, `MixedTheory`). Every space with forms is contained in one that satisfies (S). The larger space has an explicit basis, in which every element has a partner of its own for each form. Functionals are obtained from one more form.
* **The theory is complete and ω-categorical, and it has quantifier elimination** (`Spaces`, `Pseudofinite`). If two finite tuples satisfy the same linear equations and have the same values of the forms and functionals, then they satisfy the same formulas. This is a back-and-forth argument with the extension property above. So there are only finitely many types of tuples of a given length.
* **The theory is simple** (`FunctionalCopies`, `Spaces`). Let $`\varphi(a; d)`$ be true, and let $`c_0, c_1, \dots`$ be tuples with the same type as $d$ such that every common vector of the subspaces $\langle a \rangle$ and $\langle d \rangle$ corresponds to the same vector in all $`\langle c_j \rangle`$. For every $k$ some tuple satisfies $k$ of the formulas $`\varphi(x; c_j)`$. To see this, take a random linear map $\rho$ from the space that is generated by many of the $`c_j`$ to $\langle d \rangle$. It sends $`c_j`$ to $d$ with a positive probability that does not depend on the number of the tuples. So some $\rho$ does this for $k$ indices $j$, and one can prescribe the values of the forms between the new tuple $x$ and a vector $w$ as those between $a$ and $\rho(w)$. With a combinatorial lemma on trees (`Formalized/Common/TreeProperty.lean`) it follows that no formula has the tree property.
* **Forking** (`SpacesForking`). The same argument, with a copy of $a$ that is as independent as possible, shows that the type of a tuple $a$ over a set $B$ does not fork over $C \subseteq B$ if $\langle a, C \rangle \cap \langle B \rangle = \langle C \rangle$. Otherwise a linear combination of $a$ and $C$ is a vector of $\langle B \rangle$ that is not algebraic over $C$, and the type divides. This gives the statements on supersimplicity, SU-rank and one-basedness.
* **The other cases** (`Pseudofinite`). For $n = 0$, and for $n = 1$ and $m = 0$, there are finite spaces with (S) with arbitrarily many elements. By compactness every sentence of the theory is true in one of them.
* **The graph** (`Parity`, `Graph`). Over the field with two elements a symmetric bilinear form $b$ is the same as the alternating form $`b(x, y) + b(x, x)\, b(y, y)`$ together with the functional $b(x, x)$. The form and the addition can be defined from the edges. So finitely many sentences say that a graph belongs to a $(1, 1)$-space with (S).
* **The group** (`GroupsLifting`, `GroupsSpace`, `GroupsProduct`, `GroupsOrder`, `GroupsTheory`). The quotient of $M(\omega)$ by its centre is a $(1, 1)$-space, with the commutator as the form and the $p$-th power as the functional. Condition (S) says that there is no $a$ with $x^p = [x, a]$ for all $x$. An isomorphism between two such spaces can be lifted to the groups. So one sentence axiomatizes the theory of $M(\omega)$.
* **Independence in the group** (`Covers`, `GroupsCovers`, `GroupsForking`). An element of $M(\omega)$ is described by its image in the space and a label from a finite set. The theorems on simplicity and forking are proved for all structures that cover a space in this way.
* **Algebraic closure and independence in the groups** (`GroupsIndependence`). By (S) the centre is the kernel of the map to the space, and so $\langle S \rangle$ consists of all elements whose image is in the span of the image of $S$. If the images of $a$ and $B$ have a vector in common that is not in the span of the image of $C$, then this vector has infinitely many conjugates over $C$, and a formula that isolates the type of $a$ and of finitely many elements of $B$ determines it. So this formula divides over $C$.
* **Smooth approximation** (`GroupsSmooth`). The automorphism group of $M(\omega)$ has only finitely many orbits on $n$-tuples, for every $n$. If such a structure is the union of an increasing sequence of homogeneous substructures, then every sentence that is true in it is true in almost all of them. But the axiom of the theory of $M(\omega)$ is true in no finite group. For the same reason its negation belongs to the limit theory of the groups $M(r)$.
* **Baudisch's groups** (`Baudisch`). The quotient of $D(n)$ by the subgroup that is generated by the constants is a space with $n$ forms. That it satisfies (S) follows from the properties of $D(n)$, because the class contains finite groups with arbitrary prescribed commutators: for every alternating bilinear map $b : V \times V \to C$ there is a group on the set $V \times C$ with the commutators $b$. The rest is the same as for $M(\omega)$, with $n$ forms and without functionals.
* **Generic maps** (`LimitsGeneric`, `LimitsExistence`, `Limits`, `LimitsSorts`, `LimitsTwoSorts`). Let $`(\mathrm G_d)`$ be the condition in the definition of generic maps for the subspaces $A$ of dimension at most $d$. This is a single sentence, and by compactness every sentence of the theory follows from $`(\mathrm G_d)`$ for some $d$ together with finitely many of the other axioms, which say that $V$ and $W$ are vector spaces of the right size and that $C$ is alternating and $k$-linear. If $k \ge 3$, or if $w \ge 2$, then $`(\mathrm G_{k+1})`$ gives two bilinear forms $B$ and $B'$ such that $B(\cdot, y) + B'(\cdot, y') = 0$ only if $y$ and $y'$ belong to a fixed subspace of dimension at most $k - 1$. So a finite space $V$ has dimension at most $2(k - 1)$, and the theory is not pseudofinite. On the other hand, for $k \ge 3$ and every $d$ there is a map with $`(\mathrm G_d)`$ on an infinite space that is not generic, because a very long linear relation holds in it. And for $w = \infty$ a generic map to a large finite space satisfies any given finite part of the axioms.
* **The strict order property** (`Formalized/Common/SimpleNSOP.lean`). In a model of a simple theory no definable partial order on tuples has an infinite chain.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Existence of models (Lemma 3.1) | one space that satisfies (S), with an explicit basis | the same construction, but it starts with an arbitrary space with forms, which becomes a subspace; functionals are obtained from one more form |
| Countable models are isomorphic (Proposition 3.2) | back and forth between two models | there are only finitely many types of tuples of every length, and then the theorem of Engeler, Ryll-Nardzewski and Svenonius is used |
| The theory is simple, and independence is linear independence (Proposition 4.3) | linear independence has the properties that characterize independence in simple theories, by a theorem of Kim and Pillay (Fact 4.1) | without this theorem: the counting argument above shows that no formula has the tree property, and it describes forking directly |
| One-based (Corollary 4.4) | with imaginary elements, by a criterion that speaks of sets of elements only (Section 4.1) | the condition on sets of elements that the criterion asks for |
| The graph (Section 5.2) | the graph and the space can be defined in each other, and so the properties of the space are transferred | the theorems on spaces are proved for theories in any language in which types are given by linear equations and by the values of the forms and functionals, and then applied to the graph |
| Lifting of isomorphisms to the groups (Lemma 6.1) | with normal forms | without normal forms: the pairs of elements with the same image in the space form a group, and a linear map on a quotient of it gives the isomorphism |
| Independence in the groups (Proposition 6.5) | the theorem of Kim and Pillay again, with the lifting lemma | the counting argument for finite covers of spaces, and a formula that divides |
| The group $M(\omega)$ is not smoothly approximated (Proposition 6.4) | because it is not pseudofinite; that smooth approximation implies pseudofiniteness is cited | this implication is proved for structures whose automorphism group has finitely many orbits on $n$-tuples |
| The groups $D(n)$ satisfy (S) (Section 6.3) | a semidirect product of a finite subgroup with a group of order $p$ | finite groups on sets $V \times C$ with given commutators |
| Generic maps (Section 7) | exterior powers, and maps that are constructed step by step as the union of a chain | alternating maps that are given by determinants, and an explicit formula for a map on a space with a countable basis |
| Long relations (Proposition 7.3) | contractions in the exterior algebra | determinants |
| Simple theories do not have the strict order property (Section 1.1) | cited | proved |

The counting argument is not in the paper. We claim nothing about its novelty.

### More in the library

The following results are not compared.

* The definition of $D(n)$ agrees with the definition of Fraïssé limits in Mathlib (`P0128.isFraisseLimit_iff`), and there is only one such group up to isomorphism (`P0128.IsBaudischGroup.exists_mulEquiv`). For $n \ge 2$ its theory in the language with names for the $n$ constants, as in the article of Baudisch, is axiomatized by one sentence as well (`P0128.main_baudisch_constants`). For $n = 1$ the theory of $D(n)$ is also supersimple of SU-rank one and one-based (`P0128.IsBaudischGroup.properties`).
* Theorem 7.1 for structures with two sorts also in the case that $W$ has finite dimension (`P0128.main_limits`).
* For $p = n = 2$ and $m = 0$ the theory has twelve short axioms, in a language with the symbols $0$ and $+$ and a symbol for each relation $`B_i(x, y) = 1`$ (`P0128.model_twelveAxioms_iff`).
* Lemma 2.1 of the paper for spaces without functionals, by which one axiom is equivalent to infinitely many extension axioms (`P0128.Forms.separates_tfae`).
* For $n \ge 2$, $m = 0$ and the fields with a prime number of elements: the SU-rank of all finite tuples (`P0128.suRankGE_iff`), and the independence property, so that the theories are not stable (`P0128.not_isNIP_theory`, `P0128.not_isStable_theory`).

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. Parts of other files of TauCeti and PaperLib are copied to `Formalized/Vendor`, and two short definitions of TauCeti, the symbols and the language of groups, are repeated in the statement file. All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. (The files in `Formalized/Vendor` are copied from other projects.) Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
