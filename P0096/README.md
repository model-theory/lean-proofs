# Strictly $n$-dependent fields, from four theorems of algebraic geometry

This folder contains a proof in [Lean 4](https://lean-lang.org/) that Theorem 1.3 of the paper

> *Strictly $`n`$-dependent fields*, version 2 of 1 January 2027, <https://model-theory.github.io/papers/P0096/>

follows from the geometric Lang conjecture and three theorems of algebraic geometry. **These four statements are assumptions: they are hypotheses of the theorem in Lean, and they are not proved here.** They are

* the geometric Lang conjecture (`P0096.GeometricLang`), cited after a preprint of 2026,
* the additivity of the Kodaira dimension over a base of general type (`P0096.Additivity`), a theorem of E. Viehweg,
* a uniform bound for pluricanonical maps (`P0096.UniformPluricanonicalMaps`), a theorem of C. D. Hacon and J. McKernan, S. Takayama, and H. Tsuji,
* the fibered power theorem (`P0096.FiberedPowers`), a theorem of D. Abramovich.

The section [The four hypotheses](#the-four-hypotheses) has the exact statements and the sources. All other steps are proved. This includes the results on admissible extensions of fields that the paper takes from the preprint *A new stable field* of Conant, Freitag, Terry, Tran, Walsberg and Ye.

**Apart from the hypotheses, the statement in Lean is that of the paper. The proof differs in many places from the one in the paper**; they are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the theorem, its hypotheses, three tests of the definitions, and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $T$ be a complete theory and $n \ge 1$. A formula $\varphi(x; y_1, \dots, y_n)$, where $x$ and all $y_l$ are tuples of variables, has the $n$-independence property in $T$ if in some model of $T$ there are tuples $a_{l,i}$ for $1 \le l \le n$ and $i \in \mathbb N$, and a tuple $c_R$ for every $R \subseteq \mathbb N^n$, such that $\varphi(c_R; a_{1,i_1}, \dots, a_{n,i_n})$ is true if and only if $(i_1, \dots, i_n) \in R$. The theory is $n$-dependent if no formula has this property (S. Shelah, *Definable groups for dependent and 2-dependent theories*, Definition 2.4). For $n = 1$ this is NIP. A field is $n$-dependent if its theory in the language of rings is.

A. Chernikov and N. Hempel asked whether there are fields that are $n$-dependent, but not $(n-1)$-dependent, for some $n \ge 2$ (*Mekler's construction and generalized stability*, Problem 4.10). Later they conjectured that there are none (*On $`n`$-dependent groups and fields II*, Conjecture 1.1).

**Theorem.** Suppose that the four theorems below are true. Then for every $n \ge 2$ there is a countable field of characteristic zero that is $n$-dependent, but not $(n-1)$-dependent.

The construction is a variant of the one in *A new stable field*. On page 2 of this preprint its authors announce that such a construction codes every countable graph in a field and preserves many dividing lines of model theory. They do not mention $n$-dependence.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Definition 1.1: the $n$-independence property, $n$-dependent theories | `Theory.HasNIndependenceProperty`, `Theory.IsNDependent` |
| Varieties of general type (Section 2) | `P0096.GeneralType` |
| **Theorem 1.3**, with the four hypotheses | **`P0096.exists_strictlyNDependent_field`** |
| It is enough that a pluricanonical map is generically finite onto its image (Section 2) | `P0096.generalType_iff_isAlgebraic` |
| The curve $y^2 = x^5 - 1$ is of general type (Section 4) | `P0096.generalType_of_sq_eq` |
| The line is not of general type (Section 2) | `P0096.not_generalType_ratFunc` |

The last three theorems do not have these hypotheses. They are tests of the definition of general type.

## The four hypotheses

| In Lean | What it says | Source |
|---|---|---|
| `P0096.Additivity` | If the base and the generic fibre of a dominant rational map are of general type, then its source is of general type. | E. Viehweg, *Die Additivität der Kodaira Dimension für projektive Faserräume über Varietäten des allgemeinen Typs*, J. Reine Angew. Math. 330 (1982), 132–142, Satz III |
| `P0096.GeometricLang` | Every variety $X$ of general type has a nonempty open subset $U$ such that all closed subvarieties of $X$ that meet $U$ are of general type. This is the geometric Lang conjecture. | OpenAI, [*Vojta's conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), preprint, 2026, Theorem 14.1 |
| `P0096.UniformPluricanonicalMaps` | For every $d$ there is an $m \ge 1$ such that the $m$-canonical map of every variety of general type of dimension $d$ is generically finite onto its image. | C. D. Hacon and J. McKernan, *Boundedness of pluricanonical maps of varieties of general type*, Invent. Math. 166 (2006), 1–25, Theorem 1.1; also S. Takayama, Invent. Math. 165 (2006), 551–587, and H. Tsuji, Osaka J. Math. 44 (2007), 723–764 |
| `P0096.FiberedPowers` | For every family $X \to B$ of varieties of general type there are an $m \ge 2$ and a dominant rational map from the fibered power $X^m_B$ to a variety $W$ of general type such that a point $(p_1, \dots, p_m)$ of a general fibre is determined by its image in $W$ and any one of its coordinates. | D. Abramovich, *A high fibered power of a family of varieties of general type dominates a variety of general type*, Invent. Math. 128 (1997), 481–494, [arXiv:alg-geom/9604024v1](https://arxiv.org/abs/alg-geom/9604024v1), Theorems 0.1 and 3.1 |

All four are stated for varieties over an arbitrary algebraically closed field $k$ of characteristic zero. The source of the second theorem has this generality, and the sources of the others work over the complex numbers. The passage is the usual one. A variety over $k$ is defined over a countable algebraically closed subfield $k_0$ of $k$, this field can be embedded in $\mathbb C$, and general type does not depend on the algebraically closed base field. For the second theorem this is explained in G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye, *A new stable field*, [arXiv:2612.31953v1](https://arxiv.org/abs/2612.31953v1), cited here as [CFT], in the proof of Corollary 3.6. For the fourth theorem one also has to find $W$ over $k_0$: only finitely many complex numbers occur in its description, and they can be specialized to elements of $k_0$.

In Viehweg's theorem the fibres are connected. The general case follows, because finite covers of varieties of general type are of general type. In Abramovich's theorem, $W$ is the image of the pointed birational moduli map, and two points of a general fibre with the same image are conjugate under a birational automorphism of the variety that belongs to the fibre. The group of these automorphisms is finite, and so an automorphism that fixes a general point is the identity. This gives the last condition in the table; see [CFT, Lemma 5.9].

The geometric Lang conjecture also has a [formal proof in Lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Main.lean), by OpenAI, for schemes and for another version of Lean. It is not used here.

**How the hypotheses are stated.** A variety over a field $F$ of characteristic zero is given by its function field $E$, a finitely generated extension of $F$. Let $x$ be a transcendence basis of $E$ over $F$ with $d$ elements. A rational $m$-canonical form is written as $`g\,(dx_1 \wedge \dots \wedge dx_d)^m`$ with $g \in E$. It is regular if for every prime divisor of $E$ it is equal to $`h\,(du_1 \wedge \dots \wedge du_d)^m`$ with elements $h, u_1, \dots, u_d$ of the local ring of this divisor. Here the prime divisors are the valuation rings $V \ne E$ of $E$ that contain $F$ and whose residue field has the transcendence degree $d - 1$ over $F$; these are the local rings of the prime divisors on all smooth projective varieties with the function field $E$. The product $du_1 \wedge \dots \wedge du_d$ is expressed by the determinant of the partial derivatives of the elements $u_j$. Then $E$ is of general type if it is finitely generated and if, for some $m \ge 1$, it is generated over $F$ by the quotients of regular $m$-canonical forms, that is, if the $m$-canonical map is birational onto its image. The paper defines general type in the same way, with the global sections of the $m$-th power of the canonical line bundle of a smooth projective variety with the function field $E$. That these sections are the regular forms above rests on the theorem of Hironaka on the resolution of singularities and on the birational invariance of the spaces of pluricanonical forms. It is explained here and not proved in Lean.

## The proof in Lean

The main file is [`Formalized/P0096.lean`](../Formalized/P0096.lean); the names below are files in `Formalized/P0096`. We say that an extension $M$ of a field $F$ is *admissible*, written $F \preceq M$, if $F$ is the only field between $F$ and $M$ that is of general type over $F$.

**1. General type** (`GeneralType`, `Bridge`). The following properties of general type are proved for the definition above. It is enough that a pluricanonical map is generically finite onto its image (`Birational`). Every subvariety of a variety of general type that passes through a generic point is of general type (`Mono`). General type does not depend on the algebraically closed base field (`Descend`). The curves $y^2 = x^5 - 1$ and $y^2 = z^{10} - 1$ are of general type, and the line is not (`Curves`, `Line`). If $Y$ is the second curve, then an extension of general type and of transcendence degree $r$ inside the function field of a power of $Y$ depends on at most $r$ of the factors (`Product`, Lemma 3.4 of the paper).

**2. Admissible extensions** (`Admissible`, `Closure`, `BaseChange`, `Pairs`, `Criterion`, `Family`). From these properties and the four theorems we get the results of [CFT] that the paper uses. Admissible extensions are stable under composition, change of the base field and ultraproducts. There is a criterion for the composite field $AL$ of two subfields of a field $N$ with $L \preceq N$ to satisfy $AL \preceq N$ [CFT, Proposition 5.11]. And the admissible varieties in a family form a constructible set [CFT, Lemma 4.5]. For the last statement suppose that an admissible variety $X$ in a family is a limit, in the sense of ultraproducts, of varieties $X_i$ in the same family that are not admissible. Then there are dominant rational maps from $X_i$ to varieties $Z_i$ of general type of positive dimension. By the uniform bound there are $m$-canonical forms on all $Z_i$, for the same $m$, whose quotients are coordinates on $Z_i$. Estimates for the poles of these forms show that the limits of their coefficients are rational functions on $X$ (`FormGerms`), and that the limits of the forms are regular (`LimitForm`). So they define a dominant rational map from $X$ to a variety of general type of positive dimension (`LimitField`, `AdmOpen`). This is a contradiction.

**3. The field** (`Hypergraph`, `Ground`, `Support`, `Tower`). Let $\Gamma$ be the countable random $n$-partite hypergraph. We begin with a field $B$ that is generated over an algebraically closed field by algebraically independent elements for the vertices and the edges of $\Gamma$ and by square roots. To $B$ we add, in infinitely many steps, generic points of all admissible varieties. This gives the field $K$, and $B \preceq K$. The formula $`\exists w\, \exists y\, (w \ne 0 \wedge y^2 = (x_1 \cdots x_n)^5 w^{10} - 1)`$ is true for elements $x_1, \dots, x_n$ that belong to vertices of the $n$ parts if and only if these vertices form an edge. So $K$ is not $(n-1)$-dependent (`Main`).

**4. Ultrapowers** (`Model`, `Ultrapower`, `StarClosed`). In every ultrapower of $K$, again no tuple of general type over the subfield that corresponds to $B$ lies outside of this subfield. An element of an ultrapower is given by a family of rational functions in an unbounded number of variables; by step 1, for tuples of general type the number of variables is bounded, and the criterion in step 2 takes care of the degrees.

**5. Formulas** (`Transfer`, `Extend`, `Formulas`). A *strong pair* consists of a subfield $A$ of an ultrapower $N$ of $K$ and a set of constants and vertices such that $A$ is in general position to the subfield $B_N$ that corresponds to $B$, and $AB_N \preceq N$. An isomorphism between two strong pairs preserves the truth of all formulas of the language of rings.

**6. The theory of $K$ is $n$-dependent** (`Colours`, `Arrays`, `Down`, `Iso`, `Dependent`). Suppose that a formula $\varphi(x; y_1, \dots, y_n)$ has the $n$-independence property. Then an ultrapower of $K$ contains tuples $a_{l,i}$ and $c$ such that $\varphi(c; a_{1,i_1}, \dots, a_{n,i_n})$ is true if and only if $(i_1, \dots, i_n) \in R$, for a large index set $I$ and a relation $R \subseteq I^n$ of our choice. By step 5 the truth value is determined by the isomorphism type of a strong pair that contains $c$ and the $n$ tuples. This type is determined by the types of the tuples and by the edges between the vertices that belong to them and to $c$. An edge with a vertex that belongs to $c$ has only $n - 1$ other vertices, and so it depends on at most $n - 1$ of the indices. But there is a relation $R$ that is not determined by data which depend on at most $n - 1$ indices each and have a bounded number of values.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Varieties | varieties over a field, and smooth projective models of them | finitely generated extensions of fields; where equations are needed, every extension is the function field of a hypersurface |
| The results of [CFT] (Facts 2.1 to 2.7) | cited | derived from the four theorems |
| The admissible varieties in a family form a constructible set (Fact 2.4) | [CFT] uses smooth projective families and theorems on the cohomology of their fibres | a limit argument with ultraproducts and estimates for the poles of differential forms |
| The criterion for admissible extensions (Fact 2.7) | [CFT] uses saturated elementary extensions | iterated ultrapowers of fields |
| Lemma 3.4 | on a power of the curve as a smooth projective variety | with the local rings of prime divisors |
| The hypergraph | $n$-uniform: an edge is a set of $n$ vertices | $n$-partite: an edge consists of one vertex from each of $n$ disjoint sets |
| Elementary extensions | models of the theory of the field with its hypergraph, in a language with three sorts; saturated models | ultrapowers only. No formal language is used except that of rings. The properties that are needed are listed, and it is proved that ultrapowers inherit them |
| Every model embeds in an ultrapower, with bounds for the steps of the construction (Lemma 5.1) | used for generic points | not needed |
| The array $a_{l,i}$ (Lemma 7.2) | indiscernible sequences in a structure with Skolem functions | germs of functions that depend on the $l$-th coordinate only, for a tensor power of an ultrafilter |
| The countable elementary submodel $P$ (proof of Theorem 7.4) | by the theorem of Löwenheim and Skolem | a small elementary substructure of the ultrapower, given as the image of an explicit map |
| Lemma 7.1 | different index sets for the $n$ coordinates | the same index set for all coordinates |

## What is not formalized

* The four theorems above.
* The relation between the definition of general type with function fields and the usual one on smooth projective varieties.
* The steps from the cited theorems to the four hypotheses, such as the passage from the complex numbers to other fields.
* The remarks in the paper that are not part of the proof of Theorem 1.3, for example that a 2-dependent field is $m$-dependent for all $m \ge 2$.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [TauCeti](https://github.com/TauCetiProject/TauCeti) (for valuation rings of function fields, for Kähler differentials, for minimal polynomials over integrally closed rings, for homomorphisms of finitely generated algebras to algebraically closed fields and for rings of germs). Both are under the Apache License 2.0. One file in `Formalized/Vendor` is copied from [PaperLib](https://github.com/google-deepmind/formal-papers), which is under the same licence. A general file that is imported needs it, but the proof does not use it.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says, and that the hypotheses say what the cited theorems say, was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
