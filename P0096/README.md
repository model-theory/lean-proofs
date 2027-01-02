# Strictly $n$-dependent fields

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorem 1.3 of the paper

> *Strictly $`n`$-dependent fields*, version 2 of 1 January 2027, <https://model-theory.github.io/papers/P0096/>.

The proof includes all four geometric inputs. The function-field statements of [uniform pluricanonical maps and fibered powers](#pluricanonical-maps-and-fibered-powers-in-lean), [additivity](#additivity-in-lean) and [geometric Lang](#geometric-lang-in-lean) are proved in Lean. [Geometry.lean](../Formalized/P0096/Geometry.lean) combines them in `P0096.geometricFacts`. The paper cites results on admissible extensions of fields from *A new stable field* by Conant, Freitag, Terry, Tran, Walsberg and Ye. We prove the forms needed for the construction.

The Lean statement of Theorem 1.3 agrees with version 2. The [comparison below](#where-the-proof-leaves-the-paper) describes the differences between the proofs.

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the field theorem, the four geometric theorems, three tests of the definitions, and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $T$ be a complete theory and $n \ge 1$. A formula $\varphi(x; y_1, \dots, y_n)$, where $x$ and all $y_l$ are tuples of variables, has the $n$-independence property in $T$ if in some model of $T$ there are tuples $a_{l,i}$ for $1 \le l \le n$ and $i \in \mathbb N$, and a tuple $c_R$ for every $R \subseteq \mathbb N^n$, such that $\varphi(c_R; a_{1,i_1}, \dots, a_{n,i_n})$ is true if and only if $(i_1, \dots, i_n) \in R$. The theory is $n$-dependent if no formula has this property (S. Shelah, *Definable groups for dependent and 2-dependent theories*, Definition 2.4). For $n = 1$ this is NIP. A field is $n$-dependent if its theory in the language of rings is.

A. Chernikov and N. Hempel asked whether there are fields that are $n$-dependent, but not $(n-1)$-dependent, for some $n \ge 2$ (*Mekler's construction and generalized stability*, Problem 4.10). Later they conjectured that there are none (*On $`n`$-dependent groups and fields II*, Conjecture 1.1).

**Theorem.** For every $n \ge 2$ there is a countable field of characteristic zero that is $n$-dependent, but not $(n-1)$-dependent.

The construction is a variant of the one in *A new stable field*. On page 2 of this preprint its authors announce that such a construction codes every countable graph in a field and preserves many dividing lines of model theory. They do not mention $n$-dependence.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Definition 1.1: the $n$-independence property, $n$-dependent theories | `Theory.HasNIndependenceProperty`, `Theory.IsNDependent` |
| Varieties of general type (Section 2) | `P0096.GeneralType` |
| **Theorem 1.3** | **`P0096.exists_strictlyNDependent_field`** |
| It is enough that a pluricanonical map is generically finite onto its image (Section 2) | `P0096.generalType_iff_isAlgebraic` |
| The curve $y^2 = x^5 - 1$ is of general type (Section 4) | `P0096.generalType_of_sq_eq` |
| The line is not of general type (Section 2) | `P0096.not_generalType_ratFunc` |
| Geometric Lang for specializations | `P0096.geometricLang` |
| Additivity for towers of fields of general type | `P0096.additivity` |
| A uniform bound for generically finite pluricanonical maps | `P0096.uniformPluricanonicalMaps` |
| The fibered power theorem with recovery from any one coordinate | `P0096.fiberedPowers` |

## Pluricanonical maps and fibered powers in Lean

| In Lean | What it says | Source |
|---|---|---|
| `P0096.UniformPluricanonicalMaps` | For every $d$ there is an $m \ge 1$ such that the $m$-canonical map of every variety of general type of dimension $d$ is generically finite onto its image. | C. D. Hacon and J. McKernan, *Boundedness of pluricanonical maps of varieties of general type*, Invent. Math. 166 (2006), 1–25, Theorem 1.1; also S. Takayama, Invent. Math. 165 (2006), 551–587, and H. Tsuji, Osaka J. Math. 44 (2007), 723–764 |
| `P0096.FiberedPowers` | For every family $X \to B$ of varieties of general type there are an $m \ge 2$ and a dominant rational map from the fibered power $X^m_B$ to a variety $W$ of general type such that a general point $(p_1, \dots, p_m)$ of a general fibre is determined by its image in $W$ and any one of its coordinates. | D. Abramovich, *A high fibered power of a family of varieties of general type dominates a variety of general type*, Invent. Math. 128 (1997), 481–494, [arXiv:alg-geom/9604024v1](https://arxiv.org/abs/alg-geom/9604024v1), Theorems 0.1 and 3.1 |

The two statements concern algebraically closed fields of characteristic zero. The familiar complex results explain their mathematical origin. The Lean arguments work over the stated fields directly.

**Uniform pluricanonical maps.** [AbcRatio.lean](../Formalized/P0096/Pluricanonical/AbcRatio.lean) identifies the regular forms and the subfields generated by their quotients with those in the library of Sernau. The effective theorem `FunctionField.IsOfLogGeneralType.exists_hasBigPluricanonicalSystem` gives a big pluricanonical system in some degree at most $B(d)$, where $B(d)$ is the Ackermann function at $(6,d+3)$. In positive dimension such a degree is positive. Taking the factorial of the bound gives a common multiple of all positive degrees up to the bound. In dimension zero the extension is already algebraic. [AbcUniform.lean](../Formalized/P0096/Pluricanonical/AbcUniform.lean) thus supplies one positive degree in each dimension giving a generically finite map. This is the consequence of the classical uniform birationality theorems used here.

**Fibered powers.** In Abramovich's theorem, $W$ is the image of the pointed birational moduli map, and two general points of the same general fibre with the same image are conjugate under a birational automorphism of the original fibre. The group of these automorphisms is finite, and so an automorphism that fixes a general point is the identity. This gives the last condition in the table. See [CFT, Lemma 5.9].

[PowerWitness.lean](../Formalized/P0096/Pluricanonical/PowerWitness.lean) applies `Shafarevich.HasModuli.fibre_power_dominates_generalType` to a presentation of the generic fibre. The image given by the moduli of marked points has a function field $W$ of general type over $\mathbb Q$. In [PointedRecovery.lean](../Formalized/P0096/Pluricanonical/PointedRecovery.lean), Cramer’s rule and a bound on the number of embeddings give rational recovery over the base function field from $W$ and any one coordinate field. Two linearly disjoint copies already force the original extension to be regular. Finally [RationalImage.lean](../Formalized/P0096/Pluricanonical/RationalImage.lean) passes from $W$ to the compositum $kW$ in the same ambient field. This gives the assertion over the required constant field $k$, including the recovery condition.

**General type in terms of function fields.** A variety over a field $F$ of characteristic zero is given by its function field $E$, a finitely generated extension of $F$. Let $x$ be a transcendence basis of $E$ over $F$ with $d$ elements. A rational $m$-canonical form is written as $`g\,(dx_1 \wedge \dots \wedge dx_d)^m`$ with $g \in E$. It is regular if for every prime divisor of $E$ it is equal to $`h\,(du_1 \wedge \dots \wedge du_d)^m`$ with elements $h, u_1, \dots, u_d$ of the local ring of this divisor. Here the prime divisors are the valuation rings $V \ne E$ of $E$ that contain $F$ and whose residue field has the transcendence degree $d - 1$ over $F$; these are the local rings of the prime divisors on all smooth projective varieties with the function field $E$. The product $du_1 \wedge \dots \wedge du_d$ is expressed by the determinant of the partial derivatives of the elements $u_j$. Then $E$ is of general type if it is finitely generated and if, for some $m \ge 1$, it is generated over $F$ by the quotients of regular $m$-canonical forms, that is, if the $m$-canonical map is birational onto its image. If there are no nonzero regular forms for a given $m$, their quotients generate only $F$ and there is no $m$-canonical map for that $m$. The paper defines general type in the same way, with the global sections of the $m$-th power of the canonical line bundle of a smooth projective variety with the function field $E$.

## Additivity in Lean

If $F \subseteq E \subseteq L$ is a tower of fields of characteristic zero and $E/F$ and $L/E$ are of general type, then so is $L/F$. This is the consequence of E. Viehweg's [*Die Additivität der Kodaira Dimension für projektive Faserräume über Varietäten des allgemeinen Typs*](https://doi.org/10.1515/crll.1982.330.132), Satz III, used in the field construction. See also Conant, Freitag, Terry, Tran, Walsberg and Ye, Corollary 3.2(2). Viehweg proves an inequality for Kodaira dimensions over the complex numbers, with connected fibres. The Lean proof treats the general type case directly, without a connectedness assumption.

[TowerInduction.lean](../Formalized/P0096/Additivity/TowerInduction.lean) removes one generator $x$ of $E/F$ at a time. For algebraic $x$ one descends through a finite extension of the constants. For transcendental $x$ the induction gives general type of $L/F(x)$. [RelativeFrame.lean](../Formalized/P0096/Additivity/RelativeFrame.lean) uses a relative pluricanonical form and the differential $dx$ to obtain a tensor on $L/F$. Its multiples by a set of field generators are regular on the finite chart, and one power of $1/x$ clears their poles at infinity. A form on $E/F$ can be chosen so that both the form and its multiple by the corresponding power of $x$ are regular. The tensor product then has the required bounds at every valuation ring.

[ArcSlope.lean](../Formalized/P0096/Additivity/ArcSlope.lean) applies `Arc.arc` from [OpenAI's geometry library](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Geometry/Arc) with empty boundary, using `InvariantTheory.tensorPrinciple` and `Arc.HeightFiltration.cheapDeterminant`. [ArcConclusion.lean](../Formalized/P0096/Additivity/ArcConclusion.lean) turns the resulting inequality into regular pluricanonical forms whose ratios recover the generators. [ArcAdditivity.lean](../Formalized/P0096/Additivity/ArcAdditivity.lean) proves `P0096.ArcCover.generalType_tower` for subfields of any characteristic-zero field. The formulation `P0096.Additivity` used here takes $F$ algebraically closed.

## Geometric Lang in Lean

The proof uses OpenAI, [*Vojta's conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), Theorem 14.1. We use its [Lean geometry library](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Geometry) directly. For an integral projective variety of general type over an algebraically closed field of characteristic zero, the union of the positive-dimensional integral closed subvarieties that fail to be of general type is closed and proper. [LangSource.lean](../Formalized/P0096/Lang/LangSource.lean) applies the resolution theorem and the lemmas `Exceptional.badUnion_closed` and `Exceptional.badUnion_ne_univ` with empty boundary. The application needs neither the arithmetic conclusions nor the full statement of `geometric_and_arithmetic_setup`.

[CanonicalBundle.lean](../Formalized/P0096/Lang/CanonicalBundle.lean) proves that the function field of a smooth proper integral variety has general type in the sense above exactly when the canonical bundle is big. [LangResolution.lean](../Formalized/P0096/Lang/LangResolution.lean) gives the comparison on a resolution, including for singular varieties. The nonempty open complement of the union therefore works for all positive-dimensional integral closed subvarieties meeting it. The [zero-dimensional case](../Formalized/P0096/Lang/ZeroDimLang.lean) follows directly from the function-field definition.

[GeometricLang.lean](../Formalized/P0096/Lang/GeometricLang.lean) proves `P0096.RatioCriterion.geometricLang`. Let $a$ be a tuple with $k(a)$ of general type over $k$. On its affine locus one obtains a polynomial $q$ with $q(a) \ne 0$. For any tuple $a'$ in any field extension of $k$ satisfying every polynomial equation of $a$ over $k$ and $q(a') \ne 0$, the field $k(a')$ is of general type over $k$. The [passage to tuples](../Formalized/P0096/Lang/AffineLang.lean) uses the residue field of the specialization point. The target field need not be algebraically closed.

`P0096.geometricLang` in `Challenge.lean` states this conclusion. It is the geometric input used in G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye, [*A new stable field*](https://arxiv.org/abs/2612.31953v1), Theorem 3.4 and Corollary 3.6. We refer to this paper as [CFT].

## The proof in Lean

The main file is [`Formalized/P0096.lean`](../Formalized/P0096.lean); the names below are files in `Formalized/P0096`. We say that an extension $M$ of a field $F$ is *admissible*, written $F \preceq M$, if $F$ is the only field between $F$ and $M$ that is of general type over $F$.

**1. General type** (`GeneralType`, `Bridge`). The following properties of general type are proved for the definition above. It is enough that a pluricanonical map is generically finite onto its image (`Birational`). Every subvariety of a variety of general type that passes through a generic point is of general type (`Mono`). General type does not depend on the algebraically closed base field (`Descend`). The curves $y^2 = x^5 - 1$ and $y^2 = z^{10} - 1$ are of general type, and the line is not (`Curves`, `Line`). If $Y$ is the second curve, then an extension of general type and of transcendence degree $r$ inside the function field of a power of $Y$ depends on at most $r$ of the factors (`Product`, Lemma 3.4 of the paper).

**2. Admissible extensions** (`Admissible`, `Closure`, `BaseChange`, `Pairs`, `Criterion`, `Family`). From these properties and the four geometric theorems we derive the forms of the results of [CFT] used in the Lean proof. Admissible extensions are stable under composition and linearly disjoint base change. For closure under ultraproducts we work with pairs of subfields of a common algebraically closed field. The smaller subfields contain a fixed algebraically closed field of constants. This is the case of [CFT, Proposition 5.2] used here. There is a criterion for the composite field $AL$ of two subfields of a field $N$ with $L \preceq N$ to satisfy $AL \preceq N$ [CFT, Proposition 5.11]. In families of hypersurfaces defined by polynomials monic in the last variable, the admissible members form a constructible set. This is the case of [CFT, Lemma 4.5] needed here. Suppose that an admissible hypersurface $X$ in such a family is a limit, in the sense of ultraproducts, of varieties $X_i$ in the same family that are not admissible. Then there are dominant rational maps from $X_i$ to varieties $Z_i$ of general type of positive dimension. By the uniform bound there are $m$-canonical forms on all $Z_i$, for the same $m$, whose quotients give a transcendence basis of the function field of $Z_i$. Estimates for the poles of these forms show that the limits of their coefficients are rational functions on $X$ (`FormGerms`), and that the limits of the forms are regular (`LimitForm`). So they define a dominant rational map from $X$ to a variety of general type of positive dimension (`LimitField`, `AdmOpen`). This is a contradiction.

**3. The field** (`Hypergraph`, `Ground`, `Support`, `Tower`). Let $\Gamma$ be the countable random $n$-partite hypergraph. We begin with a field $B$ that is generated over an algebraically closed field by algebraically independent elements for the vertices and the edges of $\Gamma$ and by square roots. To $B$ we add, in infinitely many steps, generic points of all admissible varieties. This gives the field $K$, and $B \preceq K$. The formula $`\exists w\, \exists y\, (w \ne 0 \wedge y^2 = (x_1 \cdots x_n)^5 w^{10} - 1)`$ is true for elements $x_1, \dots, x_n$ that belong to vertices of the $n$ parts if and only if these vertices form an edge. So $K$ is not $(n-1)$-dependent (`Main`).

**4. Ultrapowers** (`Model`, `Ultrapower`, `StarClosed`). In every ultrapower of $K$, again no tuple of general type over the subfield that corresponds to $B$ lies outside of this subfield. An element of an ultrapower is given by a family of rational functions in an unbounded number of variables; by step 1, for tuples of general type the number of variables is bounded, and the criterion in step 2 takes care of the degrees.

**5. Formulas** (`Transfer`, `Extend`, `Formulas`). A *strong pair* consists of a subfield $A$ of an ultrapower $N$ of $K$ and a set of constants and vertices such that $A$ is in general position to the subfield $B_N$ that corresponds to $B$, and $AB_N \preceq N$. An isomorphism between two strong pairs preserves the truth of all formulas of the language of rings.

**6. The theory of $K$ is $n$-dependent** (`Colours`, `Arrays`, `Down`, `Iso`, `Dependent`). Suppose that a formula $\varphi(x; y_1, \dots, y_n)$ has the $n$-independence property. Then an ultrapower of $K$ contains tuples $a_{l,i}$ and $c$ such that $\varphi(c; a_{1,i_1}, \dots, a_{n,i_n})$ is true if and only if $(i_1, \dots, i_n) \in R$, for a large index set $I$ and a relation $R \subseteq I^n$ of our choice. By step 5 the truth value is determined by the isomorphism type of a strong pair that contains $c$ and the $n$ tuples. This type is determined by the types of the tuples and by the edges between the vertices that belong to them and to $c$. An edge with a vertex that belongs to $c$ has only $n - 1$ other vertices, and so it depends on at most $n - 1$ of the indices. But there is a relation $R$ that is not determined by data which depend on at most $n - 1$ indices each and have a bounded number of values.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Varieties | varieties over a field, and smooth projective models of them | finitely generated extensions of fields; where equations are needed, every extension is the function field of a hypersurface |
| Results of [CFT] (Facts 2.1 to 2.7) | cited | the forms used here are derived from the four geometric theorems |
| Constructibility of admissibility (Fact 2.4) | [CFT] uses smooth projective families and theorems on the cohomology of their fibres | for families of hypersurfaces defined by polynomials monic in the last variable, a limit argument with ultraproducts and estimates for the poles of differential forms |
| Closure under ultraproducts (Fact 2.5) | [CFT, Proposition 5.2] | pairs of subfields of a common algebraically closed field whose smaller subfields contain a fixed algebraically closed field of constants |
| The criterion for admissible extensions (Fact 2.7) | [CFT] uses saturated elementary extensions | iterated ultrapowers of fields |
| Lemma 3.4 | on a power of the curve as a smooth projective variety | with the local rings of prime divisors |
| The hypergraph | $n$-uniform: an edge is a set of $n$ vertices | $n$-partite: an edge consists of one vertex from each of $n$ disjoint sets |
| Elementary extensions | models of the theory of the field with its hypergraph, in a language with three sorts; saturated models | ultrapowers only. No formal language is used except that of rings. The properties that are needed are listed, and it is proved that ultrapowers inherit them |
| Every model embeds in an ultrapower, with bounds for the steps of the construction (Lemma 5.1) | used for generic points | not needed |
| The array $a_{l,i}$ (Lemma 7.2) | indiscernible sequences in a structure with Skolem functions | germs of functions that depend on the $l$-th coordinate only, for a tensor power of an ultrafilter |
| The countable elementary submodel $P$ (proof of Theorem 7.4) | by the theorem of Löwenheim and Skolem | a small elementary substructure of the ultrapower, given as the image of an explicit map |
| Lemma 7.1 | different index sets for the $n$ coordinates | the same index set for all coordinates |

## Scope

The uniform bound here concerns generic finiteness for one degree in each dimension. The full uniform birationality results and the more general statements in the cited geometric papers lie outside this entry.

We omit remarks outside the proof of Theorem 1.3, such as the observation that a 2-dependent field is $m$-dependent for all $m \ge 2$.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) and [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8) for Lean 4.37.0, including their results on valuation rings, Kähler differentials, morphisms and projective schemes. [PaperLib's Hartogs lemma](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/AlgebraicGeometry/Divisor/WeilCartier/Hartogs.lean) is used in [HeightOne.lean](../Formalized/P0096/Lang/HeightOne.lean) to test regularity at primes of height one. The [OpenAI sources](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Geometry) in [Formalized/Vendor/OAI](../Formalized/Vendor/OAI) are the 502 modules used by the geometric arguments, ported from Lean 4.34.1. The [notice](../Formalized/Vendor/OAI/NOTICE) describes the changes. These libraries are distributed under the Apache License 2.0.

[Luke Sernau’s revision](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) of the [Lean proofs of Alpöge et al.](https://math.mit.edu/~drew/alpoge-anon-claude/) supplies the effective birational geometry used here. The 338 modules in [Formalized/Vendor/ABC](../Formalized/Vendor/ABC) were ported from Lean 4.36.0. See the [Apache License 2.0](../Formalized/Vendor/ABC/LICENSE) and [notice with the upstream credits and changes](../Formalized/Vendor/ABC/NOTICE). The field constructions use geometric results from both libraries. Neither the abc conjecture nor the arithmetic conclusions of the work on Vojta’s conjecture enter these proofs.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. AI agents also wrote the statement file, this text and the new Lean files, and ported the two geometry libraries. Lean has checked the proof. AI agents compared the statements with the sources. No human expert has checked that comparison. The details are in [`formalization.yaml`](formalization.yaml).
