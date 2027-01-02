# A stable field that is not separably closed, from four theorems of algebraic geometry

This folder contains a proof in [Lean 4](https://lean-lang.org/) that Theorem 1.1 of the paper

> G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye, *A new stable field*, 2026, [arXiv:2612.31953v1](https://arxiv.org/abs/2612.31953v1)

follows from the geometric Lang conjecture and three theorems of algebraic geometry. **The theorem is due to the authors of this paper.** Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The four statements from algebraic geometry are assumptions: they are hypotheses of the theorem in Lean, and they are not proved here.** They are

* the geometric Lang conjecture (`P0096.GeometricLang`), cited after a preprint of 2026,
* the additivity of the Kodaira dimension over a base of general type (`P0096.Additivity`), a theorem of E. Viehweg,
* a uniform bound for pluricanonical maps (`P0096.UniformPluricanonicalMaps`), a theorem of C. D. Hacon and J. McKernan, S. Takayama, and H. Tsuji,
* the fibered power theorem (`P0096.FiberedPowers`), a theorem of D. Abramovich.

The section [The four hypotheses](#the-four-hypotheses) has the exact statements and the sources. All other steps are proved. **Apart from the hypotheses, the statement in Lean is that of the paper, and the field is the same. The proof that it is stable is a different one**; see [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the theorems, their hypotheses, and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $`T`$ be a complete theory. A formula $`\varphi(x; y)`$, where $`x`$ and $`y`$ are tuples of variables, has the *order property* in $`T`$ if in some model of $`T`$ there are tuples $`a_0, a_1, a_2, \dots`$ and $`b_0, b_1, b_2, \dots`$ such that $`\varphi(a_i; b_j)`$ is true if and only if $`i < j`$. The theory is *stable* if no formula has this property. A field is called stable if its theory in the language of rings is.

The *stable fields conjecture* says that every infinite stable field is separably closed. It is recorded in J.-L. Duret, [*Les corps faiblement algébriquement clos non séparablement clos ont la propriété d'indépendance*](https://doi.org/10.1007/BFb0090164), Lecture Notes in Math. 834 (1980), and it is Conjecture 1.1(2) of Y. Halevi, A. Hasson and F. Jahnke, [*A conjectural classification of strongly dependent fields*](https://arxiv.org/abs/1805.03814v2), Bull. Symb. Log. 25 (2019), in the version on arXiv. In characteristic zero, separably closed means algebraically closed. In positive characteristic the conjecture is true: G. Conant, J. Freitag, C. Terry and J. Ye, *Progress on the stable fields conjecture*, [arXiv:2611.31356v2](https://arxiv.org/abs/2611.31356v2), Theorem 1.1.

**Theorem.** Suppose that the four theorems below are true. Then there is a countable stable field of characteristic zero with infinitely many quadratic extensions. In particular, it is not separably closed, and the stable fields conjecture is false.

| In the sources | In Lean, in `Challenge.lean` |
|---|---|
| The order property and stable theories (E. Casanovas, *Stable and simple theories*, lecture notes, 2007, Definitions 2.7 and 2.21) | `Formula.HasOrderPropertyIn`, `Theory.IsStable` |
| Varieties of general type (Section 2.1 of the paper) | `P0096.GeneralType` |
| **Theorem 1.1 of the paper**, with the four hypotheses | **`P0093.exists_stable_not_isSepClosed`** |
| The stable fields conjecture is false, with the four hypotheses | `P0093.not_forall_stable_isSepClosed` |
| It is enough that a pluricanonical map is generically finite onto its image (Section 2.1) | `P0093.generalType_iff_isAlgebraic` |
| The curve $`y^2 = x^5 - 1`$ is of general type (Section 5.1) | `P0093.generalType_of_sq_eq` |
| The line is not of general type | `P0093.not_generalType_ratFunc` |

The last three theorems do not have these hypotheses. They are tests of the definition of general type. The names of the definitions on general type begin with `P0096`, because they were made for the entry [P0096](../P0096), on strictly $`n`$-dependent fields.

## The four hypotheses

| In Lean | What it says | Source |
|---|---|---|
| `P0096.Additivity` | If the base and the generic fibre of a dominant rational map are of general type, then its source is of general type. | E. Viehweg, *Die Additivität der Kodaira Dimension für projektive Faserräume über Varietäten des allgemeinen Typs*, J. Reine Angew. Math. 330 (1982), 132–142, Satz III |
| `P0096.GeometricLang` | Every variety $X$ of general type has a nonempty open subset $U$ such that all closed subvarieties of $X$ that meet $U$ are of general type. This is the geometric Lang conjecture. | OpenAI, [*Vojta's conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), preprint, 2026, Theorem 14.1 |
| `P0096.UniformPluricanonicalMaps` | For every $d$ there is an $m \ge 1$ such that the $m$-canonical map of every variety of general type of dimension $d$ is generically finite onto its image. | C. D. Hacon and J. McKernan, *Boundedness of pluricanonical maps of varieties of general type*, Invent. Math. 166 (2006), 1–25, Theorem 1.1; also S. Takayama, Invent. Math. 165 (2006), 551–587, and H. Tsuji, Osaka J. Math. 44 (2007), 723–764 |
| `P0096.FiberedPowers` | For every family $X \to B$ of varieties of general type there are an $m \ge 2$ and a dominant rational map from the fibered power $X^m_B$ to a variety $W$ of general type such that a point $(p_1, \dots, p_m)$ of a general fibre is determined by its image in $W$ and any one of its coordinates. | D. Abramovich, *A high fibered power of a family of varieties of general type dominates a variety of general type*, Invent. Math. 128 (1997), 481–494, [arXiv:alg-geom/9604024v1](https://arxiv.org/abs/alg-geom/9604024v1), Theorems 0.1 and 3.1 |

All four are stated for varieties over an arbitrary algebraically closed field $k$ of characteristic zero. The source of the second theorem has this generality, and the sources of the others work over the complex numbers. The passage is the usual one. A variety over $k$ is defined over a countable algebraically closed subfield $k_0$ of $k$, this field can be embedded in $\mathbb C$, and general type does not depend on the algebraically closed base field. For the second theorem this is explained in the paper in the proof of Corollary 3.6. For the fourth theorem one also has to find $W$ over $k_0$: only finitely many complex numbers occur in its description, and they can be specialized to elements of $k_0$.

In Viehweg's theorem the fibres are connected. The general case follows, because finite covers of varieties of general type are of general type. In Abramovich's theorem, $W$ is the image of the pointed birational moduli map, and two points of a general fibre with the same image are conjugate under a birational automorphism of the variety that belongs to the fibre. The group of these automorphisms is finite, and so an automorphism that fixes a general point is the identity. This gives the last condition in the table; see Lemma 5.9 of the paper.

The geometric Lang conjecture also has a [formal proof in Lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Main.lean), by OpenAI, for schemes and for another version of Lean. It is not used here.

**How the hypotheses are stated.** A variety over a field $F$ of characteristic zero is given by its function field $E$, a finitely generated extension of $F$. Let $x$ be a transcendence basis of $E$ over $F$ with $d$ elements. A rational $m$-canonical form is written as $`g\,(dx_1 \wedge \dots \wedge dx_d)^m`$ with $g \in E$. It is regular if for every prime divisor of $E$ it is equal to $`h\,(du_1 \wedge \dots \wedge du_d)^m`$ with elements $h, u_1, \dots, u_d$ of the local ring of this divisor. Here the prime divisors are the valuation rings $V \ne E$ of $E$ that contain $F$ and whose residue field has the transcendence degree $d - 1$ over $F$; these are the local rings of the prime divisors on all smooth projective varieties with the function field $E$. The product $du_1 \wedge \dots \wedge du_d$ is expressed by the determinant of the partial derivatives of the elements $u_j$. Then $E$ is of general type if it is finitely generated and if, for some $m \ge 1$, it is generated over $F$ by the quotients of regular $m$-canonical forms, that is, if the $m$-canonical map is birational onto its image. The paper defines general type with the global sections of the $m$-th power of the canonical line bundle of a smooth projective variety with the function field $E$, and it requires only that the $m$-canonical map is generically finite onto its image for some $m \ge 1$. That the second difference does not matter is proved in Lean (`P0096.generalType_iff_algebraic`). That these sections are the regular forms above rests on the theorem of Hironaka on the resolution of singularities and on the birational invariance of the spaces of pluricanonical forms. It is explained here and not proved in Lean.

## The proof in Lean

The main file is [`Formalized/P0093.lean`](../Formalized/P0093.lean). The first two steps are in the library for the entry P0096, in the folder `Formalized/P0096`; the others are in `Formalized/P0093`. We say that a field $`M`$ is an *admissible extension* of a field $`F`$, written $`F \preceq M`$, if $`F`$ is the only field between $`F`$ and $`M`$ that is of general type over $`F`$.

**The field.** Call a variety over a field $`F`$ *admissible* if it is geometrically integral and has no dominant rational map, over the algebraic closure of $`F`$, to a variety of general type of positive dimension. Begin with the field $`k`$ of the algebraic numbers, and add again and again a generic point of an admissible variety over the last field, such that every admissible variety over every field of the chain occurs infinitely often. The field $`K`$ is the union.

**1. Admissible extensions and ultrapowers.** From the four theorems we get the facts on admissible extensions in Sections 3 to 5 of the paper, among them the criterion in Proposition 5.11 and the theorem that the admissible varieties in a family form a constructible set (Lemma 4.5). Let $`N`$ be an ultrapower of $`K`$, and let $`k_N`$ be its subfield that corresponds to $`k`$. Then $`k_N \preceq N`$. Here the geometric Lang conjecture is used.

**2. Formulas.** Call a subfield $`A`$ of $`N`$ *strong* if it is linearly disjoint from $`k_N`$ over a subfield of $`A \cap k_N`$ and $`A k_N \preceq N`$. An isomorphism between two strong subfields that respects the constants preserves the truth of all formulas of the language of rings. This corresponds to Proposition 5.18 of the paper.

**3. The field is stable** (`Stable`, `Theory`). Suppose that a formula $`\varphi(x; y)`$ has the order property. Then in an ultrapower of $`K`$, which we call $`K`$ again, there are tuples with $`\varphi(a_i; b_j)`$ true if and only if $`i < j`$. Let $`W`$ be an ultrafilter on $`\mathbb N`$ that is not principal, and let $`N`$ be the ultrapower of $`K`$ with respect to its square $`W \otimes W`$, an ultrafilter on the set of pairs $`(i, j)`$. Let $`N_0`$ and $`N_1`$ be the subfields of $`N`$ that consist of the germs of functions of $`i`$ and of $`j`$. Every finite set of relations between elements of $`N_0`$ and $`N_1`$ remains true if the elements of $`N_0`$ are replaced by suitable elements of $`K`$. Therefore $`N_0`$ and $`N_1`$ are linearly disjoint over $`K`$, and by the criterion of step 1 the field $`N_0 N_1`$ is strong. Linear disjointness is symmetric. So there is an automorphism of $`N_0 N_1`$ that exchanges the germs of $`f(i)`$ and $`f(j)`$ for every function $`f`$ from $`\mathbb N`$ to $`K`$, and by step 2 it preserves the truth of $`\varphi`$. But it maps the germ of $`(a_i, b_j)`$ to the germ of $`(a_j, b_i)`$. For almost all pairs we have $`i < j`$, so $`\varphi`$ is true for the first one and false for the second one. This is a contradiction.

**4. Quadratic extensions** (`Field`, `Witness`). Let $`t`$ be one of the generic points of the affine line in the construction. Then $`F(t) \preceq K`$ for a field $`F`$ that contains $`k`$ and over which $`t`$ is transcendental, and so $`F(t)`$ is relatively algebraically closed in $`K`$. For different elements $`c, d \in k`$ the element $`(t - c)(t - d)`$ is not a square in $`F(t)`$, because it has a simple zero. So it is not a square in $`K`$, and the quadratic extensions $`K(\sqrt{t - c})`$ for $`c \in k`$ are different. This is the argument of Corollary 4.8 of the paper.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Varieties | varieties over a field, and smooth projective models of them | finitely generated extensions of fields; where equations are needed, every extension is the function field of a hypersurface |
| The admissible varieties in a family form a constructible set (Lemma 4.5) | smooth projective families, and the semicontinuity of the numbers of pluricanonical forms | a limit argument with ultraproducts and estimates for the poles of differential forms |
| The criterion for admissible extensions (Proposition 5.11) | saturated elementary extensions | iterated ultrapowers of fields |
| The theory of $`K`$ (Sections 5.1 to 5.5) | axioms for it; the field of constants is definable; the theory is the model companion of its universal part in a language with more symbols | not needed. Ultrapowers of $`K`$ are the only elementary extensions, and their properties are proved directly |
| Strong subfields $`A`$ (Definition 5.13) | the field of constants of $`A`$ is algebraically closed | this condition is not needed |
| Stability (Section 6.1) | the types over a model are counted: the type of an element $`a`$ is determined by a countable elementary submodel that contains it, as an extension of a countable subfield | no formula has the order property, by the automorphism in step 3 |

## What is not formalized

* The four theorems above.
* The relation between the definition of general type with function fields and the usual one on smooth projective varieties.
* The steps from the cited theorems to the four hypotheses, such as the passage from the complex numbers to other fields.
* The other results of the paper, among them the axioms for the theory, the characterization of forking, and the sentence that separates $`K`$ from the fields of positive characteristic.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [TauCeti](https://github.com/TauCetiProject/TauCeti) (for valuation rings of function fields, for Kähler differentials, for minimal polynomials over integrally closed rings, for homomorphisms of finitely generated algebras to algebraically closed fields, for rings of germs, and for polynomials in two variables). Both are under the Apache License 2.0. One file in `Formalized/Vendor`, with the definition of stable theories, is copied from [PaperLib](https://github.com/google-deepmind/formal-papers), which is under the same licence. `Challenge.lean` repeats this definition. The files in `Formalized/P0096` were written for the entry [P0096](../P0096) of this repository.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the sources say, and that the hypotheses say what the cited theorems say, was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
