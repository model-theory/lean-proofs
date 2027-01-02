# A simple field that is not pseudo-algebraically closed, from four theorems of algebraic geometry

This folder contains a proof in [Lean 4](https://lean-lang.org/) that the simple fields conjecture is false if the geometric Lang conjecture and three theorems of algebraic geometry are true. The counterexample is the stable field of the paper

> G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye, *A new stable field*, 2026, [arXiv:2612.31953v1](https://arxiv.org/abs/2612.31953v1).

**The construction of the field and the theorem that it is stable are due to the authors of this paper.** Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The four statements from algebraic geometry are assumptions: they are hypotheses of the theorem in Lean, and they are not proved here.** They are

* the geometric Lang conjecture (`P0096.GeometricLang`), cited after a preprint of 2026,
* the additivity of the Kodaira dimension over a base of general type (`P0096.Additivity`), a theorem of E. Viehweg,
* a uniform bound for pluricanonical maps (`P0096.UniformPluricanonicalMaps`), a theorem of C. D. Hacon and J. McKernan, S. Takayama, and H. Tsuji,
* the fibered power theorem (`P0096.FiberedPowers`), a theorem of D. Abramovich.

The section [The four hypotheses](#the-four-hypotheses) has the exact statements and the sources. All other steps are proved.

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the theorems, their hypotheses, and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A formula $`\varphi(x; y)`$, where $`x`$ and $`y`$ are tuples of variables, has the *tree property* in a complete theory $`T`$ if in some model of $`T`$ there are a number $`k`$ and tuples $`b_s`$ for all finite sequences $`s`$ of natural numbers with the following properties. No tuple satisfies $`k`$ of the formulas $`\varphi(x; b_{s0}), \varphi(x; b_{s1}), \varphi(x; b_{s2}), \dots`$ for any $`s`$, but for every $`s`$ some tuple satisfies $`\varphi(x; b_t)`$ for all nonempty initial segments $`t`$ of $`s`$. The theory is *simple* if no formula has this property. A field is called simple if its theory in the language of rings is. It is *pseudo-algebraically closed* if every geometrically integral variety over it has a rational point.

The *simple fields conjecture* says that every infinite simple field is pseudo-algebraically closed. It is Conjecture 1.1(3) of Y. Halevi, A. Hasson and F. Jahnke, [*A conjectural classification of strongly dependent fields*](https://arxiv.org/abs/1805.03814v2), Bull. Symb. Log. 25 (2019), in the version on arXiv. I. Kaplan, T. Scanlon and F. O. Wagner ([arXiv:1009.5421v1](https://arxiv.org/abs/1009.5421v1), page 1) refer for it to F. O. Wagner, *Simple theories* (2000), Conjecture 5.6.15. Halevi, Hasson and Jahnke have the conjecture for supersimple fields as well, with the conclusion that the field is also perfect.

**Theorem.** Suppose that the four theorems below are true. Then there is a countable simple field of characteristic zero that is not pseudo-algebraically closed. So the simple fields conjecture is false.

Nothing is said here about fields of positive characteristic or about supersimple fields. The field of the theorem is not supersimple, because a stable field with a supersimple theory is superstable, and infinite superstable fields are algebraically closed (G. Cherlin and S. Shelah, [*Superstable fields and groups*](https://doi.org/10.1016/0003-4843(80)90006-6), Ann. Math. Logic 18 (1980)).

That a stable field which is not separably closed is a counterexample to the simple fields conjecture was known: stable theories are simple, and by a theorem of J.-L. Duret a stable pseudo-algebraically closed field is separably closed. Halevi, Hasson and Jahnke say this after their Conjecture 1.1. For the field here it also follows from Remark 5.6 of the paper, by which the field is not large, because pseudo-algebraically closed fields are large.

| In the sources | In Lean, in `Challenge.lean` |
|---|---|
| Simple theories (K. Tent and M. Ziegler, *A course in model theory*, Definition 7.2.1) | `Formula.HasTreePropertyIn`, `Theory.IsSimple` |
| Pseudo-algebraically closed fields (M. D. Fried and M. Jarden, *Field arithmetic*, Chapter 11) | `P0089.IsPAC` |
| Varieties of general type (Section 2.1 of the paper) | `P0096.GeneralType` |
| The stable field of Theorem 1.1 of the paper is simple and not pseudo-algebraically closed, with the four hypotheses | **`P0094.exists_simple_not_isPAC`** |
| The simple fields conjecture is false, with the four hypotheses | `P0094.not_forall_simple_isPAC` |

The definition of pseudo-algebraically closed fields speaks of ideals of polynomial rings. That it agrees with the definition with varieties is proved in the library for the entry [P0089](../P0089), for geometrically integral, separated schemes of finite type (`P0089.isPAC_iff_forall_scheme`). The entry [P0096](../P0096) contains three tests of the definition of general type.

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

The main file is [`Formalized/P0094.lean`](../Formalized/P0094.lean). The field $`K`$ and the proof that it is stable are those of the entry [P0093](../P0093), which explains them.

**1. Stable theories are simple** (`Formalized/Common/StableSimple`). Suppose that $`\varphi(x; y)`$ has the tree property. Then there are binary trees of every height for $`\varphi`$: the nodes are parameters $`c`$, the leaves are tuples $`a`$, and $`\varphi(a; c)`$ tells whether $`a`$ lies on one or on the other side of $`c`$. For the induction take the tree of height $`n`$ above one successor of a node. It has finitely many leaves, and each of them satisfies fewer than $`k`$ of the formulas at the successors. So all its leaves violate the formula at some other successor, which becomes the new root. By a lemma of W. Hodges (*Model Theory*, Lemma 6.7.9) binary trees of large height contain long half-graphs, and so $`\varphi`$ has the order property.

**2. A curve without rational points** (`Formalized/P0093/Field`, `Formalized/P0093/Witness`). Let $`k \subseteq K`$ be the field of the algebraic numbers. All points of the curve $`y^2 = x^5 - 1`$ over $`K`$ have coordinates in $`k`$, because the curve is of general type and $`k \preceq K`$ (Lemma 5.4 of the paper). There is an element $`t`$ of $`K`$ such that $`t - c`$ is not a square in $`K`$ for any $`c \in k`$. Let $`C`$ be the plane curve $`y^2 = (x^2 + t)^5 - 1`$. It is absolutely irreducible, because $`(x^2 + t)^5 - 1`$ has a simple zero in the algebraic closure. Suppose that $`(x, y)`$ is a point of $`C`$ over $`K`$. Then $`(x^2 + t, y)`$ is a point of the first curve, so $`c = x^2 + t`$ belongs to $`k`$. But $`t - c = -x^2`$ is a square in $`K`$, because $`-1`$ is a square in $`k`$. This is a contradiction.

Remark 5.6 of the paper has a similar curve, $`y^2 = t^5 x^{10} - 1`$. Its only points over $`K`$ are $`(0, i)`$ and $`(0, -i)`$ with $`i^2 = -1`$, and so $`K`$ is not large. The theorem of Duret is not used here.

## What is not formalized

* The four theorems above.
* The relation between the definition of general type with function fields and the usual one on smooth projective varieties.
* The steps from the cited theorems to the four hypotheses, such as the passage from the complex numbers to other fields.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [TauCeti](https://github.com/TauCetiProject/TauCeti) (for valuation rings of function fields, for Kähler differentials, for minimal polynomials over integrally closed rings, for homomorphisms of finitely generated algebras to algebraically closed fields, for rings of germs, and for polynomials in two variables). Both are under the Apache License 2.0. One file in `Formalized/Vendor`, with the definition of stable theories, is copied from [PaperLib](https://github.com/google-deepmind/formal-papers), which is under the same licence. The files in `Formalized/P0096` were written for the entry [P0096](../P0096) of this repository.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the sources say, and that the hypotheses say what the cited theorems say, was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
