# Formulas without quantifiers are stable in globally valued fields

**I. Ben Yaacov and E. Hrushovski announced this theorem**, in slides of [2013](https://ivv5hpp.uni-muenster.de/u/tent/benyaacov.pdf) (frame 10) and, with an outline of a proof, of [2017](https://web.archive.org/web/20230610185045/https://www.math.uni.wroc.pl/~rzepecki/bedlewo/slides/Hrushovski.pdf) (pages 22–28), and again in [2022](https://www.math.uni.wroc.pl/~pkowa/Slides22/Hrushovski.pdf) (page 28) and [2024](https://web.archive.org/web/20240924060005/https://mordell.org/slides/Hrushovski.pdf) (page 27) together with K. Adiprasito.

This folder contains a proof in [Lean 4](https://lean-lang.org/). The theorem is Corollary 1.2 of the paper

> *Stability of existentially closed globally valued fields*, contributed by Yawara Ishida and Kota Takeuchi, hexagon:2701.00452v1, <https://hexagonmath.org/2701.00452>,

which does not claim that it is new. **The main theorem of the paper, Theorem 1.1 on formulas with quantifiers, is not formalized.**

**The statement in Lean is that of the paper. The proof is not the one of the paper**: the paper uses alterations, the Picard scheme and canonical heights on abelian varieties, and here determinants take their place ([below](#where-the-proof-leaves-the-paper)). No theorem is assumed or quoted without proof.

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the theorem and all definitions that it needs beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly this statement ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A *globally valued field* is a field $K$ with a function $h$ that assigns a height to every finite tuple of elements of $K$ and satisfies a product formula. Examples are the field of algebraic numbers with the Weil height, and the algebraic closure of a field of rational functions. The height of an element is $\mathrm{ht}(c) = h(1, c)$. For a real number $e$ the globally valued fields with Archimedean error at most $e$ are the models of a theory $`GVF_e`$ in unbounded continuous logic. The formulas of this logic have real values. They are built from heights $`h(p_1(x), \dots, p_n(x))`$ of tuples of polynomials and from equations by continuous functions and by quantifiers, which are suprema and infima over elements of bounded height.

A formula $\varphi(x, y)$, where $x$ and $y$ are tuples of variables, is *stable* in $`GVF_e`$ if for all real numbers $R$ and $\delta > 0$ there is a number $n$ such that no model of $`GVF_e`$ contains tuples $x_1, \dots, x_n$ and $y_1, \dots, y_n$ of elements of height at most $R$ for which there is a real number $\gamma$ with

$$\varphi(x_i, y_j) \le \gamma \ \text{ for } i < j \qquad\text{and}\qquad \varphi(x_i, y_j) \ge \gamma + \delta \ \text{ for } i > j .$$

**Theorem.** For every real number $e$ all formulas without quantifiers are stable in $`GVF_e`$.

For example, the heights of $x - y$ and of other polynomials in two elements $x$ and $y$ of bounded height cannot be used to put long sequences in order, with a fixed gap between the values. That heights have this property is not clear in advance, because they are defined by maxima, and the maximum norm of vectors does not have it (Section 1.2 of the paper).

| In the paper, or in *Globally valued fields: foundations* ([arXiv:2409.04570v2](https://arxiv.org/abs/2409.04570v2)) | In Lean, in `Challenge.lean` |
|---|---|
| global heights with Archimedean error at most $e$, the models of $`GVF_e`$ (*foundations*, Definitions 1.1 and 11.8) | `GVF.TupleFun`, `GVF.IsGlobalHeight` |
| the height of an element (*foundations*, Example 11.4) | `GVF.ht` |
| formulas and their values (*foundations*, Definition 11.5) | `GVF.Formula`, `GVF.Formula.value` |
| formulas without quantifiers | `GVF.Formula.IsQuantifierFree` |
| stable formulas (Definition 2.2) | `GVF.HasOrderedTable`, `GVF.IsStable` |
| **Corollary 1.2** | **`P0160.gvf_quantifierFree_stable`** |

In the original definitions a structure is a set with operations, heights and a gauge that satisfy certain bounds, and $`GVF_e`$ is a set of sentences whose models are the globally valued fields with Archimedean error at most $e$. In `Challenge.lean` all structures are globally valued fields. The library has the theorem for the structures in the original sense, too (`P0160.isStableFormula_of_isQF` in [`Formalized/P0160/FullSymmetry.lean`](../Formalized/P0160/FullSymmetry.lean)). The tuple $0$ has the height $-1$ and not $-\infty$, because the values of formulas have to be real numbers; Example 11.4 of *foundations* makes the same convention. The polynomials in the formulas have coefficients in $\mathbb N$, because the language has only the symbols $+$, $\cdot$, $0$ and $1$; a polynomial with integer coefficients is obtained with one more variable, which has the value $-1$, an element of height $0$. In the paper $e \ge 0$; for $e < 0$ the theory $`GVF_e`$ has no models.

**What is in the paper, but not here.** The main theorem (Theorem 1.1) says that all formulas, also those with quantifiers, are stable in the model companion of $`GVF_e`$, that is, in the theory of the existentially closed globally valued fields. Theorem 9.4 is about definably closed subfields, and Proposition 10.1 about superstability. These are not formalized. That the model companion exists is the subject of the entry [P0102](../P0102/README.md).

## The proof in Lean

The names below are files in [`Formalized/P0160`](../Formalized/P0160), if nothing else is said.

1. **Copies of a field, indexed by the rational numbers** (`Formalized/Common/IteratedUltrafilter`, `System`, `Ultrapower`, `Exchange`). Suppose that a formula without quantifiers is not stable. By iterated ultrapowers one obtains a globally valued field $L$ in which every finite set $F$ of rational numbers has a subfield $`L_F`$, and on which the order preserving maps from $\mathbb Q$ to itself act by embeddings that preserve heights. An element of $`L_{\{p\}}`$ has the *position* $p$, and it has a copy in every other position. There are tuples $x$ and $y$ of the position $0$ such that the formula has different values at $`(x, y_p)`$ for $p > 0$ and for $p < 0$, where $`y_p`$ is the copy of $y$. So it suffices that the height of every tuple of polynomials in $`(x, y_p)`$ is the same for $p > 0$ and for $p < 0$.
2. **Places that are not trivial on one of the two fields** (`Places`, `Symmetry`, `SystemPlaces`, `Recurrence`, `TensorNorm`, `Changes`, `ActivePlaces`, `ActiveIntegral`, `PositionFunctions`). The height of a countable field is an integral over absolute values (*places*); this is proved in the files of P0102. Fix an interval around $0$, and let $K$ be the field of the elements whose support lies outside of it. At almost every place that is not trivial on the field of the position $0$ or on that of the position $p$, the largest absolute value of sums $`\sum_k x_k\, \psi_{ik}`$ with $`x_k`$ of the position $0$ and $`\psi_{ik}`$ of the position $p$ is the infimum of countably many upper bounds, one for every change of the $`x_k`$ by an affine map over $K$. In these bounds the two factors are separated. For functions of this kind the integrals for $p > 0$ and for $p < 0$ agree, by an argument on exchangeable sequences of events (`Formalized/Common/ExchangeableEvents`, `Formalized/Common/ConeLaw`).
3. **Two conditions are not satisfied at once** (`Remainder`, `Functionals`, `Copies`, `Codimension`, `CodimensionLimit`, `IndependentTuples`, `ResidueField`, `ResidueGauss`). Consider the places that are trivial on both fields. Almost none of them satisfies two independent algebraic conditions between elements of the two positions. To see this one takes many copies, forms a large determinant of monomials, estimates it at every place, and uses that the product formula gives the integral $0$.
4. **Symmetry for points of a curve** (`CurveKernel`, `CurveFamily`, `TypedColumns`, `FamilyMatrix`, `PointLocal`, `FamilyPairs`, `FamilyInequality`, `FamilyIntegral`, `FamilySymmetry`). Let $`P_{p,r}`$, for finitely many $r$, be points of a plane curve over the field of the position $0$ that move with $p$. For polynomials $`f_i`$ over this field the sum over $r$ of the integrals of $`\log\max_i |f_i(P_{p,r})|`$ does not depend on $p$, if the *energy*, the sum of the integrals of $`\log^+ (1/\mathrm{dist}(P_{p,r}, P_{q,r'}))`$ over the places that are trivial on this field, is the same for all $p \ne q$. The proof compares determinants of matrices whose entries are the values of a kernel with a pole along the diagonal of the curve, for copies in many positions on one side of $0$ for the rows and on the other side for the columns.
5. **Induction on the transcendence degree** (`Conjugates`, `Amalgam`, `GenericFamily`, `CurveIdeal`, `Divisor`, `LinearForms`, `Energy`, `CurveDefect`, `SymmetryStep`, `CurveReduction`, `FullSymmetry`). Let $T$ be an algebraically closed field of elements of the position $0$ for which the theorem is known, and $t$ a further element. A tuple of functions with constants in the algebraic closure of $T(t)$ is given by polynomials in a generic point of a curve over $T$. By step 3, at the places that are trivial on both fields its largest absolute value is a product of distances between the generic point and the points of a divisor on the curve, which move with $p$. The energy of these points is symmetric because the theorem is known for $T$, and step 4 applies.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The indiscernible sequence | a construction of Ehrenfeucht and Mostowski in existentially closed fields | iterated ultrapowers of an arbitrary globally valued field (step 1) |
| Symmetry of integrals at places that are not trivial on $K$ | inner products in a Hilbert space (Lemma 6.2) | measures of intersections of sets (step 2) |
| The places that are trivial on both factors have codimension one (Proposition 5.1) | a polynomial that vanishes on many copies of a set of codimension two, by Siegel's lemma | the same idea, with a determinant of monomials in place of Siegel's lemma (step 3) |
| Places that are trivial on both factors | prime divisors on a product of two smooth projective varieties, which exist by a theorem of A. J. de Jong on alterations. The difference of the two heights is a homomorphism on the Picard group of the product. It vanishes by the theory of the Picard scheme, the Poincaré bundle and canonical heights on abelian varieties | curves over fields of smaller transcendence degree, and determinants with a kernel on the curve (steps 4 and 5) |

**Results of others.** I. Ben Yaacov asked in 2013 whether the model companion of the theory of globally valued fields is stable ([Oberwolfach Rep. 10](https://doi.org/10.4171/OWR/2013/01), page 38). E. Hrushovski conjectured it in 2016, at least for formulas without quantifiers ([slides](https://people.maths.ox.ac.uk/hrushovski/Talks/SAGA16.pdf), Conjecture 5.2). The announcements of the theorem are named at the beginning. M. Szachniewicz, [arXiv:2306.06275v1](https://arxiv.org/abs/2306.06275v1), Section 1.3, cites it from unpublished notes of Ben Yaacov and Hrushovski. The proof in the paper has the same plan as the outline of 2017; the proof in Lean shares with it the distinction between the kinds of places. For algebraically closed fields with one non-Archimedean absolute value I. Ben Yaacov proved that all formulas are stable ([arXiv:0907.4560v2](https://arxiv.org/abs/0907.4560v2), Theorem 2.4 and Corollary 2.10).

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers), and the files on globally valued fields and on unbounded continuous logic that were made for P0102. The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. Lean has checked the proof. That the statement says what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
