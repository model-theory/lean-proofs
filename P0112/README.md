# A dichotomy for Morley sequences in supersimple theories

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorems 1.3, 1.6 and 1.7 of the paper

> *A dichotomy for Morley sequences in supersimple theories and Kim's pseudolinearity conjecture*, version 1 of 30 December 2026, <https://model-theory.github.io/papers/P0112/>.

**The statements in Lean are those of the paper**, where "finite SU-rank" in Theorem 1.7 means that some number bounds the SU-rank of all elements. **The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $A$ be a set in a model of a simple theory. A sequence $a_0, a_1, \dots$ of tuples is a *Morley sequence* over $A$ if it is indiscernible over $A$ and if, for every $n$, the type of $a_n$ over $A a_0 \dots a_{n-1}$ does not fork over $A$. J. Baldwin, J. Freitag and S. Mutchnik, *Simple homogeneous structures and indiscernible sequence invariants*, [arXiv:2405.08211v3](https://arxiv.org/abs/2405.08211v3), Definition 2.1.6, measure how many terms of an indiscernible sequence are needed in order to see that it is not a Morley sequence. For a complete type $p$ over $A$ let $F_{Mb}(p)$ be the least $n \ge 1$ such that, for every sequence $a_0, a_1, \dots$ of realizations of $p$ that is indiscernible over $A$ and is not a Morley sequence over $A$, the type of $a_n$ over $A a_0 \dots a_{n-1}$ forks over $A$. If there is no such $n$, then $F_{Mb}(p) = \infty$. Their Question 4.14 is: *Let $`T`$ be supersimple, and $`p`$ a complete type. Is $`F_{Mb}(p)`$ either $`1`$ or $`\infty`$?*

For example, let $p$ be the type of a generic point of the plane over an algebraically closed field. Let $f$ be a polynomial of degree $k - 1$ with generic coefficients, and take a sequence of generic points of its graph that are independent over the coefficients. Then any $k$ of them are independent, but $k + 1$ of them are not. So $F_{Mb}(p) = \infty$. In stable theories every finite value occurs (their Theorem 4.19). In supersimple theories the answer was known if $T$ is superstable of finite rank, or supersimple of finite rank and ω-categorical (Corollary 4.9), or if forking is geometrically trivial (Proposition 4.13).

* **Theorem 1.3** (`P0112.fMb_eq_one_or_eq_top`). The answer is yes. If $T$ is supersimple, then $F_{Mb}(p)$ is $1$ or $\infty$ for every complete type $p$ over a set, in finitely or infinitely many variables.
* **Theorem 1.6** (`P0112.fMb_eq_one_or_eq_top_of_isRegular`). Let $T$ be simple, and let $b_1, \dots, b_n$ be independent over $A$, such that the type of each $b_i$ over $A$ is regular. Then $F_{Mb}(p)$ is $1$ or $\infty$ for the type $p$ of $b_1 \dots b_n$ over $A$.

Which types have the value $1$? A type $p$ over $A$ has *algebraic forking* if $\mathrm{acl}^{eq}(Aa) \cap \mathrm{acl}^{eq}(AB) \ne \mathrm{acl}^{eq}(A)$ for all realizations $a$ of $p$ and all sets $B$ such that the type of $a$ over $AB$ forks over $A$. Then $F_{Mb}(p) = 1$ (Baldwin, Freitag and Mutchnik, Proposition 2.1.10). Their Question 4.10 asks whether the converse is true in supersimple theories of finite rank, and their Question 4.15 whether a regular type $p$ with $F_{Mb}(p) = 1$ in a supersimple theory must have algebraic forking or a trivial pregeometry.

* **Theorem 1.7 (i)** (`P0112.hasAlgebraicForking_iff`). The first answer is yes. Let $T$ be supersimple of finite SU-rank: some number bounds the SU-rank of all elements of models of $T$. Then a complete type $p$, in finitely or infinitely many variables, has algebraic forking if and only if $F_{Mb}(p) = 1$.
* **Theorem 1.7 (ii)** (`P0112.exists_isRegular_not_hasAlgebraicForking`). The second answer is no. There are an ω-stable theory and a regular type $p$ over the empty set such that $F_{Mb}(p) = 1$, but the pregeometry of $p$ is not trivial, and $p$ does not have algebraic forking.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| dividing and forking | `P0112.Divides`, `P0112.Forks`, `P0112.TypeForks` |
| simple theories, supersimple theories | `Theory.IsSimple`, `P0112.IsSupersimple` |
| Morley sequences | `P0112.IsIndiscernible`, `P0112.DependsAt`, `P0112.IsMorleySequence` |
| the invariant $F_{Mb}(p)$, Definition 1.1 | `P0112.CompleteType`, `P0112.IsEnough`, `P0112.FMb` |
| regular types, Definition 3.1 | `P0112.IsRegular` |
| **Theorem 1.3, the answer to Question 1.2** | **`P0112.fMb_eq_one_or_eq_top`** |
| **Theorem 1.6** | **`P0112.fMb_eq_one_or_eq_top_of_isRegular`** |
| algebraic forking, trivial pregeometries (Section 1.2) | `P0112.HasAlgebraicForking`, with `P0112.IsAlgebraicClass`; `P0112.HasTrivialPregeometry` |
| finite SU-rank, ω-stable theories | `P0112.HasBoundedSURank`, with `P0112.SURankGE`; `P0112.IsOmegaStable` |
| **Theorem 1.7 (i) and (ii)** | **`P0112.hasAlgebraicForking_iff`, `P0112.exists_isRegular_not_hasAlgebraicForking`** |

The textbooks work in a monster model. In `Challenge.lean` the set $A$ lies in an arbitrary model of $T$, and new elements are taken from elementary extensions.

## The proof in Lean

The main files are [`Formalized/P0112.lean`](../Formalized/P0112.lean), [`Formalized/P0112/RegularTypes.lean`](../Formalized/P0112/RegularTypes.lean) and, for Theorem 1.7, [`Formalized/P0112/ValueOne.lean`](../Formalized/P0112/ValueOne.lean). The proof works in a monster model. An *$`m`$-witness* for a type over $A$ is a sequence of realizations that is indiscernible over $A$ and not a Morley sequence over $A$, although its first $m$ terms are independent over $A$ (`Formalized/P0112/Witness.lean`). For $m \ge 2$ there is an $`m`$-witness for $p$ if and only if $F_{Mb}(p) \ge m$. So one has to show that a type with a $`2`$-witness has an $`m`$-witness for every $m$.

**1. Reduction to regular types** (`Formalized/P0112/Dichotomy.lean`). A type and its nonforking extensions have the same witnesses, and so do two tuples that dominate each other. In a supersimple theory every finite tuple is, over a suitable model $C$, domination equivalent to a tuple of independent realizations of regular types (`Formalized/Common/Simple/Decomposition.lean`).

**2. One regular type** (`Formalized/P0112/RegularTypes.lean`). Coordinates that can be left out without destroying the witness are left out. Then any two of the regular types are not orthogonal, and all of them can be replaced by one. Its realizations are called points. Forking defines a pregeometry on the points (`Formalized/P0112/Span.lean`).

**3. Functions** (`Formalized/P0112/GraphData.lean`). Now let the terms of the sequence be tuples $(y_i, z_i)$ of points, and let $k \ge 2$ be the largest number such that the first $k$ terms are independent. They are regarded as points on the graph of a function $z = f(y)$ in a family with $k$ degrees of freedom: the values $t_1, \dots, t_k$ at fixed arguments can be chosen freely, and they determine the function.

**4. Composition** (`Formalized/P0112/Columns.lean`). The values $t_i$ and the coordinates of $y$ are regarded as functions of a new argument $x$. All these functions are copies of $f$. They have a common argument by the independence theorem. Then $z$ becomes a function of $x$, and the graph point $(x, z)$ has the same type over $C$ as $(y, z)$.

**5. The count** (`Formalized/P0112/Array.lean`). The new function belongs to a family with at least $2k - 1$ degrees of freedom. So its graph points give a $(2k - 1)$-witness for the same type, and $2k - 1 \ge k + 1$. By induction there is an $`m`$-witness for every $m$.

**6. Types with $`F_{Mb}(p) = 1`$** (`Formalized/P0112/ValueOne/`). That algebraic forking implies $F_{Mb}(p) = 1$ is true in every theory (`AlgebraicForking.lean`). Conversely let $F_{Mb}(p) = 1$, and let $a$ be a finite realization of $p$ that depends on $b$ over $A$. A chain of conjugates, along which the SU-rank of $a$ grows, gives a conjugate $u$ of $a$ over $A$ that is independent from $b$ over $Aa$ and from $a$ over $Ab$, but not from $a$ over $A$ (`Chain.lean`). The strong type of $u$ over $Aa$ is a class of a type-definable equivalence relation on the conjugates of $(a, u)$ over $A$. This class has boundedly many conjugates over $Aa$ and over $Ab$, but not over $A$. If some number bounds the SU-rank of the elements, then no tuple of a given length depends on more than a fixed number of members of an independent family. By means of this bound we find an $A$-definable relation $R$ such that the set $R(a, u, \cdot)$ is the same for all pairs in the class, but not for independent pairs (`EquivOn.lean`, `Cloud.lean`, `Configuration.lean`, `Quotient.lean`). The code of this set is an imaginary element in $\mathrm{acl}^{eq}(Aa) \cap \mathrm{acl}^{eq}(Ab)$ that is not in $\mathrm{acl}^{eq}(A)$ (`ImaginaryElement.lean`, `BoundedRank.lean`, `Converse.lean`).

**7. The example** (`SpaceTheory.lean`, `SpaceForking.lean`, `SpaceType.lean`, `SpaceImaginary.lean` and `SpaceOmegaStable.lean` in the same folder). This is a vector space over the field with two elements with a predicate for an infinite linearly independent set $\Gamma$ such that the quotient by the span of $\Gamma$ is infinite, as in the paper. The type $p$ is the type of the elements outside of this span.

The files in `Formalized/Common/Simple` prove what is needed about simple theories: Kim's lemma, symmetry and transitivity of nonforking, the independence theorem, and facts on Morley sequences and on regular types. `Formalized/Common/Simple/Calculus.lean` contains a tactic, `indep`, that finds the steps "by symmetry, monotonicity and transitivity". [`Solution.lean`](Solution.lean) proves that the definitions of `Challenge.lean` agree with those of the library, and it derives Theorem 1.6 over a set in an arbitrary model from the theorem in the library, which is about a small model in a monster model.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The composed function | may belong to another type; so the paper compares the values of $F_{Mb}$ for many types ("linked types", Section 6.1) and assumes that there is a largest finite value | belongs to the same type, because the sequence is chosen such that it becomes a Morley sequence if any coordinate is left out; then an $`m`$-witness gives an $(m + 1)$-witness, for $m \ge 2$ |
| Decomposition into regular types | uses that the SU-rank is an ordinal | uses that there is no infinite sequence of forking extensions |
| Regular types have weight one | by the pregeometry | directly from the definition |
| Theorem 1.7 (i): dependent copies of $a$ | over a larger set of parameters, $a$ is replaced by independent elements of SU-rank $1$; a lemma on canonical bases leads back to $A$ | works over $A$ with a chain of conjugates of $a$, along which the SU-rank of $a$ grows |
| Theorem 1.7 (i): imaginary elements | uses the theorem of S. Buechler, A. Pillay and F. O. Wagner (J. Amer. Math. Soc. 14, 2001) that supersimple theories eliminate hyperimaginaries | does not use this theorem; the imaginary element is constructed from the bound for the rank |
| Theorem 1.7 (i): algebraic forking implies $F_{Mb}(p) = 1$ | cited | proved |
| Facts on simple theories | cited | proved, from the theory of Kim-independence in NSOP₁ theories (`Formalized/Common/NSOP1`), because in simple theories Kim-independence is nonforking |

Theorem 1.5 of the paper, Kim's pseudolinearity conjecture for all simple theories, is proved in the folder [`P0112b`](../P0112b), in the case that the points of the curves are pairs of tuples of elements. The theorems above do not use it. Not formalized: the remark that Theorem 1.3 also holds for types of hyperimaginaries.

In Theorem 1.7 (i) a theory has finite SU-rank if some number bounds the SU-rank of all elements. A weaker condition is that every type of a finite tuple has finite SU-rank; then there can be elements of arbitrarily large finite rank. The paper does not define the term, and its proof needs only the weaker condition. The construction of the imaginary element in step 6 does not work in this generality. For such theories `Formalized/P0112/ValueOne.lean` has the same equivalence under the additional hypothesis that $T$ eliminates hyperimaginaries (`P0112.hasAlgebraicForking_iff_fMb_eq_one_of_eliminatesHyperimaginaries`). By the theorem of Buechler, Pillay and Wagner this hypothesis is always satisfied, but their theorem is not formalized. So this version is not among the theorems of `Challenge.lean`.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. Parts of other files of TauCeti and PaperLib are copied to `Formalized/Vendor`. All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
