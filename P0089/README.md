# Two existential quantifiers, but not one, define henselian valuation rings with pseudo-algebraically closed residue field

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorems, 1.2 and 1.3, of the paper

> *Two existential quantifiers, but not one, define henselian valuation rings with pseudo-algebraically closed residue field*, version 2 of 1 January 2027, <https://model-theory.github.io/papers/P0089/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A field $`k`$ is *pseudo-algebraically closed* (PAC) if every geometrically integral variety over $`k`$ has a $`k`$-rational point. Let $`k`$ be such a field, and suppose that $`k`$ does not contain the algebraic closure of its prime field. A. Fehm proved that the valuation ring $`\mathcal{O}`$ of every henselian valued field with residue field $`k`$ is defined by an existential formula of the language of rings without parameters ([arXiv:1307.1956v2](https://arxiv.org/abs/1307.1956v2), Theorem 3.5). One formula works for all henselian valued fields whose residue field is elementarily equivalent to $`k`$. The quantifiers of such a formula are the unknowns of systems of polynomial equations and inequations, and Fehm's proof uses more than two of them.

S. Anscombe and B. Boissonneau, *Elimination results for tame fields with finite residue fields*, [arXiv:2604.26129v1](https://arxiv.org/abs/2604.26129v1), Question 3.11, asked: "Is $`\mathcal{O}_v`$ definable by a formula that is $`\exists_2`$, or $`\exists_1`$, or even separated?" Here $`\exists_n`$ stands for $`n`$ existential quantifiers in front of a quantifier-free formula, and finite conjunctions and disjunctions of such formulas are allowed as well (Section 2 of the article; S. Anscombe and A. Fehm, [arXiv:2405.12771v4](https://arxiv.org/abs/2405.12771v4), Definition 2.3). A *separated* formula has the form $`\exists y\; g(x)=h(y)`$ with a polynomial $`g`$ and a rational function $`h`$. For finite residue fields, the article of Anscombe and Boissonneau has a separated formula.

| Formulas | Answer | In the paper | In Lean, in `Challenge.lean` |
|---|---|---|---|
| two quantifiers | yes, for every field $`k`$ as above | Theorem 1.2 | **`P0089.exists_two_quantifier_formula`** |
| two quantifiers, explicitly | $`\mathcal{O}=\lbrace z/(f(y)f(z)) : y,z\in K\rbrace`$ for every nonconstant monic polynomial $`f`$ with integer coefficients whose image over $`k`$ is separable and has no zero in $`k`$; there are such polynomials | Theorem 1.2 | **`P0089.eq_valuationRing`** |
| finite conjunctions and disjunctions of formulas with one quantifier, which may contain a symbol for the inverse | no, for every PAC field $`k`$: none of them defines $`k[[t]]`$ in the single field $`k((t))`$ | Theorem 1.3 | **`P0089.powerSeries_not_definable`** |
| finite conjunctions and disjunctions of formulas with one quantifier; separated formulas | no, for every PAC field $`k`$: none of them defines $`\mathcal{O}`$ in all henselian valued fields whose residue field is elementarily equivalent to $`k`$ | the text after Theorem 1.3 | **`P0089.no_one_quantifier_formula`** |

There is no assumption on the characteristic of the valued field $`K`$ or on the value group, and the trivial valuation is allowed. So for every field $`k`$ as in the question, exactly two quantifiers are needed. The last two theorems do not exclude fields $`k`$ that contain the algebraic closure of their prime field. For these fields more is known: no existential formula of the language of rings defines $`k[[t]]`$ in $`k((t))`$, whatever the number of its quantifiers is (S. Anscombe and A. Fehm, [arXiv:1602.01233v1](https://arxiv.org/abs/1602.01233v1), Corollary 6.6). For smaller classes of valued fields one quantifier can be enough. J. Derakhshan and A. Macintyre ([Confluentes Math. 15 (2023)](https://doi.org/10.5802/cml.96), Lemma 2.3) show this for the henselian valued fields of characteristic $`0`$ with the residue characteristic $`p`$ and the ramification index $`e`$, whatever the residue field is: if $`n > e`$ is not divisible by $`p`$, then the formula $`\exists y\; 1 + p x^n = y^n`$ defines $`\mathcal{O}`$. The field $`k((t))`$ has the same characteristic as $`k`$, so it is not of this kind.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Section 2: pseudo-algebraically closed fields | `P0089.IsPAC` |
| Section 1: fields that contain the algebraic closure of their prime field | `P0089.ContainsAlgClosurePrimeField` |
| Section 1: a formula defines the valuation ring in all henselian valued fields whose residue field is elementarily equivalent to $`k`$ | `P0089.ElemEquiv`, `P0089.definedSet`, `P0089.DefinesValuationRings` |
| Section 1: separated formulas | `P0089.separatedSet` |
| Section 1: the language of fields | `P0089.FieldFunc`, `P0089.fieldLanguage`, `P0089.fieldStructure` |
| Section 1: the formulas in Theorem 1.3 | `P0089.IsCombination` |

## The proof in Lean

The files are in [`Formalized/P0089`](../Formalized/P0089).

* **The polynomial** (`IntPoly`). Since $`k`$ does not contain the algebraic closure of its prime field, some monic irreducible polynomial over the prime field has no zero in $`k`$. After a change of the variable, its coefficients are the images of integers. This gives $`f`$.
* **A curve over the residue field** (`Curve`). For every $`c\in k`$ there are $`a,b\in k`$ with $`cf(a)f(b)=b`$ and $`cf(a)f'(b)\ne 1`$. If $`c\ne 0`$, then this is a point on the curve $`cf(Y)f(Z)=Z`$. In suitable coordinates the curve is given by a polynomial that is irreducible over the algebraic closure of $`k`$, by Eisenstein's criterion. So it has a point, because $`k`$ is PAC.
* **Hensel's lemma** (`Valuation`). For all $`y,z\in K`$ the element $`1/f(y)`$ lies in $`\mathcal{O}`$, as in Fehm's article, and so does $`z/f(z)`$. Conversely, let $`x\in\mathcal{O}`$ have the residue $`c`$. One lifts $`a`$ to an element $`y`$ of $`\mathcal{O}`$ and finds a zero $`z`$ of the polynomial $`xf(y)f(Z)-Z`$ with the residue $`b`$. Then $`x=z/(f(y)f(z))`$.
* **Elementary equivalence** (`Positive`). The property of $`k`$ that is used here is expressed by a first-order sentence. So it holds in every field that is elementarily equivalent to $`k`$. This file also writes down the formula $`\exists y\,\exists z\; x\,f(y)f(z)=z`$.
* **One quantifier: from $`k((t))`$ to $`k`$** (`Descent`, `All`). Suppose that a formula $`\Phi`$ as in Theorem 1.3 defines $`k[[t]]`$ in $`k((t))`$. Then it is true in $`k((t))`$ at all elements of $`k`$. A witness in $`k((t))`$ that is algebraic over $`k`$ lies in $`k`$, and any other witness can be replaced by an element of $`k`$, because only finitely many elements are excluded. So $`\Phi`$ is true in $`k`$ at all elements of $`k`$.
* **A field of series in an ultrapower of $`k`$** (`All/Large`, `All/Ultrapower`). Let $`F`$ be the field of the elements of $`k`$ that are algebraic over the prime field. We consider generalized power series in $`s`$ with coefficients in $`F`$ and exponents in $`\mathbb{Q}`$, and the field $`L`$ of all these series that are algebraic over $`F(s)`$. Every finitely generated $`F`$-subalgebra of $`L`$ embeds into $`k((t))`$ (see the last point). So it has a homomorphism to $`k`$ over $`F`$, because $`k`$ is PAC. Hence $`L`$ embeds into an ultrapower $`k^*`$ of $`k`$. The formula $`\Phi`$ is true in $`k^*`$ at all elements, and so at $`s^{-1}`$.
* **The witnesses** (`All/HahnClosed`). Every element $`x`$ of $`k^*`$ that is algebraic over $`L`$ lies in $`L`$. To see this, let $`\Omega`$ be an algebraic closure of $`F`$. The field of generalized power series over $`\Omega`$ is algebraically closed. So the minimal polynomial of $`x`$ over $`L`$ has a zero $`\beta`$ in this field. The Galois group of $`\Omega`$ over $`F`$ acts on the coefficients of the series, and the orbit of $`\beta`$ is finite. By Lagrange interpolation, every coefficient of $`\beta`$ is the value at $`\beta`$ of a polynomial over $`L`$. The value of this polynomial at $`x`$ is an element of $`k^*`$ that is algebraic over $`F`$, and so it lies in $`F`$. It follows that all coefficients of $`\beta`$ lie in $`F`$, and that $`x`$ lies in $`L`$. Therefore $`\Phi`$ is true in $`L`$ at $`s^{-1}`$.
* **Expansion** (`All/Expansion`, `All/Transfer`). Finitely many witnesses generate a finite extension $`E`$ of $`F(s)`$ in $`L`$. Among the elements of $`E`$ there is an element $`\pi`$ of least positive order, and every element of $`E`$ has an expansion in powers of $`\pi`$ with coefficients in $`F`$. This gives an embedding of $`E`$ into $`F((t))`$, and hence into $`k((t))`$, that maps $`s^{-1}`$ to an element outside $`k[[t]]`$. The formula $`\Phi`$ is true in $`k((t))`$ at this element, a contradiction.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Hensel's lemma for the first two theorems | is applied to the variable $`y`$; so a point with $`f'(a)\ne 0`$ is needed, and the elements of the maximal ideal are treated separately | is applied to the variable $`z`$; the condition is $`cf(a)f'(b)\ne 1`$, and all elements of $`\mathcal{O}`$ are treated together |
| The curve $`cf(Y)f(Z)=Z`$ | a third variable excludes the points with $`f'(Y)=0`$ | in the coordinates $`Z`$ and $`U=1/(Y(f(Z)-Zf'(Z)))`$ every point is as required |
| The polynomial $`f`$ | is monic | the proof only needs that its leading coefficient is not zero in $`k`$; the statement is the one of the paper |
| The existence of $`f`$ | the minimal polynomial of a generator of a finite Galois extension of the prime field, after a change of the variable | an irreducible polynomial over the prime field without zeros in $`k`$, by a theorem of I. M. Isaacs, after a change of the variable |
| The extension $`k^*`$ of $`k`$ | an elementary extension from the compactness theorem | an ultrapower |
| The field of series in $`k^*`$ | $`F((s))`$ | the field $`L`$ of the generalized power series with exponents in $`\mathbb{Q}`$ that are algebraic over $`F(s)`$ |
| The witnesses in $`k^*`$ | lie in finite extensions of $`F((s))`$. These are complete fields with the residue field $`F`$, by Hensel's lemma, and so they are isomorphic to $`F((t))`$ | lie in $`L`$. This follows from Galois theory and interpolation, and from the theorem that the generalized power series over an algebraically closed field with exponents in $`\mathbb{Q}`$ form an algebraically closed field |
| The embedding of $`E`$ into $`F((t))`$ | from the structure theory of complete fields with a discrete valuation | an expansion in powers of one element; $`E`$ is a finite extension of $`F(s)`$ and not complete |
| Formulas with a symbol for the inverse | are replaced by formulas of the language of rings | are treated directly; a term in one variable is given by a rational function, up to finitely many arguments |

Theorem 1.3 is true for every *large* field $`k`$, that is, for every field $`k`$ that is existentially closed in $`k((t))`$; the paper says this at the end of Section 4. The library proves it in this form (`P0089.IsLarge.not_forall_realize_iff` in [`Formalized/P0089/All.lean`](../Formalized/P0089/All.lean)). The file `PACSchemes` proves that the definition of PAC fields by ideals, which is used here, agrees with the one by varieties. The files `PACExtension` and `Negative` contain another proof of a weaker result: in every characteristic there is a field $`k`$ as in the question for which one quantifier does not suffice. The four theorems do not use these three files.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) (among other things for henselian rings and for the valuation of a field of generalized power series) and [PaperLib](https://github.com/google-deepmind/formal-papers) (for the theorem that the field of generalized power series over an algebraically closed field is algebraically closed if the group of exponents is divisible). All of them are under the Apache License 2.0. The files of PaperLib that are needed are copied to `PaperLib`.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
