# Elimination down to additive formulas in Hahn fields over finite fields

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorems 1.3, 1.5, 1.6 and 4.2 and of Corollaries 1.7 and 4.7 of the paper

> *Elimination down to additive formulas in Hahn fields over finite fields*, version 2 of 1 January 2027, <https://model-theory.github.io/papers/P0087/>.

These are all theorems and corollaries of the paper.

**The statements in Lean are those of the paper. The proof of Theorem 4.2, of which Theorem 1.6 is a special case, follows the idea of the paper, but it replaces the theorems that the paper cites by other arguments. The other proofs are those of the paper**, except for a small change in the proof of Theorem 1.5. The places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the eleven theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $`q`$ be a power of a prime number $`p`$, and let $`K=\mathbb{F}_q((t^{\mathbb{Q}}))`$ be the field of Hahn series with exponents in $`\mathbb{Q}`$ and coefficients in $`\mathbb{F}_q`$, with its natural valuation. S. Anscombe and B. Boissonneau, *Elimination results for tame fields with finite residue fields*, [arXiv:2604.26129v1](https://arxiv.org/abs/2604.26129v1), proved that every formula of the language of valued fields whose free variables stand for elements of the field is equivalent in $`K`$ to a formula $`\exists w\; f(x,w)=0`$ with a polynomial $`f`$ (Theorem 4.8). Here $`x`$ is a tuple of variables, and $`w`$ is a single variable.

A polynomial $`P(x,w)`$ is *additive in* $`w`$ if $`P(x,w+w')=P(x,w)+P(x,w')`$. The *additive fragment* is the set of all formulas that one obtains from the formulas $`\exists w\; P(x,w)=y`$, where $`P`$ is a polynomial over $`\mathbb{F}_p`$ that is additive in $`w`$, by finite conjunctions and disjunctions and by substitution of variables for variables. Question 5.8 in the same article is: "Does $`\mathbb{F}_q((t^{\mathbb{Q}}))`$ admit elimination down to the additive $`\mathfrak{L}_{\mathrm{ring}}`$-fragment?" In other words, is every formula as above equivalent in $`K`$ to a formula in the additive fragment?

The answer is no, for every $`q`$. It depends on the fact that only variables may be substituted for variables. If terms may be substituted as well, then the answer is yes for $`q=2`$ and no for $`q>2`$. An *additive condition* over $`\mathbb{F}_q`$ is a formula $`\exists w\; P(x,w)=g(x)`$, where $`P`$ and $`g`$ are polynomials over $`\mathbb{F}_q`$, and $`P`$ is additive in $`w`$.

| | In the paper | In Lean, in `Challenge.lean` |
|---|---|---|
| For no $`q`$ is every formula equivalent in $`K`$ to a formula in the additive fragment. | the answer to Question 1.2 | **`P0087.not_admitsElimination_additiveFragment`** |
| The reason: in every field of characteristic $`p`$, a formula of the additive fragment that is true for some tuple is true for the tuple $`(0,\dots,0)`$. So $`x\ne 0`$ is not equivalent to such a formula. | Theorem 1.3 | **`P0087.zero_mem_definedSet`** |
| If the additive fragment is enlarged by substitution of terms, then every formula is equivalent in $`K`$ to one of the larger set if and only if $`q=2`$. | Theorems 1.5 and 1.6 | **`P0087.admitsElimination_terms_iff`** |
| For every $`a\ne 0`$ in $`\mathbb{F}_q`$, the elements $`t`$ and $`at`$ satisfy the same additive conditions over $`\mathbb{F}_q`$. | Theorem 1.5 | **`P0087.holds_single_iff`** |
| If $`\ell`$ is a prime divisor of $`q-1`$, then $`t`$ is an $`\ell`$-th power in $`K`$, and $`at`$ is not for some $`a\ne 0`$ in $`\mathbb{F}_q`$. So $`\exists w\; w^\ell=x`$ is not equivalent in $`K`$ to a Boolean combination of additive conditions over $`\mathbb{F}_q`$. | Theorem 1.5 | **`P0087.powers_not_booleanCombination`** |
| If $`q=2`$, then every formula is equivalent in $`K`$ to a finite disjunction of finite conjunctions of additive conditions over $`\mathbb{F}_2`$. | Theorem 1.6 | **`P0087.definedSet_eq_additiveConditions`** |
| Every formula is equivalent in $`K`$ to a Boolean combination of formulas in the additive fragment if and only if $`q=2`$. | Corollary 1.7 | **`P0087.admitsElimination_additiveFragmentBool_iff`** |

If the term $`1`$ may be substituted for $`y`$, then $`x\ne 0`$ is expressed by $`\exists w\; xw=1`$. This is why the larger set needs another example. For $`q=3`$ one can take the squares: $`t`$ is a square in $`K`$, and $`-t`$ is not.

For all $`q`$ there is an elimination of this kind if one may also substitute certain $`(q-1)`$-th roots. Let $`r`$ be the function on $`K`$ with $`r(0)=0`$ such that for every $`a\ne 0`$ the element $`r(a)`$ has the leading coefficient $`1`$ and satisfies $`a=c\,r(a)^{q-1}`$, where $`c`$ is the leading coefficient of $`a`$. An *additive* $`r`$*-condition* is a formula $`\exists w\; c_0(x)w+c_1(x)w^p+\dots+c_m(x)w^{p^m}=g(x)`$, where $`c_0,\dots,c_m`$ and $`g`$ are built from variables and constants for the elements of $`\mathbb{F}_q`$ by addition, multiplication and the function $`r`$. For $`n\ge 1`$ let $`S_n(x_0,\dots,x_{n-1},y)`$ be the relation $`\exists w\; w^{p^n}+x_{n-1}w^{p^{n-1}}+\dots+x_0w=y`$. These relations come from B. Boissonneau's thesis, [University of Münster, 2022](https://doi.org/10.17879/82039669398), Section 2.5.8.

| | In the paper | In Lean, in `Challenge.lean` |
|---|---|---|
| The function $`r`$ is well-defined, and it is the identity for $`q=2`$. | Section 4, before Definition 4.1 | **`P0087.eq_root_iff`** |
| Every formula is equivalent in $`K`$ to a finite disjunction of finite conjunctions of additive $`r`$-conditions. | Theorem 4.2 | **`P0087.definedSet_eq_rConditions`** |
| The field $`K`$ has quantifier elimination in the language of rings with constants for the elements of $`\mathbb{F}_q`$, a symbol for $`r`$ and the relation symbols $`S_n`$. | Corollary 4.7 | **`P0087.hasQuantifierElimination_root`** |
| For $`q=2`$ it has quantifier elimination in the language of rings with the relation symbols $`S_n`$. | Corollary 4.7 | **`P0087.hasQuantifierElimination_two`** |

F.-V. Kuhlmann asks whether tame valued fields admit quantifier elimination in a suitable language ([arXiv:2512.06386v1](https://arxiv.org/abs/2512.06386v1), Open problem 1). The field $`K`$ is tame, and the last two statements are results of this kind for $`K`$.

Whether the results of this entry are new is not known. The theorems do not say whether the theory of $`K`$ is NTP₂. This is Question 5.1 in the article of Anscombe and Boissonneau. The answer is yes, by Theorem 1.1 of another paper of the same project, *A Hahn series field over a finite field is NTP₂ if and only if its value group is $`p`$-divisible*, version 4 of 30 December 2026, <https://model-theory.github.io/papers/P0086/>.

The definitions are these:

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Definition 1.1: additive polynomials and the additive fragment | `P0087.IsAdditive`, `P0087.toPoly`, `P0087.genFormula`, `P0087.AdditiveFragment` |
| the formulas that arise by substitution of terms (Section 1, before Theorem 1.5) | `P0087.PositiveFragmentTerms` |
| Boolean combinations of formulas in the additive fragment (Corollary 1.7) | `P0087.AdditiveFragmentBool` |
| the field and the valued field as structures | `P0087.fieldStructure`, `P0087.ValRel`, `P0087.valuedFieldLang`, `P0087.hahnStructure` |
| Question 1.2: equivalent formulas, and elimination down to a set of formulas | `P0087.definedSet`, `P0087.AdmitsElimination` |
| Definition 1.4: additive conditions over $`\mathbb{F}_q`$ | `P0087.AdditiveCondition`, `P0087.polyEval`, `P0087.AdditiveCondition.Holds` |
| the function $`r`$, and Definition 4.1: $`r`$-terms and additive $`r`$-conditions | `P0087.root`, `P0087.RTerm`, `P0087.RTerm.eval`, `P0087.RCondition`, `P0087.RCondition.Holds` |
| Corollary 4.7: the languages with the relation symbols $`S_n`$ | `P0087.SolvRel`, `P0087.solvLang`, `P0087.solvStructure`, `P0087.RootFunc`, `P0087.rootFuncMap`, `P0087.noFuncMap` |
| Corollary 4.7: quantifier elimination | `P0087.HasQuantifierElimination` |

The language of valued fields is the language of rings with one more symbol, for the relation $`v(x)\le v(y)`$.

## The proof in Lean

### Theorem 1.3: substitution of variables

The file is [`Additive`](../Formalized/P0087/Additive.lean). If $`P(x,w)`$ is additive in $`w`$, then $`P(x,0)=0`$. So $`\exists w\; P(x,w)=y`$ is true if all variables take the value $`0`$. The property that a formula is false for all tuples or true for the tuple $`(0,\dots,0)`$ is inherited by conjunctions, by disjunctions and by formulas that arise by substitution of variables.

### Theorem 1.5: substitution of terms for $`q>2`$

* **An operator on Hahn series** ([`Twist`](../Formalized/P0087/Twist.lean)). Let $`a\ne 0`$ be an element of $`\mathbb{F}_q`$. If the denominator of $`\gamma\in\mathbb{Q}`$ is a power of $`p`$, then $`a^\gamma`$ has a meaning in $`\mathbb{F}_q`$, because every element of $`\mathbb{F}_q`$ has exactly one $`p`$-th root. Let $`T_a`$ be the operator on $`K`$ that multiplies the coefficient of $`t^\gamma`$ by $`a^\gamma`$ for these $`\gamma`$, and by $`0`$ for all others. It is additive, it commutes with the map $`h\mapsto h^p`$, and $`T_a(f(t)h)=f(at)T_a(h)`$ for all polynomials $`f`$ over $`\mathbb{F}_q`$.
* **The elements** $`t`$ **and** $`at`$ ([`Formalized/P0087.lean`](../Formalized/P0087.lean)). A polynomial that is additive in $`w`$ is a sum of terms $`c(x)w^{p^i}`$. So $`T_a`$ maps every solution $`w`$ of the equation $`P(t,w)=g(t)`$ to a solution of the equation $`P(at,w)=g(at)`$. For the other direction one uses $`a^{-1}`$.
* **Powers** (the same file). The element $`t`$ is the $`\ell`$-th power of $`t^{1/\ell}`$. If $`at=u^\ell`$, then $`a=c^\ell`$, where $`c`$ is the leading coefficient of $`u`$. If $`\ell`$ divides $`q-1`$, then some $`a\ne 0`$ in $`\mathbb{F}_q`$ is not an $`\ell`$-th power.

### Theorems 1.6 and 4.2: elimination

The files are in the folder [`Elimination`](../Formalized/P0087/Elimination). The general theorem is in [`Transfer`](../Formalized/P0087/Elimination/Transfer.lean). It is about a set $`X`$ and a ring $`R`$ of functions from $`X`$ to $`K`$ that contains the constant functions with values in $`\mathbb{F}_q`$. For every $`h`$ in $`R`$ there should be an $`s`$ in $`R`$ such that $`h(x)`$ is the product of $`s(x)^{q-1}`$ and a nonzero element of $`\mathbb{F}_q`$, for all $`x`$. For $`q=2`$ one can take $`s=h`$. So for Theorem 1.6, $`R`$ is the ring of polynomial functions ([`Two`](../Formalized/P0087/Elimination/Two.lean), [`Formulas`](../Formalized/P0087/Elimination/Formulas.lean)), and for Theorem 4.2 it is the ring of the functions that are given by $`r`$-terms ([`Roots`](../Formalized/P0087/Roots.lean)). The theorem says that every formula, with functions from $`R`$ in the place of its free variables, is equivalent to a finite disjunction of finite conjunctions of conditions $`\exists w\; \sum_i c_i(x)w^{p^i}=g(x)`$ with $`c_i`$ and $`g`$ in $`R`$.

Let $`k`$ be an algebraic closure of $`\mathbb{F}_q`$. The field $`k((t^{\mathbb{Q}}))`$ is algebraically closed, and $`K`$ is the fixed field of the automorphism that raises all coefficients to the power $`q`$.

1. **Two automorphisms** (`Separation`, `Pullback`, `Transfer`). By a criterion with ultrafilters, it is enough to compare two ultrapowers of $`K`$ such that every condition as above that is true in the first one is true in the second one. Both are fixed fields of automorphisms of ultrapowers of $`k((t^{\mathbb{Q}}))`$. A function in $`R`$ represents $`0`$ in the first ultrapower if and only if it does in the second one. So both contain the field $`F`$ of fractions of the functions in $`R`$ modulo these. We restrict the two automorphisms to an algebraic closure $`\Omega`$ of $`F`$. This gives two automorphisms $`\sigma_1`$ and $`\sigma_2`$ of $`\Omega`$ over $`F`$. They preserve valuation rings and induce the map $`x\mapsto x^q`$ on the residue fields.
2. **Additive equations** (`AdditivePolynomial`, `AdditiveEquation`). Let $`F`$ be infinite; for finite $`F`$ we have $`\sigma_1=\sigma_2`$, and this step is not needed. For every $`y`$ in $`\Omega`$ there is an equation $`\sum_i c_iw^{p^i}=b`$ over $`F`$ that has a solution in the fixed field of an automorphism $`\sigma`$ if and only if some conjugate of $`y`$ over $`F`$ has a period under $`\sigma`$ that is prime to $`p`$. Its solutions are, for some $`m`$, the $`p^m`$-th powers of the linear combinations of the elements $`1/(u-z)`$, where $`z`$ runs through the conjugates of $`y`$, with coefficients in $`\mathbb{F}_p`$ whose sum is $`1`$. Here $`u`$ is an element of $`F`$ for which these elements are linearly independent.
3. **Periods that are prime to** $`p`$ (`PrimeToPart`). For each of the two automorphisms, the elements with a period prime to $`p`$ form a field. By the second step and a theorem of I. M. Isaacs (*Roots of polynomials in algebraic extensions of fields*, Amer. Math. Monthly 87 (1980)), which is in Mathlib, some automorphism of $`\Omega`$ over $`F`$ maps the first field into the second one. So one may assume that the first field is contained in the second one. Then they are equal, and the two valuation rings agree on this field $`B`$. Here one uses the polynomials $`X^p-X-c`$.
4. **Fixed points** (`TameRoot`, `Averaging`). Every fixed point of $`\sigma_1`$ has a conjugate over $`F`$ that is fixed by $`\sigma_2`$. To see this, one conjugates $`\sigma_1`$ by an automorphism $`e`$ of $`B`$ such that afterwards $`\sigma_1(x)`$ and $`\sigma_2(x)`$ have the same leading term for all $`x`$ in $`B`$. For $`q=2`$ one can take $`e=\sigma_2\sigma_1^{-1}`$. In general, $`e`$ is a limit of powers of this element, and one needs that every value of an element of $`F`$ is the $`(q-1)`$-fold of another such value. This is the reason for the function $`r`$. Among all images $`y`$ of the given fixed point under automorphisms that preserve leading terms, one takes an element that is as close as possible to the mean over its orbit under $`\sigma_2`$. This mean exists, because the length of the orbit is prime to $`p`$. If $`\sigma_2`$ did not fix $`y`$, one could move $`y`$ closer to this mean.
5. **The fixed fields** (`Conjugate`). By the theorem of Isaacs, some automorphism of $`\Omega`$ over $`F`$ maps the fixed field of $`\sigma_1`$ into the fixed field of $`\sigma_2`$, and it is compatible with the valuation rings.
6. **All formulas** (`Transfer`). The theory of the valued field $`K`$ is model complete. This is a theorem of F.-V. Kuhlmann, *The algebra and model theory of tame valued fields*, [arXiv:1304.0194v2](https://arxiv.org/abs/1304.0194v2), Theorem 7.7(a), and it is proved for $`K`$ in [`Formalized/Common/HahnField`](../Formalized/Common/HahnField). (Explanations in these files also name the file `Formalized.Common.HahnField.NTP2`. The proof does not use it.) So it is enough to consider existential formulas, and their witnesses can be chosen in the fixed field of $`\sigma_1`$. By the fifth step, they can be mapped to the second ultrapower.

### The corollaries

* **Corollary 1.7** ([`BooleanCombinations`](../Formalized/P0087/BooleanCombinations.lean)). If a variable $`x_j`$ has a value different from $`0`$, then it can play the role of the constant $`1`$. Since $`P(x,w)`$ is additive in $`w`$, there is an additive polynomial $`Q(x,w)`$ with $`g(x)Q(x,w)=P(x,g(x)w)`$. So for $`x_j\ne 0`$ the condition $`\exists w\; P(x,w)=g(x)`$ means that $`\exists w\; g(x)w=x_j`$ is false or $`\exists w\; x_jQ(x,w)=x_j`$ is true.
* **Corollary 4.7** ([`QuantifierElimination`](../Formalized/P0087/QuantifierElimination.lean)). The function $`r`$ and the relations $`S_n`$ are definable in the valued field with parameters from $`\mathbb{F}_q`$. So Theorem 4.2 applies to all formulas of the larger language. An additive $`r`$-condition is expressed without quantifiers: if $`j`$ is the largest number with $`c_j(x)\ne 0`$, one writes $`w/c_j(x)`$ for $`w`$, multiplies the equation by $`c_j(x)^{p^j-1}`$ and obtains an instance of $`S_j`$.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Theorem 1.5: $`t`$ and $`at`$ | a projection of $`K`$ onto the subfield of all series whose exponents have a power of $`p`$ as denominator, and an automorphism of this subfield that maps $`t`$ to $`at`$ | the composition of the two maps, as one additive operator $`T_a`$ on $`K`$ |
| The form of additive polynomials (Lemma 3.4) | proved | taken from TauCeti |
| The basis of the elimination | the theorem of Anscombe and Boissonneau: one existential quantifier and one polynomial equation are enough | the theory of the valued field $`K`$ is model complete; this is proved |
| Two structures with the same conditions (Proposition 4.6) | arbitrary models of the theory of $`K`$, and compactness | ultrapowers of $`K`$, and a criterion with ultrafilters |
| Automorphisms | elements of a profinite group, and their $`p`$-parts | the orbits of single elements. The fixed field of the $`p`$-part is the field of all elements whose period is prime to $`p`$ |
| Linearly independent elements in the place of the roots (Lemma 4.3) | the normal basis theorem | the elements $`1/(u-z)`$ |
| Conjugation of the $`p`$-parts | compactness of the Galois group | the theorem of Isaacs |
| Uniqueness of the valuation ring (Lemma 4.4) | for henselian valuation rings | directly for the field $`B`$ with its automorphisms, with the same polynomials |
| Two automorphisms with the same $`p`$-part are conjugate (Lemma 4.5) | the group of all automorphisms that preserve leading terms is a pro-$`p`$ group; the theorem of Schur and Zassenhaus | means over orbits whose length is prime to $`p`$. They give conjugate fixed points, and the theorem of Isaacs gives an automorphism |

We claim nothing about the novelty of the arguments that are not in the paper.

Not formalized are the remarks and the example of the paper: Remark 3.6, on formulas that contain the valuation or a constant for $`t`$, Remark 3.7, on the limits of the method, Example 4.8, on the equation $`w^3+bw+c=0`$, and Remark 4.9, which shows that for $`q>2`$ the formulas $`\exists w\; w^{q-1}=g(x)`$ cannot replace the function $`r`$. The library also has the theorem on substitution of terms for the set of formulas that is closed under negation as well (`P0087.answer` in `Formalized/P0087/Elimination.lean`), and the negative answers for the theory of $`K`$ in an arbitrary language that contains the language of rings (`P0087.question_5_8` in `Formalized/P0087.lean`).

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) (among other things for additive polynomials, for valued fields as structures and for model completeness) and [PaperLib](https://github.com/google-deepmind/formal-papers) (for the saturated ultrapowers and the henselian fields that the model completeness of $`K`$ needs, and for definable closures). All of them are under the Apache License 2.0. Some files of a later version of TauCeti are copied to `Formalized/Vendor`, and the files of PaperLib that are needed to `PaperLib`.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
