# Integrals of definable functions need not be definable in any o-minimal structure

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorems 1.3 and 1.4 of the paper

> *Integrals of definable functions need not be definable in any o-minimal structure*, version 4 of 1 January 2027, <https://model-theory.github.io/papers/P0069/>.

**The statements in Lean are those of the paper, and so is the example. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

**Also proved by others.** An anonymous manuscript, *Analytic counterexamples to parametric integration in o-minimal structures*, Theorems A and B, also proves that the answer to the question is no (2026, [GitHub, my33GF/Mathematics-Preprints](https://github.com/my33GF/Mathematics-Preprints/blob/84803f694e652c2a78a494d133b5f4afc1bb4421/02-Parametric-Integration.pdf)). Its example is another one, and the functions under the integral there are real analytic, while here they are only smooth. As in Theorem 1.3 of the paper, the structure there is o-minimal and polynomially bounded, the integral in Theorem B, as a function of one parameter, is not definable in any o-minimal structure on the real numbers, and the integers are definable from it and the field operations. Theorem 1.4 of the paper, on fractional integrals, is not in the manuscript. The proof here was found independently, but it has the same plan as the one there: by the theorem of Baire there is a generic function that satisfies a condition on integrals, because such a condition does not restrict the derivatives at finitely many points. For the o-minimality the manuscript cites the theorem of O. Le Gal that the paper uses, too; here a theorem of this kind is proved (step 3 [below](#the-proof-in-lean)). Section 1.2 of the paper compares the paper with the manuscript. Nothing here is taken from the manuscript.

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A structure on the ordered set of the real numbers is *o-minimal* if every set of real numbers that is definable in it with parameters is a finite union of points and open intervals. It is *polynomially bounded* if for every definable function $`g \colon \mathbb R \to \mathbb R`$ there is an $`m`$ such that $`\lvert g(x)\rvert \le x^m`$ for all sufficiently large $`x`$.

Let $`f`$ be a continuous function on the unit square that is definable in an o-minimal expansion of the field of real numbers. L. van den Dries, *O-minimal structures and real analytic geometry*, Current Developments in Mathematics 1998, page 147, Question 4, asked whether the expansion of this structure by the function $`x \mapsto \int_0^1 f(x, t)\,dt`$ is always o-minimal. The form with $`n`$ parameters $`x`$ is in R. Bianconi and R. Figueiredo, *O-minimal de Rham cohomology*, [arXiv:1904.05485v2](https://arxiv.org/abs/1904.05485v2), Section 7, under the name Bröcker's question. A. Lerario and L. Mathis call a more general form, for integrals over $`\mathbb R^m`$, "a major open question in o-minimal geometry" (*On tameness of zonoids*, [arXiv:2011.10598v2](https://arxiv.org/abs/2011.10598v2), Remark 4).

For some structures the answer is known to be yes, for example if $`f`$ is definable from restricted analytic functions (van den Dries, page 147; J.-M. Lion and J.-P. Rolin, [Ann. Inst. Fourier 48 (1998)](https://doi.org/10.5802/aif.1637), Théorème 1). T. Kaiser ([Ann. Pure Appl. Logic 163 (2012)](https://doi.org/10.1016/j.apal.2012.06.002), Theorem 1.9) and R. Soufflet ([Ann. Inst. Fourier 53 (2003)](https://doi.org/10.5802/aif.1959), Theorem 1.3) have results of this kind for structures with power functions.

In general the answer is no, for every number of parameters.

**Theorem 1.3.** There is a smooth function $`h`$ on $`[0, 1]`$ with the following properties. The expansion of the field of real numbers by $`h`$ is o-minimal and polynomially bounded. For every $`n \ge 1`$ the function

```math
B(x) = \int_0^1 h\Bigl(\frac{1}{1 + \lvert x\rvert^2 + t^2}\Bigr)\,dt
```

on $`\mathbb R^n`$ is not definable in any o-minimal structure on the real numbers, and the set of all integers is definable in the expansion of the field of real numbers by $`B`$.

The next theorem is about the variable end point of an integral. Let $`\alpha > 0`$. The *fractional integral* of order $`\alpha`$ of a continuous function $`f`$ on $`[0, 1]`$, in the sense of Riemann and Liouville, is the function $`I^\alpha f(x) = \frac{1}{\Gamma(\alpha)} \int_0^x (x - u)^{\alpha - 1} f(u)\,du`$. If $`\alpha`$ is an integer, then this is the antiderivative of $`f`$, repeated $`\alpha`$ times.

**Theorem 1.4.** (i) Suppose that $`\alpha`$ is an integer, and that $`f`$ is definable in an o-minimal expansion of the field of real numbers. Then $`I^\alpha f`$ is definable in the Pfaffian closure of this structure.

(ii) Suppose that $`\alpha`$ is not an integer. Let $`\varphi`$ be a smooth function on a compact interval $`J \subset (0, 1]`$. Then there is a smooth function $`h`$ on $`[0, 1]`$ such that the expansion of the field of real numbers by $`h`$ is o-minimal and polynomially bounded, and $`I^\alpha h = \varphi`$ on $`J`$.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| o-minimal and polynomially bounded structures on $`\mathbb R`$ (Section 1) | `FirstOrder.Language.IsOMinimal`, `FirstOrder.Language.IsPolynomiallyBounded` |
| the expansion of the real field by $`h`$ | `FirstOrder.Language.realFieldWith`, `P0069.onUnit` |
| **Theorem 1.3** | **`P0069.exists_smooth_integral_not_definable`** |
| the original question of van den Dries; the answer after Theorem 1.3 | `P0069.exists_integral_not_definable_square` |
| fractional integrals (before Theorem 1.4) | `P0069.fracIntegral` |
| the Pfaffian closure (Fact 1.2) | `Real.IsRolleLeaf`, `FirstOrder.Language.IsPfaffianClosed` |
| **Theorem 1.4(i)** | **`P0069.definable_fracIntegral_nat`** |
| **Theorem 1.4(ii)** | **`P0069.exists_fracIntegral_eq`** |

By a theorem of P. Speissegger, *The Pfaffian closure of an o-minimal structure*, [J. Reine Angew. Math. 508 (1999)](https://doi.org/10.1515/crll.1999.508.189), every o-minimal expansion of the field of real numbers has an o-minimal expansion that is closed under the addition of Rolle leaves. The Pfaffian closure is the least one. In Lean Theorem 1.4(i) is stated for every o-minimal structure that is closed in this sense. The theorem of Speissegger is proved in [PaperLib](https://github.com/google-deepmind/formal-papers), in a file that is not copied here, because the proofs do not use it.

## The proof in Lean

The main files are [`Main.lean`](../Formalized/P0069/Full/Main.lean) and [`Pfaffian.lean`](../Formalized/P0069/Full/Pfaffian.lean) in `Formalized/P0069/Full`. The names below are files in this folder and, in steps 2 and 3, in `Formalized/Common/GenericJets`.

**1. The example** (`Main`, `Operators`). This is the example of the paper. Put $`y = 1/(1 + \lvert x\rvert^2)`$. Then $`B(x) = \int_0^1 h\bigl(\frac{y}{1 + y t^2}\bigr)\,dt`$. Up to factors, this is a fractional integral of order $`\frac12`$ at the point $`y`$, if $`h`$ vanishes on $`[0, \frac12]`$. Let $`\varphi`$ be a smooth function whose zeros are $`\frac35`$ and the numbers $`\frac35 + \frac1k`$ for the integers $`k \ge 5`$. If $`B(x) = \varphi(y)`$ for $`\frac35 \le y \le \frac45`$, then $`B`$ has infinitely many isolated zeros on a line, and so it is not definable in any o-minimal structure. The integers $`k \ge 5`$ can be read off from these zeros.

**2. Generic functions with given integrals** (`Fractional`, `Singular`, `Jets`, `Conditions`; `AffineFamily`, `Category`). Let $`I^\alpha`$ be a fractional integral of an order that is not an integer. Every smooth function is a fractional integral of order $`\alpha`$: one takes a fractional integral of a derivative (`Fractional`). Consider the smooth functions $`e`$ with $`I^\alpha e = 0`$ on the given interval. At finitely many points the values and the derivatives of these functions can be arbitrary numbers (`Jets`). Otherwise some linear combination of derivatives at these points would vanish for all of them. By partial integration this gives a sum of powers $`(z - t)^{-\alpha - 1 - i}`$, where $`z`$ runs over the points, that vanishes for all $`t`$ outside of the interval, and this is not possible (`Singular`). So the theorem of Baire gives a function $`h`$ with $`I^\alpha h = \varphi`$ that is generic in the sense of step 3 (`Conditions`).

**3. Generic functions generate a polynomially bounded o-minimal structure** (all other files of `Formalized/Common/GenericJets`). Take $`N`$ different points $`z`$ in $`[0, 1]`$, and consider the numbers $`z`$ and the values at $`z`$ of $`h`$ and its derivatives up to the order $`m`$. The function $`h`$ is *generic* if these numbers always have at least the transcendence degree $`N(m + 1)`$ over the rational numbers. Then the structure generated by $`h`$ is o-minimal (`OMinimal`) and polynomially bounded (`PolyBounded`). The proof is a back-and-forth argument in the field of hyperreal numbers, for countable sets that are closed in a suitable sense: two embeddings of a countable field onto such sets that give it the same order and the same functions also give all formulas the same truth values (`Extension`, `OMinimal`). Suppose that a definable function $`g`$ grows faster than all powers, and take $`N`$ infinite numbers $`\omega`$, each of them much larger than the ones before. Then the $`2N`$ numbers $`\omega`$ and $`g(\omega)`$ have independent orders of magnitude, and this contradicts a bound for transcendence degrees if $`N`$ is larger than the number of parameters of $`g`$. The theorems are proved for countably many functions, which may have expansions in rational powers at the left end points of their intervals.

**4. Integers as orders** (`Pfaffian`, `Language`). It is enough to treat the antiderivative of a continuous definable function $`f`$ on $`[0, 1]`$. Outside of a finite set $`f`$ is continuously differentiable. We map the real line onto each of the remaining intervals with a function of the form $`a + b\,u/\sqrt{1 + u^2}`$. So the antiderivative becomes an antiderivative of a continuously differentiable function on the real line, and the graph of such a function is a Rolle leaf.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| O-minimality and polynomial boundedness | from Theorem 1.2 of O. Le Gal, *A generic condition implying o-minimality for restricted $`C^\infty`$-functions*, Ann. Fac. Sci. Toulouse Math. 19 (2010) | proved, for countably many functions and under another condition (step 3) |
| The condition on $`h`$ | strongly transcendental: at $`N`$ given points the transcendence degree of the points and the derivatives is smaller than the number of these numbers by at most a constant | generic: one relation is allowed for every point |
| The space for the theorem of Baire | all smooth functions with the given integrals, a closed subset of a Fréchet space | the sequences $`c`$ of numbers in $`[-1, 1]`$, where $`c`$ stands for a series $`f_0 + \sum_k c_k e_k`$ with fixed functions $`e_k`$ whose integrals are zero |
| Why the condition on the integrals does not restrict the derivatives at finitely many points | the integrals of the functions that vanish near these points are dense in the space of smooth functions on $`J`$, by Weierstrass's theorem; then the open mapping theorem | step 2 |
| The function $`\varphi`$ in the proof of Theorem 1.3 | $`e^{-1/s} \sin(\pi/s)`$ with $`s = y - \frac35`$ | any smooth function with the same zeros |
| Theorem 1.4(i) | from the theorem that antiderivatives of continuous functions that are definable in the Pfaffian closure are definable there | from the definition of the Pfaffian closure (step 4) |

Everything in Theorems 1.3 and 1.4 is formalized. Of the remarks in the introduction only the answer to the original question is formalized.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). PaperLib has the definition of an o-minimal structure and basic facts on these structures, the definition of Rolle leaves, the calculus of fractional integrals, and Borel's lemma on smooth functions with given derivatives. The files of PaperLib that the proof needs are in the folder [`PaperLib`](../PaperLib), without changes. All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
