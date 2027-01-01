# One rational function defines all henselian valuation rings with a given finite residue field

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.2, of the paper

> *One rational function defines all henselian valuation rings with a given finite residue field*, version 1 of 26 December 2026, <https://model-theory.github.io/papers/P0088/>.

**The statements in Lean are those of the paper, and the proof is the same.**

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It is short and needs no definitions beyond [Mathlib](https://github.com/leanprover-community/mathlib4). The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $q$ be a prime power. S. Anscombe and B. Boissonneau, *Elimination results for tame fields with finite residue fields*, [arXiv:2604.26129v1](https://arxiv.org/abs/2604.26129v1), Question 3.10, asked whether the valuation ring of the henselian valued fields with residue field $\mathbb F_q$ is defined by a formula of the form $`\exists y\; x = h(y)`$, with a rational function $h$ and without parameters.

That the valuation ring is defined by an existential formula of the language of rings without parameters was known: R. Cluckers, J. Derakhshan, E. Leenknegt and A. Macintyre ([arXiv:1306.1802v1](https://arxiv.org/abs/1306.1802v1), Theorem 6) proved it for the finite extensions of the fields $\mathbb Q_p$, S. Anscombe and J. Koenigsmann ([arXiv:1306.6760v1](https://arxiv.org/abs/1306.6760v1), Theorem 1.1) for $\mathbb F_q[[t]]$, and A. Fehm ([arXiv:1307.1956v2](https://arxiv.org/abs/1307.1956v2), Theorem 2.6) for all henselian valued fields with a finite residue field. Anscombe and Boissonneau found a definition of the form $`\exists y\; g(x) = h(y)`$ with a polynomial $g$ and a rational function $h$.

If the value group has a smallest positive element, then the valuation ring is the image of the Kochen operator, a rational function whose coefficients depend on an element of smallest positive value (M. Jarden and P. Roquette, [J. Math. Soc. Japan 32 (1980)](https://doi.org/10.2969/jmsj/03230425), Lemma 4.1(iii) and footnote 6). P. Cubides Kovacsics and S. Uribe Rincón ([arXiv:2610.14417v1](https://arxiv.org/abs/2610.14417v1), Proposition 6.3) have a similar theorem for the models of the theory of the valued field $\mathbb C((t))$, with the function $Y/(1 + tY^2)$.

**Theorem 1.2.** Let $K$ be a henselian valued field whose residue field has $q$ elements. Then $1 + (y^q - y)^2 \ne 0$ for all $y \in K$, and the image of the function

$$h_q(Y) = \frac{Y}{1 + (Y^q - Y)^2}$$

on $K$ is the valuation ring.

So the answer is yes, with one function for all these fields. The characteristic of $K$, the value group and the ramification are arbitrary. One half of the theorem, that $h_q$ has no poles in $K$ and that its values lie in the valuation ring, also follows from the proof of Theorem 1 in P. Roquette, *Principal ideal theorems for holomorphy rings in fields*, [J. Reine Angew. Math. 262/263 (1973)](https://doi.org/10.1515/crll.1973.262-263.361).

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Theorem 1.2 | `P0088.range_eq_valuationRing` |
| Question 1.1, which is Question 3.10 of Anscombe and Boissonneau; the answer | `P0088.exists_rational_function` |

## The proof in Lean

It is in [`Formalized/P0088.lean`](../Formalized/P0088.lean). Let $D(Y) = 1 + (Y^q - Y)^2$, and let $\mathcal O$ be the valuation ring and $\mathfrak m$ its maximal ideal.

* If $y \in \mathcal O$, then $y^q - y \in \mathfrak m$, because all elements $c$ of the residue field satisfy $c^q = c$. So $D(y)$ is a unit of $\mathcal O$, and $h_q(y) \in \mathcal O$.
* If $y \notin \mathcal O$, then $z = y^{-1} \in \mathfrak m$, and $D(y) = y^{2q} u$ with a unit $u$ of $\mathcal O$. So $D(y) \ne 0$, and $h_q(y) = z^{2q-1} u^{-1} \in \mathcal O$.
* If $x \in \mathcal O$, then the polynomial $Y - x D(Y)$ has the value $0$ and the derivative $1$ at $x$, both modulo $\mathfrak m$. By Hensel's lemma it has a zero $y \in \mathcal O$, and $h_q(y) = x$.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
