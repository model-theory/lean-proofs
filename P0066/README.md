# Torsion-free abelian groups definable in o-minimal structures need not split

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, Theorem 1.2, of the following paper, and of two of its consequences:

> *Torsion-free abelian groups definable in o-minimal structures need not split*, version 3 of 1 January 2027, <https://model-theory.github.io/papers/P0066/>.

**The statements in Lean are those of the paper. The proof is another one**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the three theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $`M`$ be an o-minimal expansion of a real closed field, for example of the field $`\mathbb R`$ of real numbers. A. Conversano, *Nilpotent groups, o-minimal Euler characteristic, and linear algebraic groups*, [J. Algebra 587 (2021)](https://doi.org/10.1016/j.jalgebra.2021.08.004), [arXiv:1904.09738v2](https://arxiv.org/abs/1904.09738v2), states as Conjecture 4.1:

> Every abelian 2-dimensional torsion-free group definable in an o-minimal structure $`M`$ is the product of two definable 1-dimensional subgroups.

The question goes back to Y. Peterzil and C. Steinhorn (1999). Y. Peterzil and S. Starchenko, *On torsion-free groups in o-minimal structures*, [Illinois J. Math. 49 (2005)](https://doi.org/10.1215/ijm/1258138139), ask it for groups of any dimension. They show that the case of dimension two is sufficient (Claim 2.10), and that the answer is yes for many structures, for example for the groups that are definable in the field of real numbers itself (Theorem 4.9 and Corollary 4.11). A. Conversano and A. Onshuus, in a [preprint of a book](https://modnet.imj-prg.fr/preprints/papers/26-07%2C%20Conversano-Onshuus.pdf) of 24 July 2026, Section 8.3, name the question for expansions of $`\mathbb R`$ as one of two of the most important unsolved problems on groups definable in o-minimal structures.

Peterzil and Starchenko conjectured that the answer is yes if $`M`$ is polynomially bounded (Conjecture 1 there). This means, for expansions of the field of real numbers, that for every definable function $`g \colon \mathbb R \to \mathbb R`$ there is an $`m`$ such that $`\lvert g(x)\rvert \le x^m`$ for all sufficiently large $`x`$.

Both conjectures are false.

* **The answer.** Not every abelian torsion-free group of dimension two that is definable in an o-minimal expansion of a real closed field is the product of two definable subgroups of dimension one.
* **Theorem 1.2.** There is a function $`F \colon \mathbb R^2 \to \mathbb R`$ such that the structure $`(\mathbb R, \le, +, \cdot, F)`$ is o-minimal and polynomially bounded and has the following property. The set $`G = \mathbb R_{>0} \times \mathbb R`$ with the operation $`(x, s) * (y, t) = (xy, s + t + F(x, y))`$ is an abelian torsion-free group, and $`\{1\} \times \mathbb R`$ is its only definable subgroup of dimension one.
* **Cocycles.** There are an o-minimal expansion of the field of real numbers and a continuous function $`F`$ of two variables that is definable in it and is a symmetric 2-cocycle, but not the coboundary of a definable function. This means that $`F(x, y) = F(y, x)`$ and $`F(x, y) + F(x + y, z) = F(x, y + z) + F(y, z)`$ for all $`x`$, $`y`$ and $`z`$, but there is no definable function $`b`$ with $`F(x, y) = b(x + y) - b(x) - b(y)`$ for all $`x`$ and $`y`$. In a paper on definable rings, Conversano writes about such cocycles: "we do not know whether there is a definable 2-cocycle that is not definably coboundary" ([arXiv:2503.02215v1](https://arxiv.org/abs/2503.02215v1), Example 3.6).

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| o-minimal structures (Section 2.1) | `IsOMinimal`, `interval`, `Extended` |
| expansions of a real closed field (Section 1) | `ExpandsField` |
| the dimension of a definable set (Section 2.1) | `HasDim`, by means of cells: `IsCell`, `IsContDefinable`, `IsBound` |
| definable groups and their definable subgroups (Section 1) | `IsDefinableGroup`, `IsDefinableSubgroup` |
| **the negation of Conjecture 1.1** | **`P0066.not_forall_torsionFree_split`** |
| polynomially bounded structures (Section 2.1) | `IsPolynomiallyBounded` |
| the expansion of the field of real numbers by $`F`$ | `realFieldWith` |
| **Theorem 1.2** | **`P0066.exists_polynomiallyBounded_group`** |
| **the statement on cocycles in Section 1** | **`P0066.exists_cocycle_not_coboundary`** |

The definitions are those of textbooks. The dimension of a definable set is the largest dimension of a cell that is contained in it. The paper defines it by projections. For expansions of the field of real numbers the library proves that this is the same (`P0066.Source.hasDim_iff`).

## The proof in Lean

The first two theorems and the third one have different proofs. [`Formalized/P0066/Source.lean`](../Formalized/P0066/Source.lean) proves that the definitions of the statement file agree with those of the library.

### Theorem 1.2

The main file is [`Formalized/P0066/Poly/Main.lean`](../Formalized/P0066/Poly/Main.lean). The names below are files in `Formalized/P0066/Poly` or, in the last step, in `Formalized/Common/GenericJets`.

**One function $`F`$ for two structures** (`Main`, `Functions`). Consider the functions

```math
g(s) = \sum_{m \ge 0} c_m \varepsilon_m s^{m/(m+1)} \quad\text{and}\quad g'(s) = g(s) + s \log \frac1s \qquad (0 \le s \le 1)
```

with $`c_m \in [-1, 1]`$ and very small positive numbers $`\varepsilon_m`$. We put $`B(x) = x\,g(1/x) - g(1)`$ for $`x \ge 1`$ and $`B(x) = -B(1/x)`$ for $`0 < x < 1`$, and we define $`B'`$ in the same way with $`g'`$. Then $`B'(x) = B(x) + \log x`$ for all $`x > 0`$. So both functions give the same function $`F(x, y) = B(xy) - B(x) - B(y)`$, which is definable in $`(\mathbb R, \le, +, \cdot, g)`$ and in $`(\mathbb R, \le, +, \cdot, g')`$. By the last step both structures are o-minimal and polynomially bounded for suitable $`c_m`$, and hence so is $`(\mathbb R, \le, +, \cdot, F)`$.

**The subgroups** (`Homomorphisms`, `Main`). The map $`(x, s) \mapsto (x, s - B(x))`$ is an isomorphism from $`G`$ to the direct product of $`(\mathbb R_{>0}, \cdot)`$ and $`(\mathbb R, +)`$. So $`G`$ is an abelian torsion-free group. Let $`H \ne \{1\} \times \mathbb R`$ be a subgroup of dimension one that is definable in the structure with $`F`$. In the structure with $`g`$ its image in the direct product is definable, and it is the graph of a homomorphism from $`(\mathbb R_{>0}, \cdot)`$ to $`(\mathbb R, +)`$. Such a homomorphism is zero, because otherwise it would be bijective, and its inverse would grow like an exponential function. So $`H`$ is the graph of $`B`$. For the same reason, in the structure with $`g'`$, it is the graph of $`B'`$. This is a contradiction.

**Generic functions generate a polynomially bounded o-minimal structure** (`Formalized/Common/GenericJets`). For $`0 < s \le 1`$ consider the values of $`g`$ and its derivatives at $`s`$, and for $`s = 0`$ the coefficients of its expansion. The function $`g`$ is *generic* if for $`N`$ different numbers $`s`$ and every $`h`$ these numbers $`s`$ and the first $`h`$ values or coefficients have together at least the transcendence degree $`Nh`$ over the rational numbers. The functions $`g`$ and $`g'`$ have the same expansion at $`0`$, because $`s \log(1/s)`$ is smaller than all powers in the series. By the theorem of Baire there is a sequence of numbers $`c_m`$ for which both are generic (`Category`, `PowerSeries`). The theorem that a generic function generates an o-minimal (`OMinimal`) and polynomially bounded (`PolyBounded`) structure is proved by a back-and-forth argument in the field of hyperreal numbers, for countable sets that are closed in a suitable sense: two embeddings of a countable field onto such sets that give it the same order and the same functions also give all formulas the same truth values.

The negation of the conjecture follows: a group that is the product of two subgroups of dimension one has at least two of them.

### The theorem on cocycles

The main file is [`Formalized/P0066.lean`](../Formalized/P0066.lean), and the names below are files in `Formalized/P0066`. The proof has the plan of the paper. The theorem comes from the theorem `P0066.exists_counterexample` there, which says that the group $`G`$ below has only one definable subgroup of dimension one. If $`F`$ were the coboundary of a definable function $`b`$, then the graph of $`b`$ would be another one.

**The group** (`Defs`, `Cocycle`, `AnExp`, `Subgroups`). Let $`a = (a_0, a_1, \dots)`$ be a bounded sequence of real numbers, and let $`B`$ be the odd function

```math
B(x) = x |x| e^{1 + |x|} \sum_{j \ge 0} a_j 4^{-j} u^{j + 2} \quad\text{with}\quad u = \frac{1}{1 + |x|}.
```

Let $`F(x, y) = B(x + y) - B(x) - B(y)`$. The group is $`G = \mathbb R^2`$ with the operation $`(x, s) * (y, t) = (x + y, s + t + F(x, y))`$. The map $`(x, s) \mapsto (x, s - B(x))`$ is an isomorphism from $`G`$ to $`\mathbb R^2`$ with the usual addition. So $`G`$ is abelian and torsion-free. It is definable in the structure $`(\mathbb R, \le, +, \cdot, \exp, F)`$, and so is its subgroup $`V`$ that consists of all $`(0, s)`$. The function $`B`$ is definable in the field of real numbers with the exponential function and all restricted analytic functions. This structure is o-minimal by a theorem of L. van den Dries, A. Macintyre and D. Marker, which is proved in PaperLib. Hence the structure with $`F`$ is o-minimal, too. But $`B`$ need not be definable in it, and this is the main point.

**A second subgroup would define a number** (`Subgroups`). Suppose that $`G`$ has a definable subgroup of dimension one other than $`V`$. It is the graph of a definable function $`b`$ with $`b(x + y) = b(x) + b(y) + F(x, y)`$. Then $`b - B`$ is additive and definable in an o-minimal structure, and so $`b(x) = B(x) + cx`$ for some number $`c`$. The derivative of $`B`$ at $`0`$ is $`0`$. So the number $`B(1)`$ can be computed from $`b`$: it is $`b(1) - b'(0)`$. This is true for all definable functions $`b`$ of this kind, whatever the parameters in their definitions are. Therefore some formula without parameters defines the set $`\{B(1)\}`$ in the structure with $`F`$.

**For random coefficients no formula does this.**

* **A formula sees only a bounded number of values of the function** (`Family` to `Formulas`). For every formula without parameters there is a number $`k`$ with the following property. Consider the set that the formula defines, as a function of the coefficients $`a_j`$. For every $`m`$, and at almost every point, the gradient of the distance to this set with respect to the first $`m`$ coefficients is a limit of linear combinations of the gradients of $`k`$ values of $`F`$. The number $`k`$ does not depend on $`m`$. This is proved by induction on the formula. The sets are exhausted by closed sets, and the difficult step, the complement, uses that the dimension drops.
* **A bounded number of values does not determine the number** (`Interpolation`). Let $`m = 3k + 1`$. For any $`k`$ pairs $`(x_i, y_i)`$ one can change the first $`m`$ coefficients in such a way that all values $`F(x_i, y_i)`$ remain the same and $`B(1)`$ changes by $`1`$, and there is a bound for the changes that does not depend on the pairs. So the gradient of $`B(1)`$ is not a limit of linear combinations of the gradients of $`k`$ values of $`F`$.
* **Conclusion** (`Generic`). Choose the coefficients independently and at random in $`[0, 1]`$. For a given formula, the probability that it defines $`\{B(1)\}`$ is zero. There are only countably many formulas. So there is a sequence $`a`$ for which no formula defines this set, and then $`V`$ is the only definable subgroup of dimension one.

### Where the proof leaves the paper

In the proof of Theorem 1.2:

| | In the paper | In Lean |
|---|---|---|
| The function $`B`$ | $`\sum_{m \ge 1} \sum_{j \le m} a_{m,j}(x^{j/2^m} - 1)`$ for $`x \ge 1`$ | $`\sum_{m \ge 1} c_m \varepsilon_m (x^{1/(m+1)} - 1) + c_0 \varepsilon_0 (x - 1)`$ for $`x \ge 1`$ |
| Why the structure is o-minimal and polynomially bounded | theorems of L. van den Dries and P. Speissegger on convergent generalized power series | proved, for generic functions |
| Why $`B`$ is not definable | a second subgroup would give a formula without parameters that defines the number $`B(2)`$; a formula sees only a bounded number of values of $`F`$ (Section 5); these values do not determine $`B(2)`$, by an interpolation of the logarithm with bounds (Section 4) | the function $`F`$ is the same for $`B`$ and for $`B + \log`$, and both are definable in polynomially bounded structures |
| The coefficients | almost all with respect to a product measure | all outside of a meagre set |

In the proof of the theorem on cocycles:

| | In the paper | In Lean |
|---|---|---|
| The structure | $`(\mathbb R, <, +, \cdot, F, \exp)`$ with the function $`F`$ of Theorem 1.2 (Section 7) | $`(\mathbb R, \le, +, \cdot, \exp, F)`$ with another function $`F`$ |
| The cocycle | $`F(e^x, e^y)`$ | $`F(x, y)`$ |
| The function $`B`$ | as above | the product of $`x\|x\|e^{1+\|x\|}`$ and a power series in $`1/(1 + \|x\|)`$ |
| Why the structure is o-minimal | theorems of L. van den Dries and P. Speissegger | the theorem of van den Dries, Macintyre and Marker |
| The number that a second subgroup defines | a combination of two values of $`b`$ | $`B(1) = b(1) - b'(0)`$ |
| The random coefficients | they are divided into blocks, and one block varies | the first $`m`$ of them vary |
| The interpolation | a second argument (Section 7) | another proof, because the functions are different |

Not formalized are the examples with analytic functions $`F`$ (Remark 7.4), the theorem that $`\{1\} \times \mathbb R`$ remains the only definable subgroup of dimension one if the exponential function is added to the structure of Theorem 1.2 (Theorem 7.2), and the results of Section 8.

The library also shows that in the example for the theorem on cocycles the maps $`(x, s) \mapsto (x, s + cx)`$ are automorphisms of $`G`$, and that they form an infinite definable family (`P0066.shear_injective` and `P0066.definable_shear`). Proposition 4.2 in the arXiv version of Conversano's paper is about groups with such families of automorphisms. The last remark of the paper, Remark 8.5, explains how the example is related to it.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). In particular, the theorem of van den Dries, Macintyre and Marker, which is used for the theorem on cocycles, is proved in PaperLib, with many files of TauCeti. The files of PaperLib that the proof needs are in the folder [`PaperLib`](../PaperLib), without changes. The statement file uses only Mathlib. All of these libraries are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
