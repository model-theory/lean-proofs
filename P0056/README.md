# Ramsey numbers and the Erdős–Hajnal property in NIP structures

This folder contains a proof in [Lean 4](https://lean-lang.org/) of a conjecture of A. Chernikov, S. Starchenko and M. E. M. Thomas on formulas in NIP structures, and of the theorem on finite graphs from which it follows. This theorem is in the papers

> T. Nguyen, A. Scott and P. Seymour, *Induced subgraph density. VI. Bounded VC-dimension*, Adv. Math. 482 (2025), 110601, [arXiv:2312.15572v3](https://arxiv.org/abs/2312.15572v3), Theorem 1.2;
>
> S. Hanneke and A. Shaeiri, *Shattering, Stars, and Thresholds*, 2026, [arXiv:2612.37345v2](https://arxiv.org/abs/2612.37345v2), Theorem 7.

**The theorem is due to the authors of these papers.** Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The statements in Lean are those of the sources. The proof follows the one of Hanneke and Shaeiri, with some simplifications**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $`M`$ be a structure, and let $`\varphi(x_1, x_2; z)`$ be a formula in which $`x_1`$ and $`x_2`$ are tuples of the same length $`d`$. For a number $`n`$ let $`R^*_\varphi(n)`$ be the least number $`N`$ such that, for all parameters $`b`$, every sequence of $`N`$ elements of $`M^d`$ has a subsequence $`a_1, \dots, a_n`$ for which the truth value of $`\varphi(a_i, a_j; b)`$ is the same for all $`i < j`$. By Ramsey's theorem this number exists, and it grows at most exponentially. The structure is *NIP* if no formula has the independence property in its complete theory. If it is not NIP, then there is a formula for which $`R^*_\varphi(n)`$ does grow exponentially.

Chernikov, Starchenko and Thomas, *Ramsey growth in some NIP structures* ([J. Inst. Math. Jussieu 20 (2021)](https://doi.org/10.1017/s1474748019000100), [arXiv:1609.05951v3](https://arxiv.org/abs/1609.05951v3)), conjecture that in a NIP structure there is for every formula $`\varphi`$ a number $`c`$ such that $`R^*_\varphi(n) \le n^c`$ for all sufficiently large $`n`$ (Conjecture 6.11). For symmetric formulas this says that the graphs which are definable by $`\varphi`$ have the *Erdős–Hajnal property*: there is $`\delta > 0`$ such that each of these graphs with $`n`$ vertices has a clique or an independent set with at least $`n^\delta`$ vertices. For stable formulas the conjecture is a theorem of M. Malliaris and S. Shelah, and for symmetric formulas in reducts of distal structures it is a theorem of Chernikov and Starchenko; Proposition 6.9 of the paper with the conjecture extends the second result to all formulas.

The *VC-dimension* of a finite graph is the largest size of a set $`S`$ of vertices such that every subset of $`S`$ is of the form $`S \cap N(v)`$ for a vertex $`v`$, where $`N(v)`$ is the set of the neighbours of $`v`$.

* **The conjecture is true.** The bound holds for all $`n`$, not only for large ones, and the formula need not be symmetric.
* **Graphs that are definable in NIP structures have the Erdős–Hajnal property.**
* **Graphs of bounded VC-dimension have the Erdős–Hajnal property.** There is a number $`c > 0`$ such that, for every $`k \ge 1`$, every finite graph with $`n`$ vertices and VC-dimension at most $`k`$ has a clique or an independent set with at least $`n^{c/k}`$ vertices. That there is such an exponent for every $`k`$ is the theorem of Nguyen, Scott and Seymour, and was conjectured by J. Fox, J. Pach and A. Suk. S. Sun, Y. Wang and J. Zeng, *A single-exponential Erdős–Hajnal bound for graphs of bounded VC-dimension* ([arXiv:2607.09049v1](https://arxiv.org/abs/2607.09049v1), Theorem 1.2), prove it with the exponent $`(hk)^{-k}`$, where $`h`$ does not depend on $`k`$. That it can be $`c/k`$ is the theorem of Hanneke and Shaeiri.
* **The order $`1/k`$ is best possible.** If the exponent $`\delta`$ is correct for all graphs of VC-dimension at most $`k`$, then $`\delta \le 12/k`$. This follows from Theorem 1.6 of Fox, Pach and Suk, *Erdős–Hajnal conjecture for graphs with bounded VC-dimension* ([Discrete Comput. Geom. 61 (2019)](https://doi.org/10.1007/s00454-018-0046-5), [arXiv:1710.03745](https://arxiv.org/abs/1710.03745)), which gives $`4/k`$ for $`k \ge 5`$, and from Remark 5.2 of Sun, Wang and Zeng, which gives $`1/k + O(1/k^2)`$.

| In the sources | In Lean, in `Challenge.lean` |
|---|---|
| NIP structures (Chernikov, Starchenko and Thomas, Definition 2.2) | `Formula.HasIndependencePropertyAt`, `Theory.HasIndependenceProperty`, `Theory.IsNIP` |
| The VC-dimension of a graph (Nguyen, Scott and Seymour, Section 1) | `P0056.vcDim` |
| **Conjecture 6.11 of Chernikov, Starchenko and Thomas** | **`P0056.exists_homogeneous_subsequence`** |
| The Erdős–Hajnal property for formulas (Definition 6.5 there) | `P0056.erdosHajnal_of_isNIP` |
| **Theorem 7 of Hanneke and Shaeiri**; Theorem 1.2 of Nguyen, Scott and Seymour | **`P0056.erdosHajnal_of_vcDim_le`** |
| The bound for the exponent, from Theorem 1.6 of Fox, Pach and Suk | `P0056.exponent_le_div` |

Not formalized are the other results of these papers: among them, that graphs of bounded VC-dimension have the polynomial Rödl property (Nguyen, Scott and Seymour, Theorem 1.5; Hanneke and Shaeiri, Corollary 8), and the consequences for formulas with more than two tuples $`x_i`$ (Chernikov, Starchenko and Thomas, Theorem 1.17).

## The proof in Lean

The main file is [`Formalized/P0056.lean`](../Formalized/P0056.lean); the names below are files in `Formalized/P0056`.

Let $`G`$ be a graph on a finite set $`V`$, and suppose that no set of more than $`d \ge 1`$ vertices is shattered by the neighbourhoods.

* **Weighted counts** (`Shattering`). For a weight $`w : V \to [0, \infty)`$ and a set $`A`$ of vertices let $`Z_w(A)`$ be the sum of the products $`\prod_{x \in S} w(x)`$ over all sets $`S`$ that are shattered by the sets $`N(y)`$ with $`y \in A`$. The distance of two vertices is the weight of the set of all vertices that are adjacent to exactly one of them. If $`A`$ is not empty and $`\lvert A \rvert \ge 2c\, Z_w(A)^2`$ with $`c > 0`$, then $`A`$ has a nonempty subset $`B`$ with $`\lvert B \rvert \ge c\, Z_w(B)^2`$ in which all distances are at most $`8d`$. For the proof take a minimal nonempty $`F \subseteq A`$ with the first inequality, and divide it into the neighbours of a vertex $`x`$ and the others. A set that is shattered by both parts does not contain $`x`$, and together with $`x`$ it is shattered by $`F`$. This bounds the product of the sizes of the two parts, and so the mean distance in $`F`$. Moreover, $`Z_w(A)`$ grows at most by the factor $`(3\gamma)^d`$ if we add to $`w`$ a weight with total mass at most $`d`$ and multiply the sum by $`\gamma \ge 1`$.
* **Joining two sets** (`Graph`). Call a set $`Y`$ of vertices *good* if every subset $`Y'`$ of $`Y`$ contains a clique $`S`$ and an independent set $`T`$ with $`\lvert Y' \rvert \le \lvert S \rvert \lvert T \rvert`$. Single vertices are good. If two disjoint sets are good, and all pairs of vertices from the two sets are adjacent, or none of them, then the union is good.
* **The construction** (`Graph`). If $`A`$ is not empty, $`\lvert A \rvert \ge K^\ell Z_w(A)^2`$ with $`K = 221184^d`$, and all distances in $`A`$ are at most $`8d`$, then $`A`$ contains a good set $`Y`$ with at least $`(4/3)^\ell`$ elements such that the set of all vertices which are adjacent to some but not to all elements of $`Y`$ has weight at most $`16d`$. This is proved by induction on $`\ell`$. Divide $`A`$ into two halves. In the first half take a set $`Y_1`$ for $`\ell - 1`$. Add to the weight a uniform distribution on $`Y_1`$, multiplied by $`d`$, and take for the new weight, multiplied by $`64`$, a set $`Y_2`$ in the second half. For at least three quarters of the vertices $`x \in Y_1`$, all elements of $`Y_2`$ are adjacent to $`x`$, or none of them. Keep the vertices for which the more frequent one of the two cases occurs, and join them with $`Y_2`$.
* **The theorem on graphs** (`Graph`). For the weight $`0`$ and $`A = V`$ we get $`\alpha(G)\, \omega(G) \ge (4/3)^\ell`$ if $`\lvert V \rvert \ge K^\ell`$.
* **Formulas** (`Definable`). For a sequence $`a_1, \dots, a_N`$ and a parameter $`b`$ join the indices $`i < j`$ if $`\varphi(a_i, a_j; b)`$ is true. Every index lies after all of the first half of a set $`S`$ of indices or before all of the second half. So if $`S`$ is shattered by the neighbourhoods, then one of the two halves is shattered by the sets that are defined by $`\varphi(x_1, c; b)`$ or by $`\varphi(c, x_2; b)`$. In a NIP structure this gives one bound for the VC-dimensions of all these graphs.
* **The bound for the exponent** (`Sharp`). Let $`t \ge 1`$. A graph that does not contain $`t`$ vertices which are all adjacent to $`t`$ other vertices has VC-dimension less than $`2t`$, and its cliques have less than $`2t`$ vertices. A random graph with $`2^{t^2}`$ vertices and edge probability $`2^{-(2t+1)}`$ has this property and independent sets with at most $`2^{6t}`$ vertices only, with a positive probability.

### Where the proof leaves the paper

The table compares the proof of the theorem on graphs with the one of Hanneke and Shaeiri, Section 5.1.

| | In the paper | In Lean |
|---|---|---|
| The statement for which the induction is made | sets with few edges or few non-edges, with a parameter for the number of exceptions (Theorem 22 and Lemma 24) | only cliques and independent sets |
| The inequality for the constructed sets $`Y`$ | $`\lvert Y \rvert^2 \le 2^\ell\, \alpha(Y)\, \omega(Y)`$ | $`\lvert Y \rvert \le \alpha(Y)\, \omega(Y)`$. Therefore every factor greater than $`1`$ is enough for the growth of $`Y`$ in one step |
| The two sets that are joined | many candidates in each half, constructed with weights that are doubled at some vertices in every step; then a pair that fits together is chosen. Both sets lose some vertices, and the size grows by the factor $`7/4`$ | one set in each half, the second one after the first one. Only the first one loses vertices, by the symmetry of the graph, and the size grows by the factor $`4/3`$ |
| The ratio that is controlled | $`\lvert A \rvert / Z_w(A)^3`$ | $`\lvert A \rvert / Z_w(A)^2`$ |
| The distance | from a majority vote | from a vertex with a small mean distance to the others |
| The constant $`c`$ | $`\log(7/(4\sqrt 2)) / (2 \log(3 \cdot 2^{31}))`$ | $`\log(4/3) / (4 \log 221184)`$. No attempt was made to find a good one |

Nguyen, Scott and Seymour note in the abstract of their paper that the theorem on graphs gives the Erdős–Hajnal property for graphs that are definable in NIP structures. The step to formulas that are not symmetric is the one which is described above. The bound for the exponent is proved with a random graph, as in the paper of Fox, Pach and Suk, but with another constant.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), which is under the Apache License 2.0, and no other library.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the sources say was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
