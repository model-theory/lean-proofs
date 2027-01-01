# Real-valued functions with a tree of height O(2^k) have a ladder of length k

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorems 1.3 and 1.4 of the paper

> *Real-valued functions with a tree of height O(2^k) have a ladder of length k*, version 1 of 27 December 2026, <https://model-theory.github.io/papers/P0144/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the theorems and the four definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $f \colon X \times Y \to [0, 1]$ be a function and let $\delta > 0$. The following definitions are those of G. Conant and C. Terry, *Encoding orders and trees in real-valued functions*, [arXiv:2607.21761v1](https://arxiv.org/abs/2607.21761v1), Definitions 1.4(1) and 1.2.

* A $`(k, \delta)`$-ladder for $f$ consists of $x_1, \dots, x_k \in X$, $y_1, \dots, y_k \in Y$ and $r_1, \dots, r_k \in [0, 1]$ such that $f(x_i, y_j) \ge r_i + \delta$ if $i \le j$, and $f(x_i, y_j) \le r_i$ if $i > j$.
* A $`(t, \delta)`$-tree for $f$ consists of $x_\sigma \in X$ and $r_\sigma \in [0, 1]$ for all binary sequences $\sigma$ of length less than $t$, and of $y_\eta \in Y$ for all binary sequences $\eta$ of length $t$, such that $f(x_\sigma, y_\eta) \le r_\sigma$ if $\sigma 0$ is an initial segment of $\eta$, and $f(x_\sigma, y_\eta) \ge r_\sigma + \delta$ if $\sigma 1$ is an initial segment of $\eta$.

If $f$ is the characteristic function of a relation, then a ladder is an instance of the order property, and the largest height of a tree is Shelah's 2-rank. By a theorem of W. Hodges, *Encoding orders and trees in binary relations*, Mathematika 28 (1981), a relation with a tree of height $2^{k+1} - 2$ has a ladder of length $k$. For functions, Conant and Terry proved that a $`(t, 2\delta)`$-tree gives a $`(k, \delta)`$-ladder if $t = \binom{2k}{k} - 1$ (Theorem 1.11). This number grows like $4^k/\sqrt{\pi k}$. Their Question 3.3 is: *In Theorem 1.11, can $`t`$ be bounded on the order of $`2^k`$?*

The answer is yes. Let $T(k)$ be the least $t$ such that every function with a $`(t, 2\delta)`$-tree has a $`(k, \delta)`$-ladder, for all $X$, $Y$ and $\delta$.

**Theorem 1.3.** There is a constant $C$ such that $T(k) \le 2^k + C k^3 2^{k/2}$ for all $k \ge 1$.

**Theorem 1.4.** For all $k \ge 1$ we have $T(k) \ge 2^{(k-6)/8}$.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Definition 1.1: ladders and trees | `P0144.HasLadder`, `P0144.HasTree` |
| The number $T(k)$ (before Question 1.2) | `P0144.TreeGivesLadder`, `P0144.T` |
| Question 1.2, which is Question 3.3 of Conant and Terry; the answer | `P0144.exists_treeGivesLadder` |
| The minimum in the definition of $T(k)$ exists | `P0144.T_isLeast` |
| **Theorem 1.3** | **`P0144.exists_T_le_two_pow_add`** |
| **Theorem 1.4** | **`P0144.T_ge_two_rpow`** |

By Theorem 1.4 there is no polynomial bound for $T(k)$. For relations this is different: C. Terry, *A polynomial bound on Shelah 2-rank*, [arXiv:2612.17912v1](https://arxiv.org/abs/2612.17912v1), proved that for them a height of the order of $k^6$ is enough.

## The proof in Lean

The main file is [`Formalized/P0144.lean`](../Formalized/P0144.lean); the names below are files in `Formalized/P0144`. We call the binary sequences of length less than $t$ the nodes of the tree, and those of length $t$ its leaves.

**1. From functions to colourings** (`Defs`). Let $f$ have a $`(H + 1, 2\delta)`$-tree but no $`(k, \delta)`$-ladder. We only keep the nodes and leaves above the sequence $1$; they form a tree of height $H$. A pair of a node $s$ and a leaf $u$ gets the colour $1$ if $f(x_s, y_u) \ge r_s + \delta$, and the colour $0$ otherwise. If $s$ lies on the path to $u$, then the colour is the direction in which this path continues after $s$. A *mixed ladder* is a ladder for this colouring whose rows are of two types. For a row $s$ of type A, the columns on one side are leaves above $s0$, and $s$ has the colour $1$ at the columns on the other side. For a row of type B, $s$ has the colour $0$ at the columns on one side, and those on the other side are leaves above $s1$. In both cases the values of $f$ on the two sides differ by at least $\delta$. A mixed ladder of length $k - 1$, together with the root of the old tree as one more row, would give a $`(k, \delta)`$-ladder for $f$. So all mixed ladders have length at most $K = k - 2$.

**2. Prediction** (`Paths`, `Density`, `Predict`). Suppose that the ladders with rows of type A only have length at most $a$, and those with rows of type B only have length at most $b$. Then there is a rule that names a direction at every node and that is wrong at no more than $2\binom{a+b}{a} - 2$ nodes on the path to any leaf. This bounds the height of the tree, also if only a dense set of leaves is considered.

**3. Two ladders at the same time** (`Choice`). Let $\sigma$ be a node. A ladder with rows of type A above one child of $\sigma$ and a ladder with rows of type B above the other child can be joined to a mixed ladder if each of them fits the other. A covering argument shows that two such ladders can be chosen at the same time.

**4. Splitting** (`Split`). So a piece of the tree with the bounds $a$ and $b$, where $a + b > K$, can be replaced by two pieces, with the bounds $a', b$ and $a, b'$, where $a' + b' = K - 1$. The heights of the two pieces add up to the old height, up to a small error.

**5. The sum** (`Height`). At the end there is at most one piece with the bounds $j$ and $K - j$ for every $j \le K$. By step 2, its height is at most about $4\binom{K}{j}$. The sum of these numbers is $4 \cdot 2^K = 2^k$.

**6. The lower bound** (`Lower`). Let $`\chi`$ be a function on pairs of numbers with the values $0$ and $1$. It defines a function $f$ on the nodes and leaves of the binary tree of height $t$ with the four values $0, \frac13, \frac23, 1$: the values $0$ and $1$ belong to the pairs of a node and a leaf above it, and the two other values are given by $`\chi(m, n)`$, where $n$ is the length of the node and $m$ is the length of the longest common initial segment of the node and the leaf. This function has a $`(t, 1)`$-tree. If it had a $`(2q, \frac12)`$-ladder, then there would be numbers $`p_1 \le n_1 < p_2 \le n_2 < \dots < p_q \le n_q < t`$ such that all values $`\chi(p_i, n_j)`$ with $i < j$ are equal. A count of all functions $`\chi`$ shows that some of them have no such numbers if $`2t^{2q} < 2^{q(q-1)/2}`$.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The two types of rows | treated one after the other | treated at the same time |
| The height of a piece in which paths can be predicted with few errors | an estimate for binomial coefficients and the exponential function | every path gets a weight, a product of factors $1 + \eta$ and $1 - \eta$, and the mean value of the weights is $1$ |
| The first bound for the height of the tree | one path on which the prediction is always wrong | the same weights |
| The number of nodes of a given set that a path meets before it leaves one of them in a given direction for the first time | a counting argument | the same weights |
| The choice of elements and leaves in steps 3 and 4 | at random | one after the other, or by comparing two mean values |
| The constant in Theorem 1.3 | $C = 1000$ | $C = 2^{15}$ |
| Nodes and leaves in the proof of Theorem 1.4 | finite sequences | infinite sequences, of which only the first entries matter |
| The count in the proof of Theorem 1.4 | the $2q - 2$ numbers that occur in the condition | all $2q$ numbers |

The remarks in Section 8 of the paper are not formalized, and neither is the bound for small $k$ in Remark 6.2.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
