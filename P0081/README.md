# The Kₖ-free EPPA numbers of graphs are superexponential but not doubly exponential

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.3, of the paper

> *The Kₖ-free EPPA numbers of graphs are superexponential but not doubly exponential*, version 1 of 26 December 2026, <https://model-theory.github.io/papers/P0081/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the theorems and the four definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

All graphs here are finite, and all subgraphs are induced. An *EPPA witness* for a graph $G$ is a graph $H$ that contains $G$ as a subgraph, such that every isomorphism between two subgraphs of $G$ extends to an automorphism of $H$. (EPPA stands for the extension property for partial automorphisms.) A graph is $`K_k`$-free if it does not contain $k$ pairwise adjacent vertices. B. Herwig, *Extending partial isomorphisms for the small index property of many ω-categorical structures*, Israel J. Math. 107 (1998), proved for $k \ge 3$ that every $`K_k`$-free graph has a $`K_k`$-free EPPA witness.

D. Bradley-Williams, P. J. Cameron, J. Hubička and M. Konečný, *EPPA numbers of graphs*, [arXiv:2311.07995v3](https://arxiv.org/abs/2311.07995v3), pose Problem 4.21: *Prove upper- and lower- bounds on the size of $`K_k`$-free EPPA-witnesses for $`K_k`$-free graphs.* Let $e_k(G)$ be the least number of vertices of a $`K_k`$-free EPPA witness for $G$, and let $E_k(n)$ be the maximum of $e_k(G)$ over all $`K_k`$-free graphs $G$ with $n$ vertices. The bounds in Section 4.4 of that paper are $E_k(n) = \Omega(2^n/\sqrt n)$ and $E_k(n) \le 2^{2^{O(kn)}}$. Both are improved.

**Theorem 1.3.** Let $k \ge 3$.

* (i) For all $n \ge 1$ we have $`E_k(n) \le n\,2^{n-1}\,(k-1)^{2^{\binom{k-1}{2}}\binom{n-1}{k-1}}`$. For $k = 3$ this is $`n\,2^{(n-1)^2}`$.
* (ii) For all $n \ge k$ we have $`E_k(n) \le n\,\binom{k(k-1)-1}{k-1}^{\binom{n-1}{k-1}}`$.
* (iii) We have $`\liminf_{n\to\infty} \frac{(\log\log n)\,E_k(n)^{1/n}}{n} \ge \frac1e`$.

So for every fixed $k$, the number $E_k(n)$ is at most $2^{O(n^{k-1})}$, and it grows faster than $c^n$ for every $c$. A gap between the bounds remains.

M. Sabok asked whether there is a class of finite structures with EPPA in which some members need witnesses of superexponential size (M. Konečný, *Model theory and extremal combinatorics*, thesis, Prague 2023, Question 2.0.9). By (iii), the class of $`K_k`$-free graphs is an example. Another one was known, the class of 3-uniform hypergraphs (*EPPA numbers of graphs*, Observation 4.24). Section 4.4 there names the $`K_k`$-free graphs as a candidate for a stronger form of the question, in which the least size of a witness has to exceed $2^{n^d}$ for every $d$. By (i), they do not have this stronger property.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| EPPA witness, and $`K_k`$-free EPPA witness with $m$ vertices | `P0081.IsWitness`, `P0081.HasWitness` |
| Definition 1.1: the numbers $e_k(G)$ and $E_k(n)$ | `P0081.eppaNumber`, `P0081.E` |
| Herwig's theorem; $e_k(G)$ is a minimum | `P0081.eppaNumber_isLeast` |
| $E_k(n)$ is a maximum | `P0081.E_isGreatest` |
| **Theorem 1.3(i)** | **`P0081.E_le_two_pow_mul_pow`** |
| **Theorem 1.3(ii)** | **`P0081.E_le_choose_pow`** |
| **Theorem 1.3(iii)** | **`P0081.one_div_exp_le_liminf`** |
| After Theorem 1.3: the bound $2^{O(n^{k-1})}$ | `P0081.exists_E_le_two_pow` |
| After Theorem 1.3: $E_k(n) \ge (cn/\log\log n)^n$ for $c < 1/e$ and large $n$ | `P0081.eventually_pow_le_E` |
| After Theorem 1.3: $E_k(n)$ grows superexponentially | `P0081.tendsto_E_div_pow_atTop` |

## The proof in Lean

The main file is [`Formalized/P0081.lean`](../Formalized/P0081.lean); the names below are files in `Formalized/P0081`. Let $V$ be the set of vertices of $G$, with $n$ elements.

**The first upper bound** (`Blowup`, `Colour`). There is a known graph $H_0$ with $`n\,2^{n-1}`$ vertices that is an EPPA witness for all graphs with the vertices $V$ (D. M. Evans, J. Hubička, M. Konečný and J. Nešetřil, *EPPA for two-graphs and antipodal metric spaces*, Proc. Amer. Math. Soc. 148 (2020); H. Andréka and I. Németi found it independently). Its vertices are the pairs $(i, X)$ with $i \in V$ and $`X \subseteq V \setminus \{i\}`$. Two vertices $(i, X)$ and $(j, Y)$ are adjacent if $i \ne j$, and $j \in X$ if and only if $i \in Y$. If $n \ge k$, this graph is not $`K_k`$-free. A *pattern* is a set $S \subseteq V$ with $k$ elements together with a set of pairs of elements of $S$; it describes $k$ pairwise adjacent vertices of $H_0$ up to those parts of the sets $X$ that lie outside of $S$. A vertex of the witness is a vertex of $H_0$ with one of $k - 1$ colours for every pattern that it fits. Two vertices are adjacent if they are adjacent in $H_0$ and have different colours for every pattern that both of them fit. So $k$ pairwise adjacent vertices would need $k$ colours for their common pattern. Every vertex fits only $2^{\binom{k-1}{2}}\binom{n-1}{k-1}$ patterns. The construction in Section 4.4 of *EPPA numbers of graphs* has a colour for every set of $k$ pairwise adjacent vertices of $H_0$; here all such sets with the same pattern share their colours.

**The second upper bound** (`Sets`). It is based on the representation of graphs by finite sets in the proof by B. Herwig and D. Lascar that every graph has an EPPA witness (*Extending partial automorphisms and the profinite topology on free groups*, Trans. Amer. Math. Soc. 352 (2000), Section 4.1); the theorem itself is due to E. Hrushovski. Let $U$ be a set with $k(k-1)-1$ elements. A vertex of the witness is an element $i$ of $V$ together with a set $L(S) \subseteq U$ with $k - 1$ elements for every set $S \subseteq V$ that has $k$ elements and contains $i$. Two vertices $(i, L)$ and $(j, M)$ are adjacent if $i \ne j$ and the sets $L(S)$ and $M(S)$ are disjoint for all $S$ that contain $i$ and $j$. The set $U$ is too small for $k$ pairwise disjoint sets with $k - 1$ elements. It is large enough for an embedding of $G$, because every $S$ contains two vertices that are not adjacent in $G$.

**The lower bound** (`LowerCombinatorics`, `Lower`). Let $k = 3$, let $A$ be an independent set in $G$, and let $H$ be a triangle-free EPPA witness for $G$. Every permutation of $A$ extends to an automorphism of $H$. (This idea is Hrushovski's, too.) So the number $w_j$ of the vertices of $H$ whose neighbours in $A$ form a given set with $j$ elements depends only on $j$. Suppose that $G$ has further vertices that are not adjacent to each other and have the same neighbours in $A$. Then $w_j$ is at least a certain multiple of $w_{j+d}$, because $H$ has no triangles. The graph $G$ is chosen such that this can be used for neighbourhoods of many different sizes, with steps of the length $d \approx \log\log n$. This gives a lower bound for $w_0$, and so for the number of vertices of $H$. For $k > 3$ the graph $G$ has $k - 3$ more vertices, which are adjacent to each other, to all vertices in $A$ and to all of these further vertices, and only those vertices of $H$ are counted that are adjacent to all $k - 3$ of them.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The graph $H_0$ | the vertices are pairs $(i, x)$ with a function $`x \colon V \setminus \{i\} \to \{0, 1\}`$, and $(i, x)$ and $(j, y)$ are adjacent if $x(j) \ne y(i)$ | the vertices are pairs $(i, X)$ with a set $X$, as described above. The two graphs are isomorphic |
| The colours | for the patterns of $H_0$ | the step is proved for an arbitrary graph and an arbitrary family of sets of its vertices |
| The embedding of $G$ in the second construction | the set for $i$ gets one element for every vertex of $S$ that is not adjacent to $i$, and is then filled up with new elements | the elements of the set for $i$ are labels of the pairs $(i, j)$ with $j \in S$; the pairs $(i, j)$ and $(j, i)$ have the same label if and only if $i$ and $j$ are not adjacent |
| The permutations of $U$ that belong to an isomorphism between subgraphs of $G$ | found by counting | found directly from the labels |
| The lower bound for $k > 3$ | derived from the one for $k = 3$ (Lemma 3.5) | proved for all $k$ at once |
| The sizes of the neighbourhoods | the numbers $(1 - \varepsilon)^i m$, rounded down | the same numbers, rounded up |
| The last estimate | a product over all steps | one induction, with other constants |

The comparison of the two upper bounds with each other (Remark 2.5) and the simpler lower bound $E_3(m + t + 1) \ge t^{m-t}$ (Corollary 3.3) are not formalized. The bound $2^{O(n^{k-1})}$ is derived from (i) in [`Solution.lean`](Solution.lean).

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
