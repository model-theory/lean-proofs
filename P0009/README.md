# NSOP₃ theories are NSOP₂

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.1, of the paper

> A. Chernikov, *SOP₂ = SOP₃*, 2026, [arXiv:2608.13291v1](https://arxiv.org/abs/2608.13291v1).

**The theorem is due to A. Chernikov.** Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The theorem in Lean is that of the paper, together with the other direction, which is due to M. Džamonja and S. Shelah. The proof has the same two cases as the one in the paper, but it differs from it in the part on trees**: no indiscernible trees are used. The places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the two theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $T$ be a complete first-order theory.

* A formula $\varphi(x; y)$ has the property *SOP₂* if there are tuples $b_s$ in a model of $T$, for all finite sequences $s$ of zeros and ones, such that the formulas $\varphi(x; b_t)$ for the initial segments $t$ of one sequence are consistent, but $\varphi(x; b_s)$ and $\varphi(x; b_t)$ have no common solution if neither of the sequences $s$ and $t$ is an initial segment of the other.
* A formula $\psi(z; z')$, where $z$ and $z'$ have the same length, has the property *SOP₃* if there are tuples $d_0, d_1, \dots$ in a model of $T$ such that $\psi(d_i; d_j)$ is true for all $i < j$, but there are no tuples $a_0, a_1, a_2$ such that $\psi(a_0; a_1)$, $\psi(a_1; a_2)$ and $\psi(a_2; a_0)$ are true.

The theory has one of these properties if some formula has it. Otherwise it is *NSOP₂* or *NSOP₃*. S. Shelah defined SOP₃, and the stronger properties SOP₄, SOP₅, …, in *Toward classifying unstable theories* ([Ann. Pure Appl. Logic 80 (1996)](https://doi.org/10.1016/0168-0072(95)00066-6)). M. Džamonja and S. Shelah, *On ◁\*-maximality* ([arXiv:math/0009087v2](https://arxiv.org/abs/math/0009087v2)), added SOP₂ and a property SOP₁. They proved that SOP₃ implies SOP₂ and that SOP₂ implies SOP₁ (Claim 2.3), and they asked whether these implications can be reversed (Question 2.4). S. Mutchnik proved that SOP₁ implies SOP₂, and asked the other half of the question again (*On NSOP₂ theories*, [J. Eur. Math. Soc. 28 (2026)](https://doi.org/10.4171/JEMS/1679), Theorem 1.6 and Problem 1.5): is every complete NSOP₃ theory NSOP₂? There are partial results of G. Conant, of I. Kaplan, N. Ramsey and P. Simon, and of Mutchnik; the introduction of the paper of Chernikov names them. The answer is yes.

* **The theorem of Chernikov.** Every complete NSOP₃ theory is NSOP₂. In other words, SOP₂ implies SOP₃. The two properties may belong to different formulas.
* **SOP₂ and SOP₃ are equivalent.** A complete theory is NSOP₂ if and only if it is NSOP₃.

| In the sources | In Lean, in `Challenge.lean` |
|---|---|
| SOP₂ (Džamonja and Shelah, Definition 2.2; Chernikov, Definition 2.1) | `Formula.HasSOPTwoIn`, `Theory.HasSOPTwo`, `Theory.IsNSOP2` |
| SOPₙ (Shelah, Definition 2.5; for $n = 3$ Chernikov, Definition 2.2) | `Formula.HasStrongOrderPropertyIn`, `Theory.HasStrongOrderProperty` |
| **Theorem 1.1 of Chernikov** | **`P0009.nsop3_implies_nsop2`** |
| **the same with the first part of Claim 2.3 of Džamonja and Shelah** | **`P0009.nsop2_iff_nsop3`** |

With the theorem of Mutchnik, SOP₁, SOP₂ and SOP₃ are the same property of complete theories. This theorem is not formalized here.

## The proof in Lean

The main file is [`Formalized/P0009.lean`](../Formalized/P0009.lean); the names below are files in `Formalized/P0009`.

Let $\varphi(x; y)$ have SOP₂ with the tuples $b_s$. Call the sequences $s$ *nodes*, and say that $t$ lies above $s$ if $s$ is an initial segment of $t$. For every node $s$ choose a tuple $c_s$ that satisfies $\varphi(x; b_t)$ for all initial segments $t$ of $s$. Two tuples $y$ and $y'$ are *incompatible* if $\varphi(x; y)$ and $\varphi(x; y')$ have no common solution.

* **A criterion for SOP₃** (`Triangles`). Let $A(v; p)$ and $B(v; p)$ be formulas, and let $v_i$ and $p_i$ be tuples such that, for all $i < j$, the formulas $A(v_i; p_j)$ and $B(v_j; p_i)$ are true, but $A(v; p_i)$ and $B(v; p_j)$ have no common solution. Then the theory has SOP₃. This is Lemma 2.3 of the paper. By compactness it is enough to have finite sequences of every length.
* **Two cases** (`Forward`). Let $h_0, \dots, h_{n-1}$ be a chain of nodes, each of them above the earlier ones, and write $b_i$ and $c_i$ for the tuples of the node $h_i$. A *cut* of the chain is a number $i$ such that no $v$ satisfies $\varphi(c_t; v)$ for all $t \le i$ and is incompatible with $b_l$ for all $l > i$. If there are chains of every length without a cut, then there are tuples $v_i$ that satisfy $\varphi(c_t; v_i)$ for all $t \le i$ and are incompatible with $b_l$ for all $l > i$. The criterion applies to them, with $p_i = (b_i, c_i)$. Otherwise every chain of some length $n$ has a cut.
* **Chains with copies** (`Mirror`). Let $F$ be any relation between sets of nodes. For every $N$ there is a chain $h_0, \dots, h_N$ with the following property. For every $j$ there is a copy of the nodes $h_{j+1}, \dots, h_N$ that is not comparable with these nodes, but has the same relations $F$ to the sets of nodes among $h_0, \dots, h_j$. The proof is an induction on $N$. Above the first node $s$ there are infinitely many nodes no two of which are comparable. Choose a chain that is shorter by one above each of them. By the pigeonhole principle two of these chains have the same relations to $s$. One of them continues the chain, and the other one is the copy.
* **The second case** (`Blocks`, `Forward`). Take a long chain with copies, where $F$ is the relation in the definition of a cut. By Ramsey's theorem it has a long subsequence of which all subsequences of length $n$ have the same cuts. Let $i$ be one of them. Divide the subsequence into blocks of length $n$. For every block let $v$ be the tuple $b$ of its first node, and let $p$ consist of the tuples $c_0, \dots, c_i$ of its first nodes and of the tuples $b$ that belong to the copies of its last nodes. These tuples satisfy the criterion. The number $i$ may depend on the number of blocks, but one of the finitely many numbers $i < n$ occurs for arbitrarily many blocks.
* **SOP₃ implies SOP₂** (`Converse`). If $\psi(z; z')$ has SOP₃, then by compactness there are tuples $d_q$ for all rational numbers $q$ such that $\psi(d_q; d_{q'})$ is true for $q < q'$. The formula $\psi(y_0; x) \wedge \psi(x; y_1)$ says that $x$ lies between $y_0$ and $y_1$. It has SOP₂: the nodes of the tree get the intervals that occur in the construction of the Cantor set.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The tree | is replaced by a tree of indiscernibles with leaves at the ends of the branches (Facts 2.6 and 2.8, after I. Kaplan, N. Ramsey and P. Simon, *Generic stability independence and treeless theories*, [arXiv:2305.01296v2](https://arxiv.org/abs/2305.01296v2), Lemmas 3.8 and 7.9). This needs a theorem of Ramsey type for trees | stays as it is. The chains with copies take the place of indiscernibility. Their construction uses the pigeonhole principle, and after it Ramsey's theorem for sequences |
| The nodes | sequences of arbitrary natural numbers, also infinite ones, the leaves | finite sequences of zeros and ones, as in the definition of Džamonja and Shelah. The tuples $c_s$ belong to nodes, and there are no leaves. `Trees` proves that both kinds of trees give the same property SOP₂ |
| The two cases | are distinguished by one chain, the empty sequence and the sequences $0, 00, 000, \dots$ | are distinguished by all chains of a given length |
| The second case | the configuration of Lemma 3.1, in which the types are compared with those on the chain | the blocks that are described above, with the copies in the place of the nodes $\rho$ of Lemma 3.1 |
| SOP₃ implies SOP₂ | is cited from Džamonja and Shelah, who use another form of SOP₃, with two formulas | is proved for the definition of SOP₃ above, with the same idea |

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), and from [TauCeti](https://github.com/TauCetiProject/TauCeti) Ramsey's theorem and the compactness theorem for formulas with free variables. The file with the definition of the properties SOPₙ, `Formalized/P0091/StrictOrder.lean`, was written for the entry P0091. It imports files on forking, on monster models and on stable formulas, and parts of files of TauCeti and of [PaperLib](https://github.com/google-deepmind/formal-papers) that are copied to `Formalized/Vendor`. The theorems here do not use these files. All three projects are under the Apache License 2.0.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the sources say was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
