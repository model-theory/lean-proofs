# A countably categorical supersimple theory without stable forking

This folder contains a proof in [Lean 4](https://lean-lang.org/) of parts (i) and (ii) of the main theorem, 1.2, of the paper

> *A countably categorical supersimple theory without stable forking*, version 5 of 31 December 2026, <https://model-theory.github.io/papers/P0110/>.

**The statements in Lean are parts of those of the paper. The proof differs in part from the one in the paper**, because the theory is a variant of the one there and its properties are proved from the definitions; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A formula $\varphi(x; y)$ is *stable* if there are no tuples $a_i$ and $b_j$ such that $\varphi(a_i; b_j)$ is true if and only if $i < j$. A theory has *stable forking* if forking always comes from stable formulas: whenever the type of a tuple $a$ over a set $B$ forks over a subset $C$ of $B$, it contains a formula $\varphi(x; b)$ that forks over $C$ and for which $\varphi(x; y)$, a formula without parameters, is stable. The *stable forking conjecture* of B. Hart, B. Kim and A. Pillay (1996) says that every simple theory has stable forking. J. Freitag and S. Mutchnik, *A counterexample to the stable forking conjecture*, [arXiv:2609.00436v2](https://arxiv.org/abs/2609.00436v2), found a supersimple theory without stable forking in 2026. They write that some main cases of the conjecture remain open. Two parts of their Question 4.7 are answered here:

1. "Do supersimple theories of finite SU-rank satisfy the conclusion of the stable forking conjecture?"
2. "Do countably categorical simple theories satisfy the conclusion of the stable forking conjecture?"

It was known that countably categorical supersimple theories have stable forking if they are CM-trivial (D. Palacín and F. O. Wagner, [arXiv:1006.5526v5](https://arxiv.org/abs/1006.5526v5), Corollary 4.4). In all countably categorical supersimple theories it was known for forking between elements of rank two (A. Peretz, [arXiv:math/0412356v1](https://arxiv.org/abs/math/0412356v1), Theorem 2; extended by D. A. Brower, [Ph.D. thesis](https://doi.org/10.7274/9306sx63f5x), University of Notre Dame, 2012, Theorem 2.3.4). B. Kim ([J. Symb. Log. 66 (2001)](https://doi.org/10.2307/2695047)) proved the conjecture for one-based theories with elimination of hyperimaginaries. In general the answer to both questions is no.

* **The first question.** Not every complete supersimple theory of finite SU-rank has stable forking.
* **The second question.** Not every complete, countably categorical, simple theory in a countable language has stable forking.
* **One theory for both.** There is a complete theory in a finite relational language that is countably categorical and supersimple of finite SU-rank, and that does not have stable forking.
* **Failure for two elements.** In such a theory there are elements $a$ and $b$ of a model such that the type of $a$ over $b$ forks over the empty set, but every formula $\varphi(x; y)$ for which $\varphi(x; b, \dots, b)$ belongs to this type and forks over the empty set has the order property. Moreover, the type of an $`m`$-tuple over any set has SU-rank at most $200m$.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| the order property, stable formulas (Section 1) | `Formula.HasOrderPropertyIn`, `Theory.IsStableFormula` |
| forking | `Formula.Divides`, `Formula.Forks`, `TypeForks` |
| stable forking (Section 1) | `Theory.HasStableForking` |
| simple theories; supersimple theories of finite SU-rank (after Theorem 1.2) | `Theory.IsSimple`; `Theory.IsSupersimple`, `SURankGE`, `Theory.HasFiniteSURank` |
| **the answer to Question 1.1 (a)** | **`P0110.not_forall_finite_rank_hasStableForking`** |
| **the answer to Question 1.1 (b)** | **`P0110.not_forall_categorical_hasStableForking`** |
| **Theorem 1.2 (i)**, and that the theory does not have stable forking | **`P0110.exists_categorical_finite_rank_not_hasStableForking`** |
| **Theorem 1.2 (i) and (ii)**, and the bound for the SU-rank in **Theorem 6.5** | **`P0110.exists_two_elements_without_stable_formula`** |

The paper works in a monster model. In Lean tuples and sets of parameters lie in some model of the theory, and further tuples and sets may be taken from an elementary extension. By compactness this gives the same notions. For the SU-rank, `IsMonster.suRankGE_succ_iff` in [`Formalized/Common/Supersimple.lean`](../Formalized/Common/Supersimple.lean) proves this.

## The proof in Lean

The main file is [`Formalized/P0110.lean`](../Formalized/P0110.lean); the names below are files in `Formalized/P0110`.

* **The predimension** (`Defs`). The structures consist of points of two kinds, $P$ and $Q$, and of lines. A point can lie on a line; this is an *incidence*. A point of the kind $P$ and one of the kind $Q$ can be adjacent; this is an *edge*. A *triangle* consists of two adjacent points and a line through both of them. The predimension $\delta(X)$ of a finite set $X$ is $101$ times the number of its points, plus $200$ times the number of its lines, minus $100$ times the number of its incidences, minus the number of its edges, plus the number of its triangles.
* **Submodularity** (`Basic`, `Closing`, `Submodular`, `Sparse`). A set is *closed* if it contains with any two points that are not adjacent all lines through both of them, and with any two lines all their common points. Because the triangles are counted with a positive sign, $\delta$ is not submodular on all finite sets. On closed sets it is, if there are not too many incidences. The proof also describes when equality holds.
* **Amalgams** (`Strong`, `IsoOn`, `Free`, `Faces`). Let $\mathcal{K}$ be the class of all finite structures with few incidences in which $|X| < 3^{\delta(X)}$ for every closed subset $X$. A closed subset is *strong* if every larger closed subset has a larger predimension. Two structures in $\mathcal{K}$ with a common strong subset have a free amalgam in $\mathcal{K}$. Three structures can be amalgamated as well if they fit together like the faces of a tetrahedron.
* **The theory** (`Generic`, `Language`, `Model`). There is a countable structure that realizes every extension of a finite strong subset to a structure in $\mathcal{K}$ in which it is strong. Its complete theory is the example. Every finite subset has a least strong set that contains it, its closure. The number of the elements of the closure is bounded, and so the automorphism group has only finitely many orbits on the $`n`$-tuples. Therefore the theory is countably categorical.
* **It is supersimple of finite SU-rank** (`Independence`, `Simple`, and `Formalized/Common/CountablyCategorical/Reflection`). The rank of a finite set is the predimension of its closure. The amalgams of three structures give an independence theorem over finite sets. It follows that no formula has the tree property, and that forking lowers the rank: if a formula $\varphi(x; b)$ is true for $a$ and forks over a finite set $C$, then the rank of $a$ over $Cb$ is smaller than the rank of $a$ over $C$, where the rank of $a$ over $C$ is the difference of the ranks of $aC$ and $C$. The rank of an $`m`$-tuple is at most $200m$.
* **Stable forking fails** (`HalfGraph`). An edge between two points on a common line costs nothing, because the triangle makes up for it. So points $p_0, p_1, \dots$ and $q_0, q_1, \dots$ can be placed on a line such that $p_i$ and $q_j$ are adjacent if and only if $i < j$. If $i < j$, then the type of $p_i$ over $q_j$ forks over the empty set, because the formula "$`x`$ is adjacent to $`q_j`$" divides. If $j \le i$, then it does not fork. All pairs $(p_i, q_j)$ with $i < j$ have the same type. So if a formula $\varphi(x; q_j)$ is true for $p_i$ and forks over the empty set for one pair with $i < j$, then $\varphi(p_i; q_j)$ is true exactly for $i < j$, and $\varphi$ has the order property. This argument is also used by Freitag and Mutchnik.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The structures | at most one line passes through two distinct points that are not adjacent | this condition is omitted, because the proof does not need it. So the theory is not literally that of the paper |
| The theory | is given by axioms. Its models are the rich structures of any size | the complete theory of a rich structure on the set of the natural numbers |
| Closing up a set (Lemma 3.1) | the least closed set that contains the given one; its elements and incidences are counted | a closed set with the necessary properties, which is constructed by adding one element at a time |
| Simplicity (Theorem 6.5) | from the theorem of Kim and Pillay on independence relations, in a monster model | from the definition: no formula has the tree property. The argument takes place in the countable model |
| Forking and the rank (Theorem 6.5) | a type forks if and only if the rank drops | forking lowers the rank. The other direction is not needed |
| The type of $p_i$ over $q_j$ forks for $i < j$ | because the rank drops | because the formula "$`x`$ is adjacent to $`q_j`$" divides: there are infinitely many points of the kind $Q$ such that no point is adjacent to more than $100$ of them |
| The half graph | is infinite, on a line of a monster model | finite half graphs of every size in the countable model. The order property follows by compactness |

The paper proves more about its theory. It has weak elimination of imaginaries, and no infinite group is interpretable or type-definable in it (part (iii) of Theorem 1.2). This answers another part of Question 4.7. The SU-rank is equal to the rank above (Theorem 6.7), so $a$ and $b$ have SU-rank $101$ (Remark 7.3). The theory is not CM-trivial (Corollary 9.1), and dependent dividing and stable Kim-forking fail over each of its models (Theorem 9.4). None of this is formalized. The part of Question 4.7 on tuples of SU-rank $3$ is not settled by the paper.

The files `Formalized/Common/Monster.lean`, `Formalized/Common/Monster/Construction.lean`, `Formalized/Common/Monster/Saturated.lean` and `Formalized/Vendor/TauCeti/ModelTheory/Saturation/Supplement.lean` belong to the comparison with the SU-rank in a monster model. The four theorems do not use them.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), and from [TauCeti](https://github.com/TauCetiProject/TauCeti) a theorem on back-and-forth systems between countable structures. The files in `Formalized/Vendor` are copied from TauCeti and from [PaperLib](https://github.com/google-deepmind/formal-papers). Those from PaperLib are parts of two files, on the order property and on the theorem of Engeler, Ryll-Nardzewski and Svenonius. All three projects are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
