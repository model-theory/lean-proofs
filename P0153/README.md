# Monadically dependent classes have few types over finite sets

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorem 1.1 and Corollaries 1.2 and 1.3 of the paper

> *Monadically dependent classes have few types over finite sets*, version 4 of 1 January 2027, <https://model-theory.github.io/papers/P0153/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $`\theta(x,y)`$ be a formula in which finitely many additional unary predicates may occur. In a structure $M$ with some interpretation of these predicates it defines a graph: the vertices are the elements of $M$, and two different elements $a$ and $b$ are adjacent if $`\theta(a,b)`$ or $`\theta(b,a)`$ is true. A class $C$ of structures is *monadically independent* if there is a formula $\theta$ such that every finite graph is isomorphic to an induced subgraph of the graph that $\theta$ defines in some $M \in C$, for some interpretation of the predicates. Otherwise $C$ is *monadically dependent*. Examples of monadically dependent classes are the nowhere dense classes of graphs, such as the class of all planar graphs, and the classes of graphs of bounded twin-width.

For a structure $M$ and a set $A \subseteq M$ let $`\mathrm{Types}_{k,q}(M/A)`$ be the set of all types over $A$ of quantifier rank $q$ that are realized by $`k`$-tuples in $M$. J. Dreier, N. Mählmann and S. Toruńczyk, *First-order model checking on monadically dependent graph classes*, [arXiv:2611.08143v2](https://arxiv.org/abs/2611.08143v2), prove that in a monadically dependent class of graphs the number of these types is bounded by a polynomial in $|A|$ (Theorem 5.4). They use this bound in their proof that first-order model checking is fixed-parameter tractable on all these classes (Theorem 1.1). Their Conjecture 6.10 is: *Let $`C`$ be a monadically dependent class of structures over a finite relational signature. Then for every $`k, q \in \mathbb{N}`$ and real $`\varepsilon > 0`$ there is a constant $`c = c(C, k, q, \varepsilon)`$ such that for every $`M \in C`$ and every finite, non-empty $`A \subseteq M`$, $`|\mathrm{Types}_{k,q}(M/A)| \le c|A|^{k+\varepsilon}`$.*

They note that for nowhere dense classes of graphs this follows from a proof of M. Pilipczuk, S. Siebertz and S. Toruńczyk ([arXiv:1705.09336v2](https://arxiv.org/abs/1705.09336v2), Theorem 4), and that even for these classes the number $\varepsilon$ cannot be omitted in general. If the structures in $C$ can be arbitrarily large, then no exponent smaller than $k$ is enough, because different $`k`$-tuples of elements of $A$ have different types over $A$.

For the types of a single formula the bound was known, even without $\varepsilon$, for classes of graphs of bounded expansion (Theorem 4 of the article of Pilipczuk, Siebertz and Toruńczyk), of bounded clique-width (A. Paszke and M. Pilipczuk, [arXiv:2003.14177v1](https://arxiv.org/abs/2003.14177v1), Theorem 1) and of bounded twin-width (J. Gajarský, M. Pilipczuk, W. Przybyszewski and S. Toruńczyk, [arXiv:2206.08248v1](https://arxiv.org/abs/2206.08248v1), Theorem 1.3). For all monadically dependent classes of finite graphs, J. Dreier, N. Mählmann, R. McCarty, M. Pilipczuk and S. Toruńczyk proved the bound with $\varepsilon$ for the neighbourhoods of single vertices ([arXiv:2607.10941v1](https://arxiv.org/abs/2607.10941v1), Theorem 2), and J. Dreier, N. Mählmann, M. Pilipczuk and S. Toruńczyk for all formulas in two single variables, together with the case $k = q = 1$ of the conjecture ([arXiv:2611.06804v1](https://arxiv.org/abs/2611.06804v1), Lemmas 5.1 and 5.3).

* **Theorem 1.1** (`P0153.ncard_types_le`). The conjecture is true.
* **Corollary 1.2** (`P0153.ncard_formulaTypes_le`). Let $C$ be a monadically dependent class of structures in a relational language, which may be infinite, and let $`\varphi(x;y)`$ be a formula, where $x$ has length $k$. Then for every $`\varepsilon > 0`$ there is a constant $c$ such that at most $`c|A|^{k+\varepsilon}`$ different $`\varphi`$-types over $A$ are realized in $M$, for all $M \in C$ and all nonempty finite sets $A \subseteq M$. For monadically stable classes of graphs, which are special monadically dependent classes, this is Conjecture 3 of J. Dreier, I. Eleftheriadis, N. Mählmann, R. McCarty, M. Pilipczuk and S. Toruńczyk, *First-order model checking on monadically stable graph classes*, [arXiv:2311.18740v1](https://arxiv.org/abs/2311.18740v1).
* **The number $`\varepsilon`$ cannot be omitted** (`P0153.exists_class_not_ncard_types_le`; in the paper after Theorem 1.1). There is a monadically dependent class of finite graphs with the following property. For all $k \ge 1$ and all $q$ there is no constant $c$ such that $`|\mathrm{Types}_{k,q}(M/A)| \le c|A|^k`$ for all $M$ in the class and all nonempty finite sets $A \subseteq M$.
* **Corollary 1.3** (`P0153.vc_eq_of_isMonadicallyNIP`). Let $T$ be a complete theory without finite models that is monadically NIP: no expansion of a model of $T$ by unary predicates has the independence property. Then $`\mathrm{vc}^T(n) = n`$ for all $n \ge 1$. Here the VC-density of a formula $`\varphi(x;y)`$ is the infimum of all $r \ge 0$ such that, for a constant $c$, every nonempty finite set $Y$ of tuples in a model has at most $`c|Y|^r`$ subsets of the form $`\{a \in Y : \varphi(a;b)\}`$, and $`\mathrm{vc}^T(n)`$ is the supremum of the VC-densities of all formulas in which $y$ has length $n$ (M. Aschenbrenner, A. Dolich, D. Haskell, D. Macpherson and S. Starchenko, [arXiv:1109.5438v1](https://arxiv.org/abs/1109.5438v1), Section 3.2). These authors proved the equation for infinite ordered sets of finite width with additional unary predicates (Corollary 6.10), and an optimal bound for infinite trees is due to A. Bobkov ([*VC-density for trees*](https://doi.org/10.1007/s00153-018-0652-1), Arch. Math. Logic 58 (2019)). The equation also follows from a theorem of A. Chernikov, [*Bounding VC density by dp-rank*](https://github.com/archernikov/vc-density-dp-rank/tree/104fdf8c45ddc68061bb06145d59516e007522cd), 2026, a proof in Lean (`VC.home`): it holds in every complete dp-minimal theory without finite models, which answers a question in Section 1.3 of the paper. Monadically NIP theories are dp-minimal, by a theorem of S. Braunfeld and M. C. Laskowski ([arXiv:2104.12989v3](https://arxiv.org/abs/2104.12989v3), Theorem 1.1).

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| monadically dependent classes, Section 1 | `P0153.IsMonadicallyDependent`, `P0153.IsMonadicallyIndependent` |
| quantifier rank | `P0153.quantifierRank` |
| $`\mathrm{tp}_q(b/A)`$ and $`\mathrm{Types}_{k,q}(M/A)`$ | `P0153.tp`, `P0153.Types` |
| $`\varphi`$-types over $A$ | `P0153.FormulaTypes` |
| monadically NIP theories, Section 1.1 | `P0153.IsMonadicallyNIP`, with `P0153.HasIndependenceProperty` |
| VC-density and $`\mathrm{vc}^T(n)`$, Section 1.1 | `P0153.vcDensity`, with `P0153.IsVCExponent`, and `P0153.vc` |
| **Theorem 1.1, Conjecture 6.10 of Dreier, Mählmann and Toruńczyk** | **`P0153.ncard_types_le`** |
| the example after Theorem 1.1 | `P0153.exists_class_not_ncard_types_le` |
| **Corollary 1.2** | **`P0153.ncard_formulaTypes_le`** |
| **Corollary 1.3** | **`P0153.vc_eq_of_isMonadicallyNIP`** |

The definitions in `Challenge.lean` need nothing but Mathlib. [`Solution.lean`](Solution.lean) proves that they mean the same as those of the library, which are in [`Formalized/P0153/Defs.lean`](../Formalized/P0153/Defs.lean), [`Formalized/P0153/Theories.lean`](../Formalized/P0153/Theories.lean) and [`Formalized/Common/VCDensity.lean`](../Formalized/Common/VCDensity.lean).

## The proof in Lean

The main file is [`Formalized/P0153.lean`](../Formalized/P0153.lean). The proof of Theorem 1.1 has the same three steps as the paper.

**1. Codes** (`Formalized/P0153/Codes.lean`). Every type of quantifier rank $r$ over $A$ has a nonempty set of codes. These are tuples of elements of $A$ of bounded length, each with an index from a fixed finite set. Different types have no code in common, and a formula with a predicate for $A$ says which tuples are codes of the type of $b$. This is proved by induction on $r$: the type of quantifier rank $r + 1$ of $b$ is determined by the set of the codes of all types of quantifier rank $r$ of the tuples $`(b,a)`$, and this set is defined by one formula. For the types of a single formula the codes come from `P0153.exists_decode` (`Formalized/P0153/Compression.lean`): a set from a family of VC-dimension $d$ is described on every finite nonempty set $Y$ by a number of elements of $Y$ and of bits that depends only on $d$.

**2. Types of single elements** (`Formalized/P0153/Elements.lean`). There are sets $`U_1, \dots, U_d \subseteq A`$ such that for a large part of the types of single elements exactly one code, among those with a given index, is in $`U_1 \times \dots \times U_d`$ (`Formalized/P0153/Select.lean`). Two elements of $A$ are joined by an edge if they occur together in one of these codes. If there were too many types, then this graph would have many edges on some subset of $A$. A graph with many edges has a set of edges from which every given finite graph can be read off by walks of bounded length (`Formalized/P0153/Growth.lean`, `Formalized/P0153/Linked.lean`). The edges come from elements of $M$, so unary predicates can mark them, and then one formula defines all finite graphs in structures of $C$ (`Formalized/P0153/Sparse.lean`). This contradicts monadic dependence.

**3. Types of tuples** (`Formalized/P0153.lean`). The passage from single elements to $`k`$-tuples is by induction on $k$. The first entry of a tuple is replaced by a representative of its type of quantifier rank $q + k - 1$, and this element is added to $A$.

Corollary 1.2 is derived in [`Solution.lean`](Solution.lean), as in the paper. Only finitely many symbols occur in $\varphi$, and the type of quantifier rank $q$ of a tuple in the language with these symbols determines its $`\varphi`$-type, where $q$ is the quantifier rank of $\varphi$.

**The example** (`Formalized/P0153/Sharp.lean`). For every number $d$ take a finite regular graph of degree $d + 2$ without cycles of length less than $d + 3$ (a theorem of P. Erdős and H. Sachs) and subdivide every edge once. Let $A$ be the set of the old vertices. There are $`\frac{d+2}{2}|A|`$ new vertices, and no two of them have the same neighbours in $A$. So there are too many types. The class of these graphs is monadically dependent. This follows from two facts. First, in a graph without short cycles every large set of vertices contains many vertices that are far from each other after one vertex of the graph has been deleted (`Formalized/P0153/Wide.lean`). Second, let $`\theta(x,y)`$ be a formula with colours. Then the vertices are of finitely many kinds, which depend on their neighbourhoods. If two vertices of the same kind are far from each other, then $`\theta`$ does not distinguish between them with respect to any vertex that is far from both. This is proved with an Ehrenfeucht–Fraïssé game in which only short distances matter (`Formalized/P0153/Swap.lean`). For every number $N$ consider the graph whose vertices are the numbers $t < N$ and all sets of such numbers, where a number is adjacent to the sets that contain it. By the two facts, no fixed formula encodes all these graphs in graphs of the class.

**Corollary 1.3** (`Formalized/P0153/Theories.lean`). If one formula with unary predicates encoded all finite graphs in models of $T$, then by compactness one expansion of a model would have the independence property. So the models of a monadically NIP theory form a monadically dependent class. This remains true if we keep only the relation that a formula $`\varphi(x;y)`$ defines. Theorem 1.1 for $q = 0$ and this class of structures with one relation gives the upper bound. The lower bound $`\mathrm{vc}^T(n) \ge n`$ holds for the formula $`x = y_1 \vee \dots \vee x = y_n`$ (`Formalized/Common/VCDensity.lean`).

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Formulas on tuples have bounded VC-dimension in a monadically dependent class (J. T. Baldwin and S. Shelah) | cited | proved by induction on the number of variables (`P0153.Uniform.tame` in `Formalized/P0153/Nip.lean`) |
| Uniform definability of types over finite sets | a theorem of S. Eshel and I. Kaplan ([arXiv:1904.10336v2](https://arxiv.org/abs/1904.10336v2), Theorem 14) | a statement on families of sets, `P0153.exists_decode`. As in their paper, the proof combines the sample compression schemes of S. Moran and A. Yehudayoff with a theorem of X. Chen, Y. Cheng and B. Tang on teaching sequences; it uses neither theories nor compactness |
| Graphs with many edges | contain subdivisions of any given finite graph with paths of a fixed length, a theorem of O. Janzer ([arXiv:1905.08001v1](https://arxiv.org/abs/1905.08001v1), Theorem 1.6) | a weaker statement on walks, `P0153.exists_linked` |
| Codes | tuples of elements of $A$, where $A$ has at least two elements | tuples of elements of $A$ with an index from a finite set; $A$ may have only one element |
| The sets $U_j$ | initial segments of a random enumeration of $A$ | random colourings of $A$ |
| Comparison of types | by formulas | by the back-and-forth game; formulas with parameters occur only at the end |
| The class of graphs in the example | the subdivisions of all finite graphs whose maximum degree is at most their girth | one of these graphs for every $d$ |
| The class in the example is monadically dependent | because it is nowhere dense | proved directly, as described above |
| Corollary 1.3 | follows from Corollary 1.2; function symbols are replaced by relation symbols for their graphs | follows from Theorem 1.1 for structures with one relation |

Two remarks of the paper are not formalized. By the first one, after Corollary 1.2, a class of structures is monadically dependent if and only if it has monadically low VC-density. By the second one, in Section 1.3, Theorem 1.1 and Corollary 1.2 become false if monadic dependence is replaced by dp-minimality.

The file [`Formalized/P0153/Examples.lean`](../Formalized/P0153/Examples.lean) tests the definitions: the class of all finite graphs is monadically independent, the class of all sets without structure is monadically dependent, and there are always at least $`|A|^k`$ types of $`k`$-tuples over $A$. The theorems do not use it.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and, for the theorem of Erdős and Sachs, [PaperLib](https://github.com/google-deepmind/formal-papers). The file of PaperLib that it needs is in the folder [`PaperLib`](../PaperLib), without changes. All of them are under the Apache License 2.0. The authors of the conjecture have a [formalization in Lean](https://laxarchive.org/lax-185574/) of the results of their paper, among them the polynomial bound for classes of graphs. It was not used here.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
