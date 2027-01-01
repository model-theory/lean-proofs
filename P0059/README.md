# A rosy NSOP₁ theory that is not simple

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.2, and of Corollary 1.3 of the paper

> *A rosy NSOP₁ theory that is not simple*, version 2 of 1 January 2027, <https://model-theory.github.io/papers/P0059/>.

**The proof differs in part from the one in the paper**, because the example is a variant of the one there; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A first-order theory is *simple* if no formula has the tree property. In simple theories forking gives a notion of independence with good properties. Two larger classes of theories keep a part of this: in *rosy* theories there is thorn-forking, and in *NSOP₁* theories there is Kim-forking over models. Every simple theory is rosy and NSOP₁. The question is whether the converse is true. B. Kim and C. d'Elbée asked it independently of each other. A. Miguel-Gómez, *On stable Kim-forking and rosy theories*, J. Symb. Log. (2025), [arXiv:2503.23936v1](https://arxiv.org/abs/2503.23936v1), Question 1.1, states it as follows: "Is there an NSOP₁ rosy theory which is not simple?"

Several NSOP₁ theories that are not simple were known not to be rosy. Miguel-Gómez proved that the answer is no if the *stable Kim-forking conjecture* is true (Corollary 4.7). A theory has *stable Kim-forking over models* if every type over a set $B$ that Kim-forks over a model $M \subseteq B$ contains a formula $\varphi(x; b)$ that Kim-forks over $M$ and for which $\varphi(x; y)$, a formula with parameters from $M$, is stable. The property was introduced by Y. Bossut ([arXiv:2510.27347v1](https://arxiv.org/abs/2510.27347v1), Definition 3.2). The conjecture says that every NSOP₁ theory has it (Miguel-Gómez, Conjecture 3.2). For some classes of theories rosy and NSOP₁ together do imply simple: I. Kaplan, N. Ramsey and P. Simon ([arXiv:2305.01296v2](https://arxiv.org/abs/2305.01296v2), Corollary 4.9 and Theorem 6.5) proved that treeless theories, which include all stable and all binary theories, are rosy, and that treeless NSOP₁ theories are simple, and Bossut ([arXiv:2403.07616v8](https://arxiv.org/abs/2403.07616v8), Remark 3.2.17) showed that certain NSOP₁ theories are rosy only if they are simple. G. Conant ([arXiv:1505.00762v5](https://arxiv.org/abs/1505.00762v5), Corollary 6.6, Theorem 7.17 and Section 10) proved that modular free amalgamation theories are rosy, and that each of them is simple or has SOP₃; theories with SOP₃ are not NSOP₁.

The answer is yes, there is such a theory.

1. There is a complete theory in a countable language that is NSOP₁ and rosy, but not simple. It has the tree property of the second kind (TP₂).
2. In other words, it is not true that every complete theory that is NSOP₁ and rosy is simple.
3. The theory has further properties: quantifier elimination and weak elimination of imaginaries, and it does not have stable Kim-forking over models. *Weak elimination of imaginaries* means that every imaginary element $e$ is definable over a finite tuple of elements that are algebraic over $e$.
4. Every simple theory is NSOP₁ and rosy. This is the known direction (M. Džamonja and S. Shelah, [arXiv:math/0009087v2](https://arxiv.org/abs/math/0009087v2), Claim 2.5; A. Onshuus, [arXiv:math/0205004v2](https://arxiv.org/abs/math/0205004v2), Section 5.1), which is proved here, too.

So the stable Kim-forking conjecture is false, by the theorem of Miguel-Gómez and also directly by the third theorem. This can also be derived from the results of J. Freitag and S. Mutchnik, *A counterexample to the stable forking conjecture*, [arXiv:2609.00436v2](https://arxiv.org/abs/2609.00436v2), who found a simple theory without stable forking.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| the tree property, TP₂, SOP₁ (Section 1) | `Formula.HasTreePropertyIn`, `Formula.HasTreePropertyTwoIn`, `Formula.HasSOPOneIn` |
| simple, NTP₂ and NSOP₁ theories | `Theory.IsSimple`, `Theory.IsNTP2`, `Theory.IsNSOP1` |
| rosy theories, by local thorn-ranks as in the work of A. Onshuus | `ThornRankGE`, `Theory.IsRosy` |
| quantifier elimination, weak elimination of imaginaries (Definition 2.1) | `Theory.HasQuantifierElimination`, `Theory.HasWeakEliminationOfImaginaries` |
| the monster model (Section 2) | `IsSaturated`, `IsMonster` |
| Kim-forking (Section 7), stable Kim-forking over models (Section 1) | `GlobalType.IsInvariant`, `GlobalType.IsMorleySequence`, `Formula.KimDivides`, `Formula.KimForks`, `TypeKimForks`, `Formula.IsStableAt`, `HasStableKimForkingIn` |
| **Theorem 1.2**, parts (ii), (iii) and (iv), **the answer to Question 1.1** | **`P0059.exists_nsop1_rosy_not_simple`** |
| the same answer in other words | `P0059.not_forall_nsop1_rosy_simple` |
| **Theorem 1.2**, all parts, and **Corollary 1.3** with Proposition 7.3 | **`P0059.exists_nsop1_rosy_not_hasStableKimForking`** |
| every simple theory is rosy and NSOP₁ (cited in Section 1) | `P0059.nsop1_and_rosy_of_simple` |

*Rosy theories.* The definition in Lean is that of Onshuus: for all finite sets $\Phi$ and $\Psi$ of formulas $\varphi(x; y)$ and $\psi(z; y)$ and every number $k$, the local thorn-rank of the formula $x = x$ is finite. This rank is at least $n + 1$ if for some $\varphi \in \Phi$, $\psi \in \Psi$ and some parameters $c$ there are infinitely many $q$ with $\psi(c; q)$ for which the rank of $\varphi(x; q)$ is at least $n$, while the formulas $\varphi(x; q)$ with $\psi(c; q)$ are $`k`$-inconsistent. Here $q$ stands for imaginary elements, that is, for classes of tuples with respect to a definable equivalence relation. In the work of Onshuus $x$ and the parameters may be imaginary, too. `Challenge.lean` explains why this gives the same rosy theories. Miguel-Gómez defines rosy theories by the local character of thorn-forking, and this is equivalent (A. Onshuus, [arXiv:math/0306003v1](https://arxiv.org/abs/math/0306003v1), Theorem 2.1.1).

*Stable Kim-forking.* The third theorem is about the theory $T$ itself, as Proposition 7.3 of the paper. Corollary 1.3 is about the theory $`T^{\mathrm{eq}}`$, in which elements may be imaginary. `Challenge.lean` explains why the statement for $T$ gives the one for $`T^{\mathrm{eq}}`$: imaginary elements can be replaced by representatives. Everything takes place in a monster model, a $\kappa$-saturated and strongly $\kappa$-homogeneous model. The theorem holds for every uncountable cardinal $\kappa$ and for every such model, so it does not depend on conventions about $\kappa$.

## The proof in Lean

The main file is [`Formalized/P0059.lean`](../Formalized/P0059.lean); the names below are files in `Formalized/P0059`, if no other folder is named.

*The example.* Every element $p$ of a structure $M$ arranges the elements of $M$ on disjoint lines, the *components* with respect to $p$. So two elements of one component have positions on the same line (`Family`). The language contains neither the components nor the positions. For every $k$ it has relations between $p$, $x$ and $y$. They say that $x$ and $y$ are in one component with respect to $p$, and they give the difference of their positions, rounded to a multiple of $2^{-(k+4)}$. The language also has unary functions, which do not depend on $p$, and for two elements that are joined by such a function the rounding may have a slightly larger error (`Structure`, `Formalized/Common/Rounded`). Because of this, finitely much information about a structure decides whether it can be extended by a new element with given properties (`Extension`). The theory of the example is the model completion of the class of all these structures. It is complete and has quantifier elimination (`Theory`, `Formalized/Common/ModelCompanion.lean`).

* **The theory has TP₂** (`TreeProperty`). The formula says that $x$ and $y$ are in one component with respect to $p$ and have almost the same position. Different components for one $p$ are disjoint, but the components of $x$ with respect to different elements $p$ can be chosen independently of each other.
* **The theory is NSOP₁** (`Glue`, `NSOPOne`). If a formula $\varphi(x; y)$ has SOP₁, then there are tuples $a$, $c_i$ and $d_i$ such that $\varphi(a; c_i)$ is true for all $i$, the tuples $c_i$ and $d_i$ have the same type over the earlier ones, and $\varphi(x; d_i)$ and $\varphi(x; c_j)$ have no common solution for $i < j$ (`Formalized/Common/SOPOne.lean`). But three structures can be glued such that $\varphi(x; d_1)$ and $\varphi(x; c_2)$ get a common solution.
* **The theory is rosy** (`Stack`, `Copies`, `Rosy`), because the components are not definable. Let $E$ be a definable equivalence relation on tuples. If a local thorn-rank for $E$ is infinite, then one gets tuples $b$ and $b'$ that are not equivalent, although they have the same type over certain points (`Formalized/Common/RosyChain.lean`). Now take many copies of the structure and shift each of them by a small number $s$ against the one before it. A formula sees only finitely many rounded differences, and so it does not see the shift by $s$. Suppose that neighbouring copies of $b$ are equivalent. Then the first copy is also equivalent to the one that is shifted by $h \cdot s$, for every $h$. If this shift is large, then $E$ cannot distinguish it from the case in which the two copies lie in different components. This gives that $b$ and $b'$ are equivalent, a contradiction. So the copies of $b$ are pairwise inequivalent, and this contradicts the $`k`$-inconsistency in the definition of the rank.
* **The theory has weak elimination of imaginaries** (`Imaginaries`, `Formalized/Common/WeakElimination.lean`). Let $E$ be a definable equivalence relation on tuples in a monster model, and let $a$ be a tuple. Let $C$ be the set of the points that are obtained from $a$ by the functions and have only finitely many images under the automorphisms that preserve the class of $a$. By a lemma of P. M. Neumann there is an equivalent tuple $`a_1`$ that has only points of $C$ in common with $a$. Suppose that some tuple with the same type over $C$ as $a$ is not equivalent to $a$. The construction for rosiness gives copies of the model that agree on $`a_1`$, in which the copies of $a$ are pairwise inequivalent. But all of them are equivalent to $`a_1`$. So the class of $a$ is determined by the type of $a$ over $C$, and then finitely many points of $C$ are enough.
* **The theory does not have stable Kim-forking over models** (`OnePoint`, `Stable`, `KimForking`, `Formalized/Common/KimForking.lean`). Let $M$ be a small submodel of a monster model and $p$ an element of $M$. Let $b$ be a point that no function moves and whose components contain no point of $M$. Let $a$ be another point of this kind that lies in the component of $b$ with respect to $p$, at the same position, and in other components than $b$ with respect to all other elements. The type of $a$ over $`M \cup \{b\}`$ Kim-forks over $M$, because the members of a Morley sequence lie in different components with respect to $p$. But a stable formula does not distinguish $a$ from a point $a'$ whose components contain neither $b$ nor a point of $M$, and the type of $a'$ over $`M \cup \{b\}`$ does not Kim-fork over $M$. For if the truth value of the formula depended on the way in which the difference of two positions is rounded, then the formula would not be stable. So the truth value is a locally constant function of the position of $a$ on the line, and therefore it is constant. And if $a$ is very far away from $b$, then it looks like $a'$.
* **Simple theories are NSOP₁ and rosy** (`Formalized/Common/SimpleNSOP1.lean`, `Formalized/Common/RosyExamples.lean`). In both cases one finds a tree for the tree property. The second file also has a complete theory that is not rosy.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The structures | two sorts, one for parameters and one for points | one sort, and every element is both. So the theory is not literally that of the paper |
| NSOP₁ | a criterion of A. Chernikov and N. Ramsey, for an independence relation in a monster model | the definition; a common solution of two formulas is constructed by one gluing |
| Weak elimination of imaginaries | the lemma of P. M. Neumann, and copies of a tuple that are shifted against each other | the same lemma, and the construction that is used for rosiness |
| Rosy | weak elimination of imaginaries; a strict independence relation for $`T^{\mathrm{eq}}`$; a theorem of H. Adler | the local thorn-ranks are bounded directly, for an arbitrary definable equivalence relation. The idea that small shifts add up to a large one is the same |
| Definition of rosy theories | by thorn-forking; only the criterion of Adler is used | the local thorn-ranks of Onshuus |
| Stable Kim-forking | Corollary 1.3 follows from the theorem of Miguel-Gómez; Proposition 7.3 has a direct proof | the direct proof |
| Monster models | used everywhere | used only for imaginary elements and for Kim-forking |

The following parts of the paper are not formalized: the theory is neither superrosy nor pregeometric (Remark 7.4); and Section 8 on hyperimaginaries.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. Parts of other files of TauCeti and PaperLib, among them Neumann's lemma, are copied to `Formalized/Vendor`. The statement file repeats the definitions of quantifier elimination and of saturated structures from TauCeti. The construction of model completions in `Formalized/Common/ModelCompanion.lean` is taken in part from the project [compact-lascar](https://github.com/archernikov/compact-lascar) by A. Chernikov. All of them are under the Apache License 2.0. The file `Formalized/Common/Rounded/Structure.lean` is here because other files load it; the proof does not use it.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper and except for the parts that are taken from compact-lascar, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
