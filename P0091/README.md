# Simplicity and order properties in NTP₂ theories

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the two main theorems, 1.2 and 1.3, of Proposition 7.1, of Corollaries 4.5 and 7.2, and of Theorem A.1 of the paper

> *Simplicity and the strict order property in NTP₂ theories*, contributed by Yawara Ishida and Kota Takeuchi, hexagon:2612.12983v2, <https://hexagonmath.org/2612.12983v2>. The same text is version 5 of 1 January 2027 at <https://model-theory.github.io/papers/P0091/>.

**A. Chernikov, who had asked the two questions that the paper answers, has also proved Theorems 1.2 and 1.3**, with proofs in Lean, and more; see [below](#other-proofs-in-lean).

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**: the example for Theorem 1.2 is a variant of the one there, and the main direction of Theorem 1.3 has another, shorter proof. Proposition 7.1 also has a shorter proof. The places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the seven theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A first-order theory is *simple* if no formula has the tree property. It is *NTP₂* if no formula has the tree property of the second kind, and *NSOP* if no formula has the strict order property. Simple theories are NSOP and NTP₂. The question is whether the converse holds.

S. Shelah also defined weaker order properties (*Toward classifying unstable theories*, Ann. Pure Appl. Logic 80 (1996), Section 2). For n ≥ 3 a theory has the *strong order property* SOPₙ if there is a formula φ(x; y) with an infinite chain, that is, tuples $`a_0, a_1, \dots`$ such that $`\varphi(a_i; a_j)`$ is true for all $i < j$, but without a closed walk of length n: there are no tuples $`c_0, \dots, c_{n-1}`$, equal or not, such that $`\varphi(c_0; c_1), \dots, \varphi(c_{n-2}; c_{n-1})`$ and $`\varphi(c_{n-1}; c_0)`$ are true. A theory is NSOPₙ if it does not have SOPₙ. The strict order property implies SOPₙ for all n ≥ 3, SOPₙ₊₁ implies SOPₙ, and simple theories do not have SOP₃. So

> simple ⊆ NSOP₃ ⊆ NSOP₄ ⊆ … ⊆ NSOP.

A. Chernikov asked whether the classes NSOPₙ are different for NTP₂ theories (*Theories without the tree property of the second kind*, Ann. Pure Appl. Logic 165 (2014), [arXiv:1204.0832v3](https://arxiv.org/abs/1204.0832v3), Problem 3.16), and also the question above, in a blog post of 2013 ([*On the SOPₙ hierarchy inside NTP₂*](https://ffbandf.wordpress.com/2013/04/14/on-the-sopn-hierarchy-inside-ntp2/)) and in a talk in 2015. An example for it that Shelah suggests in *Classification theory*, Exercise III.7.12, does not seem to work, as Chernikov remarks after Problem 3.16. S. Mutchnik, *Conant-independence and generalized free amalgamation*, [arXiv:2210.07527v6](https://arxiv.org/abs/2210.07527v6), Problem 1.2, asks whether all these inclusions are strict for NTP₂ theories.

* **Theorem 1.2.** There is a complete theory in a countable language that is NSOP and NTP₂, but not simple. It has quantifier elimination. By Proposition 4.1 it also has SOPₙ for every n ≥ 3.
* **Theorem 1.3.** Let $T$ be a complete NTP₂ theory, and let n ≥ 3. Then $T$ is simple if and only if it is NSOPₙ.

So for NTP₂ theories all properties SOPₙ with n ≥ 3 are equivalent to each other, and they are strictly weaker than the strict order property.

* **Corollary 4.5.** There is a complete theory in the language with a single binary relation symbol that is NSOP and NTP₂, but not simple.
* **Corollary 7.2.** There is a complete theory in a countable language that is NSOP and NPM⁽²⁾ and has SOP₃. M. Bailetti, *Toward a new dichotomy in NSOP theories*, [arXiv:2611.36324v1](https://arxiv.org/abs/2611.36324v1), Question 1.1, asked whether every theory that is NSOP and NPM⁽²⁾ is NSOP₃. So the answer is no.
* **Proposition 7.1.** In the theory for Theorem 1.2 (in Lean the variant that is described [below](#where-the-proof-leaves-the-paper)), the formula that shows SOPₙ has to depend on n: for every formula φ(x; y; z) in which x and y have the same length there is a number $`n_0`$ such that the following holds for every tuple c in a model of the theory. If φ(x; y; c) has an infinite chain, then it has closed walks of all lengths $`n \ge n_0`$.
* **Theorem A.1** (A. Chernikov). NTP₂ theories are *resilient* (I. Ben Yaacov and A. Chernikov, *An independence theorem for NTP₂ theories*, [arXiv:1207.0289v2](https://arxiv.org/abs/1207.0289v2), Definition 4.8): let $`(e_i)_{i\in\mathbb{Z}}`$ be an indiscernible sequence, and let $`(f_j)_{j\in\mathbb{N}}`$ be a sequence with $`f_0 = e_0`$ that is indiscernible over all $`e_i`$ with $`i \ne 0`$. If the set of all formulas $`\varphi(x; e_i)`$ is consistent, then so is the set of all formulas $`\varphi(x; f_j)`$. This is used for Theorem 1.3.

For n = 3, Theorem 1.3 follows from two known results: an NTP₂ theory that is not simple has a property of trees that is called SOP₂ (Shelah, *Classification theory*, Theorem III.7.11), and SOP₂ implies SOP₃ (A. Chernikov, *SOP₂ = SOP₃*, [arXiv:2608.13291v1](https://arxiv.org/abs/2608.13291v1), Theorem 3.2). The proof here treats all n in the same way and does not use them.

There were also partial results. G. Conant proved that NTP₂ implies simplicity for the theories of certain homogeneous metric spaces (*Neostability in countable homogeneous metric spaces*, [arXiv:1504.02427v4](https://arxiv.org/abs/1504.02427v4), Theorem 6.10), and Mutchnik for theories with an independence relation of a certain kind (*Conant-independence and generalized free amalgamation*, Corollary 3.26). For all n, Mutchnik proved that the classes NSOPₙ with n ≥ 3 are equal for NTP₂ theories if a hypothesis on finite directed graphs is true (*Some applications of the real strict order property hierarchy*, [arXiv:2606.28740v2](https://arxiv.org/abs/2606.28740v2), Theorem 4.4), and Bailetti proved the same for NPM⁽²⁾ theories (*Toward a new dichotomy in NSOP theories*, Theorem 6.3).

Theorem A.1 is due to Chernikov, and so are other proofs of Theorems 1.2 and 1.3 and of Corollaries 4.5 and 7.2; see [below](#other-proofs-in-lean). We do not claim that the results of this entry are new.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Definition 1.4: the tree property, TP₂, SOP, SOPₙ | `Formula.HasTreePropertyIn`, `Formula.HasTreePropertyTwoIn`, `Formula.HasStrictOrderPropertyIn`, `Formula.HasStrongOrderPropertyIn` |
| simple, NTP₂ and NSOP theories, and theories with SOPₙ | `Theory.IsSimple`, `Theory.IsNTP2`, `Theory.IsNSOP`, `Theory.HasStrongOrderProperty` |
| the properties PM⁽²⁾ and NPM⁽²⁾ (Section 7.2) | `Formula.RealizesGraphIn`, `Theory.HasPM2`, `Theory.IsNPM2` |
| indiscernible sequences | `IsIndiscernibleSeq` |
| **Theorem 1.2**, with SOPₙ from Proposition 4.1 | **`P0091.exists_nsop_ntp2_not_simple`** |
| **Theorem 1.3** | **`P0091.ntp2_simple_iff_nsopn`** |
| the properties SOPₙ with n ≥ 3 are equivalent for NTP₂ theories | **`P0091.ntp2_sopm_iff_sopn`** |
| **Corollary 4.5** | **`P0091.exists_nsop_ntp2_not_simple_binary`** |
| **Corollary 7.2** | **`P0091.exists_nsop_npm2_not_nsop3`** |
| **Theorem 1.2 with Proposition 7.1** | **`P0091.exists_nsop_ntp2_closed_walks`** |
| **Theorem A.1** | **`P0091.ntp2_resilient`** |

The paper defines these properties in a monster model of a complete theory. In Lean the tuples lie in some model of the theory, and the condition that infinitely many formulas are consistent is replaced by the condition that any finitely many of them have a common solution. By compactness this is the same.

Not part of this entry are the lemmas of Sections 5 and 6, by which the paper proves Theorem 1.3, and the remarks in Section 7 that have no number. The library contains some of those on Question 7.3, for example this one: if in a theory every formula with an infinite chain has a closed walk of some length, then every such formula has closed walks of all sufficiently large lengths (`FirstOrder.Language.Theory.exists_forall_hasClosedWalk` in `Formalized/P0091/Questions.lean`).

## The proof in Lean

### Theorem 1.2: the example

The main file is [`Formalized/P0091.lean`](../Formalized/P0091.lean); the names below are files in `Formalized/P0091`. Every model $M$ of the theory carries a *random order*, a finitely additive probability measure on the set of all linear orders of $M$ (`FinProb`, `RandomOrder`, `Transport`). The language does not contain the measure, but only approximations to it: for every $k$ it has relations that give the probability that a tuple is increasing, with an error of at most $2^{-(k+5)}$. It also has unary functions, and for tuples that consist of a point and of the values of these functions at this point a slightly larger error is allowed (`Labels`, `Frame`). Because of this, finitely much information about a structure decides whether it can be extended by a new point with given properties (`AddPoint`, `OnePoint`, `Extension`). The theory is the model completion of the class of all these structures (`Ultraproduct`, `Structure`, `Formula`, `Theory`).

* **The theory is not simple, and it has SOPₙ** (`TreeProperty`). Consider the relation "$`x < y`$ has a probability close to $1$", where the meaning of "close" depends on $n$. It has infinite chains, but no cycles of length $n$, because $a_0 < a_1$, $a_1 < a_2$, …, $a_{n-1} < a_0$ cannot hold at the same time in a linear order.
* **The theory is NSOP** (`Interpolation`, `NSOP`). Let $\varphi(M; a_0) \subset \varphi(M; a_1) \subset \dots$ be a strictly increasing sequence, and let $b$ be a tuple that belongs to these sets only from some place on. Interpolate between the distribution of the order on $b$ and two of the tuples before this place, and the distribution on $b$ and two of the tuples after it. Somewhere in between, the distribution is compatible with both truth values of $\varphi(b; a_0)$. This gives a tuple in $\varphi(M; a_0)$ that does not belong to $\varphi(M; a_1)$.
* **The theory is NTP₂** (`Signs`, `NTP2`). A tuple can be inserted into a linear order of $m$ elements only in a number of ways that is bounded by a polynomial in $m$. If the distribution of the order on $b$ and an array of tuples $c_{ij}$ depended on the column $j$, then $b$ would have to follow all $2^m$ choices of columns in $m$ rows to some extent. This is impossible for large $m$. So the distribution does not depend on $j$, and some tuple satisfies all formulas in one row.
* **Closed walks of all large lengths** (`Blocks`, `LongWalks`, `Questions`). Let $`a_0, a_1, \dots`$ be an infinite chain for $`\varphi(x; y)`$; we may assume that it is an indiscernible sequence. Let $`\psi(x; y)`$ say that there are walks with two and with three edges from $x$ to $y$. Then $`\psi(a_0; a_3)`$ is true, because we can go through $`a_1`$ and $`a_2`$. Now we put $r + 1$ members of the chain on a circle, and we take the average of the random orders of the $r + 1$ rotations. Two neighbours on the circle have almost the same distribution as an increasing pair of members of the chain. So, up to the precision that $`\psi`$ sees, the labels of the neighbours are also allowed for the pair $`(a_0, a_3)`$ in the old order, and if we give them to this pair, then $`\psi(a_0; a_3)`$ is still true, because the labels of the pairs $`(a_0, a_1)`$, $`(a_1, a_2)`$, $`(a_1, a_3)`$ and $`(a_2, a_3)`$ do not change. Hence $`\psi`$ is true for neighbours on the circle, and we can go around the circle such that every step from one point to the next one takes two or three edges. This gives closed walks of all lengths from $2(r + 1)$ to $3(r + 1)$.
* **Corollaries.** The example with one binary relation is a reduct of this theory (`Formalized/P0091.lean`). A formula with the property PM⁽²⁾ has TP₂, so NTP₂ theories are NPM⁽²⁾ (`Bailetti`).

### Theorem 1.3: simple and NSOPₙ

The main file is [`Formalized/P0091/Hierarchy.lean`](../Formalized/P0091/Hierarchy.lean). That a theory with SOPₙ is not simple is shown with nested intervals of rational numbers (`SimpleNSOPn`). Now let $T$ be NTP₂ and not simple, and suppose that $T$ does not have SOPₙ. We work in a monster model.

1. **A sequence that is cut into two parts** (`Climb`). Some formula $`\varphi(x;y)`$ has the tree property. We climb the tree and choose parameters and solutions together. This gives an indiscernible sequence $`(e_q)_{q\in\mathbb{Q}}`$ and a tuple $b$ such that $`\varphi(x;b)`$ $`k`$-divides over the part with $q < 0$, but $`\varphi(e_q;b)`$ is true for all $q > 0$. "Divides" is written as a condition on the formulas that are true for $b$ and the sequence (`Thick`).
2. **Blocks** (`Copies`). A block is a sequence of tuples that is indexed by $`\mathbb{Q}`$. We consider lists of blocks that look like consecutive parts of the sequence $`(e_q)`$. Some blocks of the list are called negative, and $`\varphi(x;b)`$ divides over the union of all negative blocks. There is room at the end of the list: a further negative block $O$ and, after it, a block $O'$ whose tuples all satisfy $`\varphi(x;b)`$.
3. **Walks** (`ClosedWalks`, `States`). There is an arrow from a block $Y$ to a block $Y'$ if $Y, Y'$ can be put between $O$ and $O'$. We cut $O$ into $O_1, I$ and $O'$ into $I', O_1'$. The pieces of $I$ form an infinite chain for the type of the pair $(I, I')$ over the other blocks. Since $T$ does not have SOPₙ, there is a closed walk of length $n$ for this type, and we may assume that it begins with $I, I'$. So there is a walk with $n - 1$ arrows from the block $I'$, whose tuples satisfy $`\varphi(x;b)`$, back to $I$. And $`\varphi(x;b)`$ divides over the union of the negative blocks, $O_1$ and $I$, because $I$ is a part of $O$.
4. **No walks** (`Alternation`). We show by induction on $i$ that some list has no such walk with $i$ arrows. For $i = 0$ this is clear. Suppose that a list has no walk with $i$ arrows, but that every list has one with $i + 1$ arrows. We begin with the first list. From its walk with $i + 1$ arrows we take the block $O$ and the last block but one, $Y$, and we put them at the end of the list, $O$ as a negative block. The last block of the walk shows that there is room at the end of the new list. We repeat this many times and obtain blocks $O_0, Y_0, O_1, Y_1, \dots$. Then $`\varphi(x;b)`$ divides over the union of all $`O_j`$ and the old negative blocks, but for no $j$ over the union of $`O_j`$, $`Y_j`$ and the old negative blocks, because the first list has no walk with $i$ arrows. By compactness one formula is the reason for this for all $j$. By a theorem of I. Kaplan and P. Simon (*Some NIP-like phenomena in NTP₂*, [arXiv:1707.05087v2](https://arxiv.org/abs/1707.05087v2), Theorem 4.4 and Corollary 4.7) this cannot happen arbitrarily often in an NTP₂ theory. So there is also a list without a walk with $i + 1$ arrows. For $n - 1$ arrows this contradicts step 3.

The theorem of Kaplan and Simon is proved in a finite form in `Formalized/Common/SetsPattern.lean`. It needs Theorem A.1, that NTP₂ theories are resilient. This theorem of A. Chernikov has a [proof in Lean](https://github.com/archernikov/ntp2-resilience); `Formalized/Vendor/NTP2Resilience` contains a copy of the part that is needed here.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Random orders | compatible distributions on the orders of the finite subsets | one finitely additive probability measure on the linear orders of the model |
| What the language approximates | the distribution on all $m!$ orders of an $`m`$-tuple | the probability that the tuple is increasing. The approximations for all permutations of the tuple contain the information about the other orders. So the theory is not literally that of the paper |
| Room for small changes | for every finite set of conditions on tuples that consist of a point and of values of the functions at it, all errors can be made smaller at the same time | the same for every point and every number $N$, for the first $N + 1$ functions and precisions |
| Extension by a point | the functions of the finite structure are changed first | the functions are chosen together with the new point |
| NSOP | three members of a chain for a definable strict partial order; the interval $[0, 1]$ is connected | four members of an increasing sequence of definable sets and a tuple that belongs to the last two; finitely many points of the interval are enough |
| NTP₂ | one of uncountably many rows of an array is suitable | all rows have the same type over the solution, and so the first row is suitable |
| Theorem 1.3, blocks | infinite parts of an indiscernible sequence in a language with Skolem functions | infinite parts of an indiscernible sequence of finite tuples |
| Theorem 1.3, way back | the types of the single blocks over $b$ are compared. For this one has to know which types can alternate arbitrarily often (Lemmas 5.4 and 5.5), and the proof uses two more theorems on forking over models (Fact 6.1(iii) and (iv)) | only the union of all negative blocks is considered. This is enough, because the closed walk returns to a part of the block with which it began |
| Proposition 7.1 | the closed walk goes through the points of the circle. The labels of neighbours are copied from an increasing pair, and then their errors can be too large by $`1/n`$. So arrows between neighbours are added, which allow for larger errors | from every point of the circle to the next one there are walks with two and with three edges through other points. No arrows are added |
| Theorem 1.3, theories | complete | the theorem in the library is for all theories; the one in `Challenge.lean` is for complete theories, as in the paper |

We claim nothing about the novelty of the arguments that are not in the paper.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. The definition of indiscernible sequences in `Challenge.lean` is that of PaperLib. Parts of other files of TauCeti and PaperLib are copied to `Formalized/Vendor`.

Two projects of A. Chernikov are used as well. The construction of model completions in `Formalized/Common/ModelCompanion.lean` is taken in part from [compact-lascar](https://github.com/archernikov/compact-lascar), and `Formalized/Vendor/NTP2Resilience` contains the part of [ntp2-resilience](https://github.com/archernikov/ntp2-resilience) with the proof that NTP₂ theories are resilient. All of these libraries and projects are under the Apache License 2.0.

## Other proofs in Lean

The project [ntp2-sop-hierarchy](https://github.com/archernikov/ntp2-sop-hierarchy/tree/695ac1daad69e58f8d1bf3cc3b64909806a2831d) of A. Chernikov contains proofs of both main theorems, and it goes further than this entry.

* **Theorem 1.2.** The two proofs have the same main ideas: linear orders are chosen at random, the language sees only approximations to their distribution, and unary functions mark where larger errors are allowed. The example there is the complete theory of a countable oriented graph. So it gives Corollary 4.5, too, and it also answers the question of Bailetti. This theory has explicit axioms and is decidable.
* **Theorem 1.3.** Chernikov proves more: an NTP₂ theory is not simple if and only if the instances of some countable partial type in a single variable define strictly increasing chains of sets of every order type. Finitely many formulas that approximate this type give SOPₙ for a given n. The theorem is proved there for all n ≥ 1, where SOP₁ and SOP₂ are defined by binary trees, and also for theories that are not complete. The proofs have an idea in common: NTP₂ bounds how often two kinds of blocks can alternate.
* **Strong theories.** If a theory is NSOP and NTP₂, but not simple, then it has a pattern like that of TP₂ in which the formula may change from row to row, already for a single variable. So every *strong* theory that is NSOP is simple.

The proof here does not use this project. But it uses that NTP₂ theories are resilient, and Chernikov's proof of this comes from the same manuscript as the proof of Theorem 1.3 there. So it uses a part of the same work.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. (The parts that are taken from other projects are named above. The files that are copied from ntp2-resilience were also written by an AI agent, according to the metadata of that project.) Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
