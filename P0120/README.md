# Simple homogeneous structures are supersimple of finite rank

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the answer to a question of V. Koponen on simple theories with quantifier elimination in a finite relational language. The answer is a part of Theorem 6.2 of the paper

> J. Baldwin, J. Freitag and S. Mutchnik, *Simple homogeneous structures and indiscernible sequence invariants*, 2024, [arXiv:2405.08211v3](https://arxiv.org/abs/2405.08211v3).

**The theorem is due to the authors of this paper.** Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The statement in Lean is that of the paper, without the part that the theory is one-based. The proof uses the same main fact as the one in the paper, that there are only finitely many types of indiscernible sequences, but otherwise it is a different one**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $`T`$ be a complete first-order theory in a finite relational language, that is, in a language with finitely many relation symbols and no others. It has *quantifier elimination* if every formula is equivalent modulo $`T`$ to a formula without quantifiers. A countable structure in such a language is *homogeneous* if every isomorphism between finite substructures extends to an automorphism. This is true if and only if its theory has quantifier elimination.

The theory $`T`$ is *simple* if no formula has the tree property. It is *supersimple* if, moreover, for every finite tuple $`a`$ and every set $`B`$ in a model of $`T`$ the type of $`a`$ over $`B`$ does not fork over some finite subset of $`B`$. The *SU-rank* of a type measures how long a chain of forking extensions can be: it is at least $`n + 1`$ if the type has a forking extension of rank at least $`n`$.

V. Koponen, *Binary simple homogeneous structures are supersimple with finite rank* ([Proc. Amer. Math. Soc. 144 (2016)](https://doi.org/10.1090/proc/12828), [arXiv:1406.7615v2](https://arxiv.org/abs/1406.7615v2)), proves that the theory of an infinite homogeneous structure is supersimple of finite SU-rank if it is simple and if all relation symbols are unary or binary. The paper asks on page 3 whether the condition on the relation symbols is necessary: if $`T`$ is the simple theory of an infinite structure in a finite relational language and has quantifier elimination, must it be supersimple of finite SU-rank? That $`T`$ is supersimple is Conjecture 2.0.9 of A. Aranda López, [*Omega-categorical simple theories*](https://etheses.whiterose.ac.uk/id/eprint/7838/), thesis, University of Leeds (2013). For stable theories the answer is yes, by a theorem of G. Cherlin and A. H. Lachlan, *Stable finitely homogeneous structures* ([Trans. Amer. Math. Soc. 296 (1986)](https://doi.org/10.1090/s0002-9947-1986-0846608-8)). Section 1.2 of the paper of Baldwin, Freitag and Mutchnik names other special cases that were known.

* **The answer is yes.** If $`T`$ is simple and has quantifier elimination in a finite relational language, then $`T`$ is supersimple of finite SU-rank.
* **One bound for all types.** There is a number $`k`$ such that the type of every $`m`$-tuple over every set in a model of $`T`$ has SU-rank at most $`mk`$.
* **Homogeneous structures.** If the theory of a homogeneous structure in a finite relational language is simple, then it is supersimple of finite SU-rank. Here the structure may also be uncountable.
* **Infinitely many types of indiscernible sequences.** Let $`T`$ now be a complete, countably categorical and simple theory in any countable language. If $`T`$ is not supersimple of finite SU-rank, then there are indiscernible sequences $`I_0, I_1, I_2, \dots`$ of elements of a model of $`T`$ that all begin with the same element and that have pairwise different types. In the paper this is Theorem 6.3, for theories that are not supersimple, and with finite tuples in the place of elements. For supersimple theories it is the argument of footnote 15 there. Theorem A.1 of the paper does without countable categoricity; this is not formalized.

| In the sources | In Lean, in `Challenge.lean` |
|---|---|
| Dividing and forking (E. Casanovas, *Stable and simple theories*, lecture notes, 2007, Definitions 3.6 and 4.3) | `Formula.Divides`, `Formula.Forks`, `TypeForks` |
| Simple theories (K. Tent and M. Ziegler, *A course in model theory*, Definition 7.2.1) | `Formula.HasTreePropertyIn`, `Theory.IsSimple` |
| Supersimple theories and the SU-rank (Casanovas, Definitions 13.1 and 13.5) | `Theory.IsSupersimple`, `SURankGE`, `Theory.HasFiniteSURank` |
| **Theorem 6.2 of Baldwin, Freitag and Mutchnik**, without the part that $`T`$ is one-based | **`P0120.supersimple_of_finite_rank`**, `P0120.exists_bound_suRank` |
| The same for homogeneous structures | `P0120.supersimple_of_homogeneous` |
| **Theorem 6.3 of Baldwin, Freitag and Mutchnik**, and footnote 15 | **`P0120.exists_indiscernible_sequences`** |

Theorem 6.2 says moreover that $`T`$ is one-based. This is not formalized. For this part the paper uses theorems of several authors, among them those of V. Koponen on countably categorical supersimple theories, of I. Tomašić and F. O. Wagner on the group configuration in simple theories, and of D. Macpherson on groups that are interpretable in such structures.

## The proof in Lean

The main file is [`Formalized/P0120.lean`](../Formalized/P0120.lean); the names below are files in `Formalized/P0120`. Let $`\mathcal U`$ be a monster model of $`T`$. *Independent* means that the type does not fork. In a simple theory this relation is symmetric and transitive.

* **Finitely many sequences** (`AtomicTypes`). By quantifier elimination the type of a family of elements is determined by the equations and the relations between its members. Let $`K \ge 2`$ be such that no relation symbol has more than $`K`$ places. Then the type of an indiscernible sequence of $`k`$-tuples is determined by its first $`K`$ terms. So for every $`k`$ there are only finitely many types of indiscernible sequences of $`k`$-tuples. This is Lemma 6.6 of the paper. In particular, there are only finitely many types of $`k`$-tuples.
* **Small bases** (`Bases`). There is a number $`m`$ such that for every element $`a`$ and every nonempty finite set $`B`$ there is an $`m`$-tuple $`c`$ with two properties: $`a`$ is independent from $`B`$ over $`c`$, and $`a`$ is independent from $`c`$ over $`B`$. For the proof take a Morley sequence over $`B`$ that begins with $`a`$, and continue it to the left by a sequence $`I`$. Then $`a`$ is independent from $`I`$ over $`B`$ and from $`B`$ over $`I`$. Suppose that for every $`m`$ there is a counterexample $`(a_m, B_m)`$, with the sequence $`I_m`$. Infinitely many of the sequences $`I_m, a_m`$ have the same type. Let $`l`$ and $`m`$ be two of their numbers such that $`m`$ is at least the number of elements of $`B_l`$. An automorphism moves $`I_l, a_l`$ to $`I_m, a_m`$. The image of $`B_l`$ can be moved over $`I_m, a_m`$, so that it becomes independent from $`B_m`$ over $`I_m, a_m`$. A tuple $`c`$ of length $`m`$ that lists its elements has the two properties for $`a_m`$ and $`B_m`$, a contradiction.
* **Finitely many formulas** (`RankBound`). Since there are only finitely many types of triples $`(a, e, c)`$, where $`a`$ is an element and $`e`$ and $`c`$ are $`m`$-tuples, there are finitely many formulas $`\varphi_i(x; y, z)`$ and a number $`K`$ with the following property. If $`a`$ is not independent from $`c`$ over $`e`$, then one of the formulas $`\varphi_i(x; e, c)`$ is true of $`a`$, and it divides over $`e`$ with the number $`K`$.
* **The SU-rank and the local rank** (`RankBound`). The *local rank* of a set of elements with respect to these formulas and to $`K`$ is at least $`n + 1`$ if there are a formula $`\varphi_i`$ and infinitely many parameters $`d_j`$ such that no element satisfies $`K`$ of the formulas $`\varphi_i(x; d_j)`$, but each of these formulas defines a subset of the set that has rank at least $`n`$. In a simple theory it is finite. If the type of $`a`$ over a nonempty finite set $`B`$ has SU-rank at least $`n`$, then the local rank of this type is at least $`n`$, too. This is proved by induction on $`n`$. Suppose that the SU-rank is at least $`n + 1`$, and take $`e`$ for $`a`$ and $`B`$ as above. The type of $`a`$ over $`e`$ has the same rank, so there is a finite set $`D`$ that contains $`e`$ such that the type of $`a`$ over $`D`$ forks over $`e`$ and has rank at least $`n`$. Take $`c`$ for $`a`$ and $`D`$ as above. Then $`a`$ is not independent from $`c`$ over $`e`$, and the type of $`a`$ over $`(e, c)`$ has rank at least $`n`$. We may move $`c`$ over $`(a, e)`$, so that it becomes independent from $`B`$ over $`(a, e)`$. Then the rank of the type of $`a`$ over $`(e, c)`$ and $`B`$ is at least $`n`$, too, and the formula $`\varphi_i(x; e, c)`$ divides also over $`e`$ and $`B`$ with the number $`K`$. By the induction hypothesis this gives the local rank $`n + 1`$.
* **The bound** (`RankBound`, `FiniteRank`). So the SU-ranks of all elements are bounded by one number. By the inequality of Lascar there is a bound $`mk`$ for $`m`$-tuples, and a simple theory of finite SU-rank is supersimple.
* **Homogeneous structures** (`Homogeneous`). The theory of a homogeneous structure in a finite relational language has quantifier elimination.
* **Infinitely many types of sequences** (`Sequences`). If the indiscernible sequences of elements of $`\mathcal U`$ had only finitely many types, then the proof above would apply to $`T`$, because by the theorem of Ryll-Nardzewski there are only finitely many types of tuples of every length. So there are infinitely many types of these sequences, and infinitely many of them begin with elements of the same type. Automorphisms move all these elements to the same one.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The cases | First it is shown that $`T`$ is supersimple, and then that its rank is finite | One argument gives both |
| Theories that are not supersimple | There is a type over a set $`B`$ whose rank is an ordinal number, although its restrictions to the finite subsets of $`B`$ do not have a rank (Lemma 6.4, with a chain of sets of any ordinal length). If there were only finitely many types of sequences, then one finite tuple $`c`$ could be used for all finite subsets of $`B`$, by compactness, and this would give a contradiction (Theorem 6.3) | No ordinal numbers and no chains. The SU-rank is compared with a local rank, for natural numbers $`n`$ only |
| Supersimple theories of infinite rank | The invariant $`F_{Mb}`$ of types (Corollary 3.2.20), or sequences in types of every finite rank (footnote 15) | Not a separate case |
| The number $`m`$ | Types and sequences that are $`n`$-resolvable (Definition 3.2.14 and Proposition 3.2.16) | The small bases above. The idea is the same |
| Countable categoricity | is used to write conditions on the rank and on independence as formulas | is used to find finitely many formulas $`\varphi_i`$ that witness all dependences between elements and $`m`$-tuples |

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers), among other things for monster models, for quantifier elimination, and for the theorems of Erdős and Rado and of Ryll-Nardzewski. The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. Parts of other files of TauCeti and PaperLib are copied to `Formalized/Vendor`. All of them are under the Apache License 2.0. The files on simple theories in `Formalized/Common` were written for other entries of this repository.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the sources say was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
