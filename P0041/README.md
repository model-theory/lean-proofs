# A simple 1-based theory that does not eliminate hyperimaginaries

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.2, of the paper

> *A simple 1-based theory that does not eliminate hyperimaginaries*, version 5 of 31 December 2026, <https://model-theory.github.io/papers/P0041/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the three theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A *hyperimaginary* is the class $a_E$ of a tuple $a$, which may be infinite, modulo an equivalence relation $E$ that is type-definable without parameters. If $a$ is finite and $E$ is definable, then $a_E$ is an *imaginary*. A hyperimaginary is *eliminable* if it is interdefinable with a sequence of imaginaries, that is, if the same automorphisms fix both. A theory *eliminates hyperimaginaries* if all hyperimaginaries in its monster models are eliminable. A simple theory is *1-based* if any two small sets $A$ and $B$ of hyperimaginaries are independent over $\mathrm{bdd}(A) \cap \mathrm{bdd}(B)$, where $\mathrm{bdd}(A)$ consists of the hyperimaginaries that have only a small number of conjugates over $A$.

D. Palacín and F. O. Wagner, *Elimination of hyperimaginaries and stable independence in simple CM-trivial theories*, Notre Dame J. Form. Log. 54 (2013), [arXiv:1006.5526v5](https://arxiv.org/abs/1006.5526v5), Section 1, ask: *Do all simple theories eliminate hyperimaginaries?* They say that this is true for stable theories (A. Pillay and B. Poizat) and for supersimple theories (S. Buechler, A. Pillay and F. O. Wagner), and that it is open even for 1-based simple theories.

* **Theorem 1.2** (`P0041.exists_simple_oneBased_not_eliminable`). There is a complete theory in a countable language that is simple and 1-based and has quantifier elimination. In each of its monster models there is an equivalence relation $E$ on single elements, type-definable without parameters, that has $2^{\aleph_0}$ classes, and for no element $a$ the hyperimaginary $a_E$ is eliminable.
* **The answers to the two questions** (`P0041.not_all_simple_eliminate`, `P0041.not_all_oneBased_eliminate`). Not every simple theory eliminates hyperimaginaries, and not every simple 1-based theory does.

A. Chernikov has also proved this: *A simple theory without elimination of hyperimaginaries*, [arXiv:2612.21280v1](https://arxiv.org/abs/2612.21280v1), 2026. The theory of the paper that is formalized here was found independently, and it is similar. Its introduction compares the two proofs. In Lean, Chernikov has proved that every compact Hausdorff group is the Lascar group of a simple 1-based theory ([compact-lascar](https://github.com/archernikov/compact-lascar)); for the group of the circle, the same answers follow from this by standard facts.

In simple Robinson theories, which are slightly more general than first-order theories, hyperimaginaries need not be eliminable either. This follows from a theorem of E. Hrushovski, by which every compact group is the Lascar group of such a theory ([*Simplicity and the Lascar group*](https://people.maths.ox.ac.uk/hrushovski/Some%20older%20texts/simplicity_and_the_lascar_group.pdf), notes of 1998, Proposition 4.1), and M. Pourmahdian and F. O. Wagner have another example (*A simple positive Robinson theory with LSTP ≠ STP*, 2006). The use of approximate positions, here and in the preprint of Chernikov, goes back to these notes of Hrushovski.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| hyperimaginaries and imaginaries | `Hyperimaginary`, `Hyperimaginary.IsImaginary` |
| the image of a hyperimaginary under an automorphism | `P0041.image` |
| eliminable hyperimaginaries, elimination of hyperimaginaries | `P0041.IsEliminable`, `P0041.EliminatesHyperimaginaries` |
| simple theories | `Theory.IsSimple` |
| the bounded closure, independence, 1-based theories | `P0041.bdd`, `P0041.Independent`, `P0041.IsOneBased` |
| monster models | `IsMonster` |
| **Theorem 1.2** | **`P0041.exists_simple_oneBased_not_eliminable`** |
| **Question 1.1, the answers** | **`P0041.not_all_simple_eliminate`**, **`P0041.not_all_oneBased_eliminate`** |

Independence of sets of hyperimaginaries is defined in Lean by automorphisms and indiscernible sequences. If the set on the left consists of elements, then this is the usual definition of nonforking by formulas; see `P0041.independent_iff_not_forksOver` in [`Solution.lean`](Solution.lean) and its proof in `Formalized/Common/Hyperimaginary/Forking.lean`. The three theorems do not use this file, nor the files `Formalized/Common/Hyperimaginary/Small.lean` and `Formalized/Common/Indiscernible.lean`, which it needs.

## The proof in Lean

The main file is [`Formalized/P0041.lean`](../Formalized/P0041.lean).

**1. The structures** (files in `Formalized/Common/Rounded`). Every element of a structure has a *position* on the circle $\mathbb R/\mathbb Z$. The language does not contain the positions. For every $k$ it has binary relations that give the difference of the positions of two elements, rounded to a multiple of $2^{-(k+4)}$, with an error of at most $2^{-(k+5)}$. It also has unary functions, and a slightly larger error is allowed between an element and its values under these functions (`Formalized/Common/Rounded/Frame.lean`, `Formalized/Common/Rounded/Structure.lean`).

**2. The theory** (`Formalized/Common/Rounded/Theory.lean`). Because of the larger error, finitely much information about a structure decides whether it can be extended by new elements with given properties (`Formalized/Common/Rounded/Extension.lean`). So the class of these structures has a model completion (`Formalized/Common/ModelCompanion.lean`). This is the theory of the theorem. It is complete and has quantifier elimination.

**3. The theory is simple** (`Formalized/Common/Rounded/Simple.lean`). If a formula had the tree property, then there would be a solution $a$ of $\varphi(x; b_0)$ and tuples $b_0, b_1, \dots$ of the same type over a suitable set such that no $k$ of the formulas $\varphi(x; b_l)$ have a common solution. But a copy of $a$ can be glued to $k$ of the tuples $b_l$ at the same time.

**4. The hyperimaginary** (`Formalized/P0041/NotEliminable.lean`). Two elements have the same position if and only if all rounded differences are $0$. So the relation $E$ of having the same position is type-definable, and it has as many classes as the circle has elements. Let $e$ be an imaginary that is fixed by all automorphisms that preserve the positions. Then $e$ has at most $2^{\aleph_0}$ conjugates, hence only finitely many. The group of the circle is divisible, so it has no proper subgroup of finite index, and it follows that all automorphisms fix $e$. But some automorphisms do not fix the class $a_E$. So $a_E$ is not interdefinable with a sequence of imaginaries.

**5. The theory is 1-based** (`Formalized/P0041/Free.lean`, `Formalized/P0041/Constant.lean`, `Formalized/P0041/OneBased.lean`). For small sets $A$ and $B$ of hyperimaginaries there are small sets $S$ and $Q$ of elements that are closed under the functions, such that $S \subseteq \mathrm{bdd}(A)$ and $Q \subseteq \mathrm{bdd}(B)$, and such that $A$ and $B$ are fixed by the automorphisms that preserve the positions and fix $S$ or $Q$, respectively. The set $\mathrm{bdd}(A) \cap \mathrm{bdd}(B)$ is interdefinable with $S \cap Q$ together with the position of one element. After $S$ has been moved, a copy of it can be glued to all members of an indiscernible sequence that begins with a given larger set $B'$, and so the type of $A$ over $B$ does not fork.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Simplicity | it is determined which types divide, and dividing has local character | no formula has the tree property, by a direct proof |
| 1-basedness | with the general theory of nonforking for hyperimaginaries in simple theories | from the definition of forking (step 5) |
| The classes of $E$ are not eliminable | from quantifier elimination | because the group of the circle is divisible (step 4). The preprint of Chernikov uses this, too |

Not formalized here: the consequences for Lascar strong types and canonical bases in Section 5 of the paper, and Section 6 on a similar theory with positions on lines and on small simple theories. That forking and thorn-forking are different in the theory of Section 6 (Theorem 6.10) is proved in the folder [`P0041b`](../P0041b).

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. Parts of other files of TauCeti and PaperLib are copied to `Formalized/Vendor`. The construction of model completions in `Formalized/Common/ModelCompanion.lean` is taken in part from the project [compact-lascar](https://github.com/archernikov/compact-lascar) by A. Chernikov. All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper and except for the parts that are taken from compact-lascar, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
