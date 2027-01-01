# A simple theory without stable Kim-forking over models

This folder contains a proof in [Lean 4](https://lean-lang.org/) that the conjecture treated in the following paper is false:

> *A simple theory without stable Kim-forking over models*, version 4 of 31 December 2026, <https://model-theory.github.io/papers/P0058/>.

**The statements in Lean are those of the paper. The proof differs from the one in the paper**, because it uses another simple theory, which the paper only names at the end of its introduction; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the three theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Kim-forking is the notion of forking that is adapted to NSOP₁ theories (I. Kaplan and N. Ramsey, *On Kim-independence*, [arXiv:1702.03894v2](https://arxiv.org/abs/1702.03894v2)). In simple theories, Kim-forking and forking over models are the same. A theory has *stable Kim-forking over models* if every type over a set $B$ that Kim-forks over a model $M \subseteq B$ contains a formula $\varphi(x; b)$ that Kim-forks over $M$ and for which $\varphi(x; y)$, a formula with parameters from $M$, is stable. The property was introduced by Y. Bossut ([arXiv:2510.27347v1](https://arxiv.org/abs/2510.27347v1), Definition 3.2; there Kim-forking is defined by coheirs, which is the same in NSOP₁ theories). The *stable Kim-forking conjecture* says that every NSOP₁ theory has it (A. Miguel-Gómez, *On stable Kim-forking and rosy theories*, J. Symb. Log. (2025), [arXiv:2503.23936v1](https://arxiv.org/abs/2503.23936v1), Conjecture 3.2). It is a part of Question 7.3 of J. Baldwin, J. Freitag and S. Mutchnik, [arXiv:2405.08211v3](https://arxiv.org/abs/2405.08211v3), and it would imply that every rosy NSOP₁ theory is simple (Miguel-Gómez, Corollary 4.7).

The conjecture is false, even for simple theories. J. Freitag and S. Mutchnik, *A counterexample to the stable forking conjecture*, [arXiv:2609.00436v2](https://arxiv.org/abs/2609.00436v2), found a simple theory without stable forking, and the paper derives from their results that this theory is a counterexample here, too.

* **The answer.** Not every NSOP₁ theory has stable Kim-forking over models.
* **A simple theory.** There is a complete simple theory in a countable language such that no monster model of it has stable Kim-forking over models.
* **Failure over every model.** There is a complete simple theory in a countable language with the following property. For every model $M$ there are elements $a$, $a'$ and $b$ of an elementary extension such that the type of $a$ over $`M \cup \{b\}`$ Kim-forks over $M$, the type of $a'$ over $`M \cup \{b\}`$ does not Kim-fork over $M$, and $a$ and $a'$ satisfy the same instances over $`M \cup \{b\}`$ of stable formulas with parameters from $M$.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| the monster model (Section 2.1) | `IsSaturated`, `IsMonster` |
| invariant types, Kim-forking (Section 1) | `GlobalType.IsInvariant`, `GlobalType.IsMorleySequence`, `Formula.KimDivides`, `Formula.KimForks`, `TypeKimForks` |
| Definition 1.1: stable Kim-forking over models | `Formula.IsStableAt`, `HasStableKimForkingIn` |
| simple theories, NSOP₁ theories | `Theory.IsSimple`, `Theory.IsNSOP1` |
| **the negation of Conjecture 1.2** | **`P0058.not_forall_nsop1_hasStableKimForking`** |
| **the last statement of Theorem 1.3**, for some simple theory | **`P0058.exists_simple_not_hasStableKimForking`** |
| **Theorem 1.3 (i) and (ii)**, for a theory in the last paragraph of Section 1 | **`P0058.exists_simple_two_types_over_every_model`** |

As in the paper, everything takes place in a monster model, a $\kappa$-saturated and strongly $\kappa$-homogeneous model. The theorems hold for every uncountable cardinal $\kappa$ and for every such model, so they do not depend on conventions about $\kappa$.

## The proof in Lean

The main file is [`Formalized/P0058.lean`](../Formalized/P0058.lean). Its explanations also name the file `Formalized.P0042`, which belongs to the entry [`P0042`](../P0042); the proof does not use it. The files that it needs are in `Formalized/Common`; those about the theory are in `Formalized/Common/Rounded`.

**The theory** (`Rounded/Basic` to `Rounded/Theory`, `ModelCompanion`, `UniversalClass`). The points of a model are divided into *components*, and in every component they have *positions* on the real line. The language does not contain the positions. For every number $k$ it has relations that give the difference of the positions of two points of one component, rounded to a multiple of $2^{-(k+4)}$ with an error of at most $2^{-(k+5)}$. This is the *colour* of precision $k$ of the two points. The language also has unary functions, and for a point and its image under a function the error may be slightly larger. Because of this, finitely much information about a structure decides whether it can be extended by new points with given properties. The theory is the model completion of the class of all these structures. It is complete and has quantifier elimination, and it is simple (`TreeProperty`, `Rounded/Diagram`, `Rounded/Simple`). Simple theories are NSOP₁ (`SimpleNSOP1`).

**The points** (`InvariantTypes`, `KimForking`, `Monster`, and the main file). Let $M$ be a small submodel of a monster model. Call a point *isolated* over a set if no function moves it and its component contains no point of the set. Let $b$ be isolated over $M$, let $a$ be another point in the component of $b$ that has the same position as $b$ and is not moved by the functions, and let $a'$ be isolated over $`M \cup \{b\}`$.

* **The type of $a$ over $`M \cup \{b\}`$ Kim-forks over $M$.** The type of a point that is isolated over the whole monster model is invariant over $M$, because all isolated points look alike. The members of a Morley sequence of this type lie in different components. So the formula which says that $x$ is in the component of $b$ and that the difference of the two positions is rounded to $0$ Kim-divides over $M$. It is true for $a$.
* **The type of $a'$ over $`M \cup \{b\}`$ does not Kim-fork over $M$.** It is contained in the invariant type just mentioned, and an invariant type contains no formula that Kim-forks.
* **Stable formulas do not distinguish $a$ and $a'$** (`Rounded/OnePoint`, `Rounded/NIP`). Let $\varphi(x; d)$ be a formula with $d$ from $`M \cup \{b\}`$, and let $t$ be a point in the component of $b$ that is not moved by the functions. If the truth value of $\varphi(t; d)$ depended on the colours of $t$ for a fixed position, then one could take many copies of $b$ over $M$ and choose the colours for each copy independently, and $\varphi$ would not be stable. So it depends only on the position of $t$. It is a locally constant function of the position, because a formula sees only finitely many colours. The line is connected, so it is constant. And if $t$ is very far away from $b$, then it looks like $a'$.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The theory | the theory of Freitag and Mutchnik, which comes from modules over a division ring. The last paragraph of Section 1 names the theory in the next column as a further example | the theory above. It is the theory $T'$ in Section 6 of *A simple 1-based theory that does not eliminate hyperimaginaries*, <https://model-theory.github.io/papers/P0041/>, where Theorem 6.1 is the analogue for dividing |
| Supersimple | yes | no (the text after Corollary 6.8 of the paper just named; not formalized here) |
| $a$, $a'$ and $b$ | finite tuples $a$, $a^*$ and $b$ | elements |
| Kim-forking | the same as forking in simple theories, by a theorem of Kaplan and Ramsey; forking is taken from the description of Freitag and Mutchnik | computed from the definition |
| Stable formulas | an unstable formula is obtained from an indiscernible sequence that is extracted with the theorem of Erdős and Rado | the pattern of an unstable formula is constructed directly |

That the theory of Freitag and Mutchnik does not have stable Kim-forking over models is not formalized. The library contains a stronger form of the third theorem, `P0058.exists_points_forall`: for this example it does not matter whether the definition of Kim-dividing asks for some invariant type and some Morley sequence or for all of them.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes, and some lemmas of TauCeti are copied to `Formalized/Vendor`. The statement file repeats the definition of saturated structures from TauCeti. The construction of model completions in `Formalized/Common/ModelCompanion.lean` is taken in part from the project [compact-lascar](https://github.com/archernikov/compact-lascar) by A. Chernikov. All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper and except for the parts that are taken from compact-lascar, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
