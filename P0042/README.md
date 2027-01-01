# A simple theory without dependent dividing

A. Chernikov asked whether every NTP₂ theory has dependent dividing. The answer is no, and it follows from results of others. J. Freitag and S. Mutchnik constructed a simple theory without stable forking (*A counterexample to the stable forking conjecture*, [arXiv:2609.00436v2](https://arxiv.org/abs/2609.00436v2), Theorem 1.3). By a remark of Chernikov, a simple theory has dependent dividing if and only if it has stable forking (*Theories without the tree property of the second kind*, Ann. Pure Appl. Logic 165 (2014), [arXiv:1204.0832v3](https://arxiv.org/abs/1204.0832v3), Section 4.2).

This folder contains a proof of this answer in [Lean 4](https://lean-lang.org/), with another simple theory. It belongs to the note

> *Dependent dividing and stable forking in simple theories*, version 3 of 31 December 2026, <https://model-theory.github.io/notes/N007/>.

The note explains how the answer follows from the two results. It contains a proof of the remark of Chernikov, and it shows directly that dependent dividing fails over every model of the theory of Freitag and Mutchnik.

**The theorems in Lean say that there is a simple theory without dependent dividing. They are not about the theory of Freitag and Mutchnik**, and neither their theorem nor the remark of Chernikov is checked here. The theory in the proof is another one, which the note names at its end. What this means for the statements is explained [below](#how-the-statements-compare-with-the-note), and then [how the proof differs](#where-the-proof-leaves-the-note).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the three theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A theory has *dependent dividing* if, whenever a type over a model $N$ divides over an elementary submodel $M$, the type contains a formula $\varphi(x; c)$ that divides over $M$ and for which $\varphi(x; y)$ does not have the independence property. Chernikov introduced this notion (Definition 4.13), proved that every theory with dependent dividing is NTP₂ (Proposition 4.14), and wrote on page 16: "It is natural to ask if every NTP₂ theory T has dependent dividing."

* **The answer.** Not every complete NTP₂ theory has dependent dividing.
* **A simple theory.** There is a complete simple theory in a countable language that does not have dependent dividing.
* **Failure over every model.** There is a complete simple theory in a countable language with the following property. For every model $M$ there are a model $N \succcurlyeq M$ and elements $a$ and $a'$ of an elementary extension of $N$ such that the type of $a$ over $N$ divides over $M$, the type of $a'$ over $N$ does not divide over $M$, and $a$ and $a'$ satisfy the same formulas $\varphi(x; c)$ with $c$ from $N$ for which $\varphi(x; y)$, a formula with parameters from $M$, does not have the independence property.

### How the statements compare with the note

| In the note | In Lean, in `Challenge.lean` |
|---|---|
| dividing (Section 1) | `Formula.Divides`, `TypeDivides` |
| Definition 1.1: dependent dividing | `P0042.HasDependentDividing` |
| simple theories, NTP₂ theories | `Theory.IsSimple`, `Theory.IsNTP2` |
| NIP formulas, that is, formulas without the independence property | `Theory.HasIndependenceProperty`, `P0042.HasIndependencePropertyOver` |
| **the answer to Question 1.2** | **`P0042.not_forall_ntp2_hasDependentDividing`** |
| the last statement of Theorem 1.3, for some simple theory | **`P0042.exists_simple_not_hasDependentDividing`** |
| (i) and (ii) of Theorem 1.3, for some simple theory and for single elements | **`P0042.exists_simple_two_types_over_every_model`** |

The first theorem is the answer to Question 1.2. Theorem 1.3 of the note is about the theory of Freitag and Mutchnik. The second and the third theorem say that there is a complete simple theory with the same properties, and they do not say which theory it is. So they differ from Theorem 1.3 in three points.

* They do not say that the theory of Freitag and Mutchnik does not have dependent dividing. This is proved in the note, from the results of their preprint, and not in Lean.
* They do not say that there is a supersimple theory without dependent dividing. The theory of Freitag and Mutchnik is supersimple, and the one in the Lean proof is not.
* In the third theorem $a$ and $a'$ are single elements. In Theorem 1.3 they are finite tuples, and $a'$ is called $a^*$. For single elements, the third theorem is Theorem 6.1 of the paper *A simple 1-based theory that does not eliminate hyperimaginaries*, <https://model-theory.github.io/papers/P0041/>, without the statement that the theory is 1-based. The last paragraph of Section 5 of the note refers to it.

Proposition 5.1 of the note, which is the remark of Chernikov, is not formalized, and the three theorems do not use it.

The note works in a monster model of a complete theory. In Lean the tuples lie in some model of the theory, or in an elementary extension of a given model, and the condition that infinitely many formulas are consistent is replaced by the condition that any finitely many of them have a common solution. By compactness this gives the same notions. In the note dividing is defined by indiscernible sequences; in Lean, as in many textbooks, by sequences of tuples with the same type.

## The proof in Lean

The main file is [`Formalized/P0042.lean`](../Formalized/P0042.lean). The files that it needs are in `Formalized/Common`; those about the theory are in `Formalized/Common/Rounded`.

**The theory** (`Rounded/Basic` to `Rounded/Theory`, `ModelCompanion`, `UniversalClass`). The points of a model are divided into *components*, and in every component they have *positions* on the real line. The language does not contain the positions. For every number $k$ it has relations that give the difference of the positions of two points of one component, rounded to a multiple of $2^{-(k+4)}$ with an error of at most $2^{-(k+5)}$. This is the *colour* of precision $k$ of the two points. The language also has unary functions, and for a point and its image under a function the error may be slightly larger. Because of this, finitely much information about a structure decides whether it can be extended by new points with given properties. The theory is the model completion of the class of all these structures. It is complete and has quantifier elimination.

**The theory is simple** (`TreeProperty`, `Rounded/Diagram`, `Rounded/Simple`). If a formula $\varphi(x; y)$ had the tree property, then there would be a sequence of tuples $c_0, c_1, \dots$ such that $\varphi(x; c_0)$ has a solution $a$, but no $k$ of the formulas $\varphi(x; c_i)$ have a common one. By Ramsey's theorem the $c_i$ can be chosen so similar to each other that copies of the points around $a$ can be glued to all of them at the same time. This gives a common solution.

**The two types** (`Formalized/P0042.lean`). Let $M$ be a model. Add points $b_0, b_1, \dots$ in new components, one in each, that are not moved by the functions, and extend the result to a model $N$. Then add a point $a$ to the component of $b_0$, with the same position as $b_0$, and a point $a'$ in a component of its own. No function moves these two points.

* **The first type divides over $M$.** The type of $a$ over $N$ says that $a$ and $b_0$ are in one component and that the difference of their positions is rounded to $0$. All $b_i$ have the same type over $M$, but no point is in the components of $b_0$ and of $b_1$.
* **The second type does not divide over $M$.** If $\varphi(a'; c)$ is true and the tuples $c_0, c_1, \dots$ have the same type as $c$, then a new point in a component of its own satisfies all formulas $\varphi(x; c_i)$.
* **Formulas without the independence property do not distinguish $a$ and $a'$** (`Rounded/OnePoint`, `Rounded/NIP`). Let $c$ be a tuple from $N$, and let $t$ be a point in the component of $b_0$ that is not moved by the functions. If the truth value of $\varphi(t; c)$ depended on the colours of $t$ for a fixed position, then one could take many copies of $N$ over $M$ and choose the colours for each copy independently, and $\varphi$ would have the independence property. So it depends only on the position of $t$. It is a locally constant function of the position, because a formula sees only finitely many colours. The line is connected, so it is constant. And if $t$ is very far away from $b_0$, then it looks like $a'$.

### Where the proof leaves the note

The proof of Theorem 1.3 in the note uses the results of Freitag and Mutchnik. The proof in Lean does not use them, and it is carried out from the definitions.

| | In the note | In Lean |
|---|---|---|
| The theory | the theory of Freitag and Mutchnik, which comes from modules over a division ring. The last paragraph of Section 5 names the theory in the next column as another example | the theory above. It is the theory $T'$ in Section 6 of the paper *A simple 1-based theory that does not eliminate hyperimaginaries*, which is named above |
| Supersimple | yes | no: there are a point and a set $B$ such that the type of the point over $B$ forks over every finite subset of $B$ (`P0042.exists_forall_finite_typeForks`) |
| Dividing | from the description of forking by Freitag and Mutchnik and the basic theorems on forking in simple theories | computed from the definition |
| Formulas without the independence property | they are stable in a simple theory, by a theorem of S. Shelah. A formula that distinguishes the two types orders an indiscernible sequence, which is obtained with the theorem of Erdős and Rado, and so it is not stable. This argument follows J. Baldwin, J. Freitag and S. Mutchnik ([arXiv:2405.08211v3](https://arxiv.org/abs/2405.08211v3), Remark 7.5) | for a formula that distinguishes the two types, the independence property is constructed directly |

Not formalized are the theorem of Freitag and Mutchnik, Theorem 1.3 of the note for their theory, Proposition 5.1 of the note, and that dependent dividing also fails in the countably categorical supersimple example in Section 5 of the note, which is the theory of the paper *A countably categorical supersimple theory without stable forking*, <https://model-theory.github.io/papers/P0110/>.

The compared theorems use all files in `Formalized/` that `Solution.lean` imports.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes, and some lemmas of TauCeti are copied to `Formalized/Vendor`. The construction of model completions in `Formalized/Common/ModelCompanion.lean` is taken in part from the project [compact-lascar](https://github.com/archernikov/compact-lascar) by A. Chernikov. All of them are under the Apache License 2.0.

## How it was made

The note says of itself that AI agents found its proofs and wrote most of the text. The proof in Lean was written by AI agents as well, except for the parts that are taken from compact-lascar, and so were the statement file and this text. Lean has checked the proof. That the statements say what is described here was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
