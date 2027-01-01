# Existence for Kim-forking in NSOP₁ theories

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 3.2, of the paper

> B. Kim, J. Kim and H. Lee, *Existence in NSOP₁ theories*, [J. Symb. Log. (2025)](https://doi.org/10.1017/jsl.2025.10154), [arXiv:2405.13741v2](https://arxiv.org/abs/2405.13741v2).

**The theorem is due to B. Kim, J. Kim and H. Lee.** Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The statements in Lean are those of the paper. The proof is another one**: it uses rows of tuples and the pigeonhole principle instead of trees of tuples. It is described [below](#the-proof-in-lean), with a [comparison](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the two theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Everything takes place in a monster model $`\mathbb{M}`$ of an NSOP₁ theory. Let $`A`$ be a small set. A *Morley sequence* over $`A`$ is a sequence $`c_0, c_1, \dots`$ of tuples that is indiscernible over $`A`$ and such that the type of $`c_i`$ over $`A`$ and $`c_0, \dots, c_{i-1}`$ does not fork over $`A`$, for every $`i`$.

* A formula $`\varphi(x; b)`$ *Kim-divides* over $`A`$ if there is a Morley sequence over $`A`$ with $`c_0 = b`$ such that the formulas $`\varphi(x; c_i)`$ have no common solution.
* A formula *Kim-forks* over $`A`$ if it implies a disjunction of finitely many formulas that Kim-divide over $`A`$.
* A type Kim-forks over $`A`$ if it contains a formula that Kim-forks over $`A`$.

If "Morley sequence" is replaced by "indiscernible sequence", these are the definitions of dividing and forking. Kim-forking comes from I. Kaplan and N. Ramsey, *On Kim-independence* ([J. Eur. Math. Soc. 22 (2020)](https://doi.org/10.4171/JEMS/948), [arXiv:1702.03894v2](https://arxiv.org/abs/1702.03894v2)), who study it over models. J. Dobrowolski, B. Kim and N. Ramsey, *Independence over arbitrary sets in NSOP₁ theories* ([Ann. Pure Appl. Logic 173 (2022)](https://doi.org/10.1016/j.apal.2021.103058), [arXiv:1909.08368v1](https://arxiv.org/abs/1909.08368v1)), study it over arbitrary sets in NSOP₁ theories that satisfy the *existence axiom*: no complete type over a set $`A`$ forks over $`A`$. They ask whether all NSOP₁ theories satisfy this axiom (Question 6.6). The answer is no, by a theorem of S. Mutchnik, *An NSOP₁ theory without the existence axiom* ([arXiv:2407.13082v1](https://arxiv.org/abs/2407.13082v1), Theorem 1.5). The question for Kim-forking is:

> Is it true in every NSOP₁ theory that no complete type over a set $`A`$ Kim-forks over $`A`$?

The answer is yes.

* **The theorem of Kim, Kim and Lee.** In an NSOP₁ theory no complete type over a set $`A`$ Kim-forks over $`A`$.
* **Morley sequences for Kim-forking.** Let $`A`$ be a set in an NSOP₁ theory. Every complete type over $`A`$ contains a sequence $`c_0, c_1, \dots`$ that is indiscernible over $`A`$ and such that the type of $`c_i`$ over $`A`$ and $`c_0, \dots, c_{i-1}`$ does not Kim-fork over $`A`$, for every $`i`$.

The set $`A`$ is arbitrary, and the theory need not satisfy the existence axiom. If it does, then the first statement is trivial, because a formula that Kim-forks also forks.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Section 1: the monster model, types over sets | `P0063.IsMonster`, `P0063.SameTypeOver` |
| Definition 1.1: dividing, forking, Morley sequences | `P0063.IsIndiscernible`, `P0063.Divides`, `P0063.Forks`, `P0063.TypeForks`, `P0063.IsMorleySequence` |
| Definition 1.4: Kim-dividing, Kim-forking, Morley sequences for Kim-forking | `P0063.KimDivides`, `P0063.KimForks`, `P0063.TypeKimForks`, `P0063.IsKimMorleySequence` |
| Definition 1.6: NSOP₁ theories | `P0063.IsNSOP1` |
| **Theorem 3.2, "Kim-forking satisfies existence"** | **`P0063.not_typeKimForks`** |
| **Theorem 3.2, "equivalently"** | **`P0063.exists_isKimMorleySequence`** |

A type over $`A`$ is given by a tuple that realizes it. In `Challenge.lean` the tuples are finite. In [`Formalized/P0063.lean`](../Formalized/P0063.lean) both theorems are proved for infinite tuples as well.

## The proof in Lean

The files are in [`Formalized/P0063`](../Formalized/P0063). The theory of Kim-independence over models, without the existence axiom, is in [`Formalized/Common/NSOP1`](../Formalized/Common/NSOP1).

Suppose that the type of $`a`$ over $`A`$ implies $`\varphi_1(x; b_1) \vee \dots \vee \varphi_r(x; b_r)`$, and that every $`\varphi_l(x; b_l)`$ Kim-divides over $`A`$, by a Morley sequence $`I_l`$ that starts with $`b_l`$. Then for every automorphism $`\sigma`$ over $`A`$ there is an $`l`$ such that $`\varphi_l(a; \sigma(b_l))`$ is true. We may assume that $`A`$ is contained in a small model $`M`$, and that there is a small well-ordered set $`J`$ with more elements than there are types over $`M`$.

* **New tuples** (`Extension`). We consider families of sequences $`c_\alpha`$, where $`\alpha`$ runs through a linear order. We call these sequences *rows*. Let every row be indiscernible over $`A`$, a set $`U`$ and the later rows, and let $`t`$ be a tuple whose type over $`A \cup U`$ does not fork over $`A`$. Then $`t`$ has a copy $`t'`$ over $`A \cup U`$ such that every row is also indiscernible over $`t'`$ together with $`A \cup U`$ and the later rows, and such that the type of $`t'`$ over any given small set that contains $`A`$ does not fork over $`A`$. For finitely many rows this is proved from the last row to the first one, by Ramsey's theorem; then one uses compactness.
* **New rows** (`Row`). Let $`I`$ be a Morley sequence over $`A`$, and let the rows be indiscernible over $`A`$, the later rows and the first member of $`I`$. Then $`I`$ has a copy over $`A`$ with the same first member that can be added to the rows as the last one. All other members of the copy are independent over $`A`$ from a given small set and from the earlier members, in the sense of nonforking, and they have the same type over $`M`$. For this one extends $`I`$ to a long sequence, constructs a copy by transfinite recursion, and applies the pigeonhole principle.
* **The array** (`Array`). By transfinite recursion along $`J`$ one gets rows $`c_\alpha`$ and numbers $`l_\alpha`$. The row $`c_\alpha`$ is a copy over $`A`$ of $`I_{l_\alpha}`$ whose first member $`e_\alpha`$ satisfies $`\varphi_{l_\alpha}(a; e_\alpha)`$. The other members have the same type over $`M`$, and they are independent over $`A`$ from $`M`$, the earlier rows and the earlier members of the same row. Every row is indiscernible over $`A`$ and the later rows. In each step one first chooses a copy of the tuple $`(b_1, \dots, b_r)`$ over which the earlier rows are still indiscernible. The type of this tuple over $`A`$ may fork over $`A`$. This does no harm, because nothing is said about the independence of the first members $`e_\alpha`$.
* **The contradiction** (`Core`). By the pigeonhole principle, infinitely many rows have the same number $`l`$ and the same type over $`M`$ of their second members $`d_\alpha`$. The members of one such row after the first one show that $`\varphi_l(x; d_\alpha)`$ Kim-divides over $`M`$. All $`\varphi_l(x; e_\alpha)`$ have the common solution $`a`$. Because $`e_\alpha`$ and $`d_\alpha`$ have the same type over the later rows, in an NSOP₁ theory it follows that arbitrarily many of the formulas $`\varphi_l(x; d_\alpha)`$ have a common solution. But the $`d_\alpha`$ are independent over $`M`$ and have the same type over $`M`$. This contradicts Kim's lemma over $`M`$.
* **All monster models** (`Transfer`, `Existence`). Whether a formula Kim-forks over a small set depends only on the type of the parameters. So one can pass to a monster model in which $`\mathbb{M}`$ itself is small, and take $`\mathbb{M}`$ for $`M`$.
* **Morley sequences for Kim-forking** (`Independence`, `Sequences`). The formulas that Kim-fork over $`A`$ form an ideal. So by the first theorem there are arbitrarily long sequences in which the type of every member over $`A`$ and the earlier ones does not Kim-fork over $`A`$. The theorem of Erdős and Rado gives an indiscernible sequence of this kind. This is the argument of Remark 1.5(4) of the paper.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The construction | trees of tuples that are indiscernible in the sense of trees, of any given height (Lemmas 2.9 and 3.1); this needs a theorem of Ramsey type for trees (Facts 2.3 and 2.6) | rows of tuples, each indiscernible over the later ones; Ramsey's theorem for sequences is enough |
| The array | a strongly indiscernible array over $`A`$ is extracted from a long branch of the trees by the theorem of Erdős and Rado | the rows are used as they are |
| The model $`M`$ | is chosen after the array; the array is changed such that it is a weak Morley array over $`M`$ (Lemma 2.1) | is fixed at the beginning, and the rows are constructed over it |
| The same type over $`M`$ | comes from indiscernibility over $`M`$ | comes from the pigeonhole principle |
| Kim's lemma over $`M`$ | is cited for Morley sequences (Fact 1.8) | is proved for sequences of independent tuples with the same type, which need not be indiscernible |
| The criterion for SOP₁ | is cited for indiscernible sequences (Fact 1.7) | is proved for finite sequences |

The criterion for SOP₁ is Lemma 2.3 of Kaplan and Ramsey, *On Kim-independence*; for it the paper also cites A. Chernikov and N. Ramsey, *On model-theoretic tree properties* ([J. Math. Log. 16 (2016)](https://doi.org/10.1142/S0219061316500094), [arXiv:1505.00454v2](https://arxiv.org/abs/1505.00454v2)). Kim's lemma is a theorem of Kaplan and Ramsey, *On Kim-independence* and *Transitivity of Kim-independence* ([Adv. Math. 379 (2021)](https://doi.org/10.1016/j.aim.2021.107573), [arXiv:1901.07026v2](https://arxiv.org/abs/1901.07026v2)). The library proves both from the definitions (`KimModel`, `TwoModels`, `Arrays`).

Not formalized are the examples and remarks of Sections 3 and 4 of the paper.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. Parts of other files of TauCeti and PaperLib are copied to `Formalized/Vendor`. All of them are under the Apache License 2.0.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
