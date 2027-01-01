# Lofty models of Peano arithmetic without recursively saturated simple extensions

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.3, of the paper

> *Lofty models of Peano arithmetic without recursively saturated simple extensions*, version 2 of 30 December 2026, <https://model-theory.github.io/papers/P0028/>.

**The statements in Lean are those of the paper, and the proof is the one of the paper.** One clause of the theorem that is only a step in the proof is left out. Some steps have another form; they are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $M$ be a nonstandard model of Peano arithmetic, PA. Consider the recursive sets $p(x)$ of formulas with finitely many parameters from $M$ such that every finite part of $p(x)$ is satisfied by an element of $M$. The model $M$ is *recursively saturated* if for every such $p(x)$ one element of $M$ satisfies all formulas in $p(x)$. It is $`e`$-*lofty*, for an element $e$ of $M$, if for every such $p(x)$ there is a definable set $R$ with exactly $e$ elements in the sense of $M$ such that every finite part of $p(x)$ is satisfied by an element of $R$. It is *lofty* if it is $`e`$-lofty for some $e$. An elementary extension of $M$ is *simple* if it is generated over $M$ by one element. A model is $`\omega_1`$-*like* if it has $\aleph_1$ elements, but only countably many elements below every element.

M. Kaufmann and J. H. Schmerl, *Saturation and simple extensions of models of Peano arithmetic*, Ann. Pure Appl. Logic 27 (1984), 109–136, [doi:10.1016/0168-0072(84)90008-3](https://doi.org/10.1016/0168-0072%2884%2990008-3), proved that every model with a recursively saturated simple elementary extension is lofty, and that the converse is true for countable models. They asked whether every lofty model has such an extension. R. Kossak and J. H. Schmerl, *The Structure of Models of Peano Arithmetic* (2006), Chapter 12, Question 16, asked whether there is an $`\omega_1`$-like lofty model that is not recursively saturated. (The definitions, the results and the questions are cited after the paper and after J. H. Schmerl, *Lofty models of Peano arithmetic*, [arXiv:2002.06639v1](https://arxiv.org/abs/2002.06639v1). This preprint announced the opposite answers to both questions, in its Corollary 2 and Theorem 1. Its author has withdrawn it.)

The two questions belong together. Kaufmann and Schmerl showed: a lofty model without a recursively saturated simple elementary extension is $`\kappa`$-like for some regular uncountable cardinal $\kappa$, and it is not recursively saturated. So the answer to the first question is yes for all models of countable cofinality. They also showed that there is an $`\omega_1`$-like model of this kind if there is one at all (*Remarks on weak notions of saturation in models of Peano arithmetic*, J. Symb. Log. 52 (1987), 129–148, [doi:10.2307/2273867](https://doi.org/10.2307/2273867), cited after page 1 of the preprint).

The answer to the first question is no, and the answer to the second one is yes.

* **Theorem 1.3.** For every model $K$ of PA there is an $`\omega_1`$-like model $M$ that satisfies the same sentences and has the following properties. It is $`e`$-lofty for every nonstandard $e \in M$. It is not recursively saturated. It has no recursively saturated simple elementary extension. In other words, every completion of PA has such a model.
* **The answer to Question 1.2.** There is a nonstandard lofty model of PA that has no recursively saturated simple elementary extension.
* **The answer to the question of Kossak and Schmerl.** There is an $`\omega_1`$-like lofty model of PA that is not recursively saturated.
* **A check of the definition.** There is a nonstandard model of PA that is not $`e`$-lofty for any $e$.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| PA and its models | `PA.lang`, `PA.Model`, `PA.IsNonstandard` |
| recursively saturated models (Section 1) | `PA.termCode`, `PA.code`, `PA.IsRecursivelySaturated` |
| $`e`$-lofty models (Definition 1.1) | `PA.HasCard`, `PA.IsLofty` |
| simple elementary extensions (Section 1) | `PA.IsSimpleExtension` |
| $`\omega_1`$-like models (Section 1) | `PA.IsOmegaOneLike` |
| **Theorem 1.3** (i) and (iii), and the second half of (ii) | **`P0028.exists_omegaOneLike`** |
| **Question 1.2** | **`P0028.exists_isLofty_forall_not_isRecursivelySaturated`** |
| the question of Kossak and Schmerl (Section 1) | **`P0028.exists_isOmegaOneLike_isLofty_not_isRecursivelySaturated`** |
| (not in the paper) | `P0028.exists_isNonstandard_forall_not_isLofty` |

The first half of Theorem 1.3 (ii) says that $M$ does not code its theory. From this the paper derives that $M$ and its simple extensions are not recursively saturated. The theorem in the library contains this clause (`P0028.main`).

## The proof in Lean

The main file is [`Formalized/P0028.lean`](../Formalized/P0028.lean). It begins with a description of the proof. The names below are files in `Formalized/P0028`, if no other folder is named.

* **Theories with Skolem functions** (`Basic`, `SkolemLanguage`, `Arithmetic`). PA is replaced by a complete theory in a countable language with symbols for all Skolem functions, and only a few properties of this theory are used.
* **A model with many automorphisms** (`HomogeneousDefinable`, `HomogeneousThin`, `HomogeneousModel`, `Homogeneous`). There is a countable model $K$ that is generated by order indiscernibles $c_q$ for $q \in \mathbb Q$. The elements $c_q$ with $q < 0$ generate a proper initial segment $K_0$ of $K$. Every finite subset of $K$ can be moved into $K_0$ by an automorphism of $K$ that fixes all elements up to a given element of $K_0$.
* **New elements** (`Conditions`, `GenericSpace`, `GenericPair`). For all $b$ and all nonstandard $e$ in $K$ the code of a sequence is added to $K$ whose first $e$ entries contain all elements of $K$ below $b$. By Baire's theorem the new elements can be chosen generically.
* **The countable pair** (`GenericModel`, `CoverPair`). Let $A$ be the part of this extension that is generated by $K_0$ and by the new elements for $b, e \in K_0$. With the automorphisms of $K$ one sees that the pair $(A, K_0)$ has a proper elementary end extension.
* **The model with $\aleph_1$ elements** (`Model`, and `Formalized/Common/EndExtension.lean`). By a theorem of H. J. Keisler the pair $(A, K_0)$ has an elementary end extension that is $`\omega_1`$-like. Its first component is $M$.
* **Loftiness** (`Lofty`). The property of the sequences implies that $M$ is $`e`$-lofty for every nonstandard $e$.
* **Simple extensions** (`SimpleTypes`, `SimpleTruth`, `SimpleBound`, `TablesDefinable`, `Tables`, `Simple`). If an $`\omega_1`$-like model is recursively saturated, or if it has a recursively saturated simple elementary extension, then it codes its theory. But $M$ does not.

In the library the models of PA and recursive saturation are those of the projects Foundation and AlphaCentauri. The files in `Formalized/Common/PeanoMathlib` and the first theorems of `Solution.lean` prove that the definitions in `Challenge.lean` agree with those of the library.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The new elements (Section 4) | they code sets with at most $e$ elements | they code sequences, and only the entries at the places $i < e$ are used |
| The unbounded sets of Lemma 3.2 | defined with codes of sequences of truth values | defined without them |
| Conditions (Section 4) | sentences with new constants, and Lemma 4.1 | a condition is defined by its solutions in $K$ |
| The space of generic extensions (Section 4) | its points are complete theories | its points are ultrafilters |
| Keisler's theorem (Theorem 7.2) | cited; a chain of length $\omega_1$ | proved with the omitting types theorem and Zorn's lemma inside a saturated model |
| Lemma 9.2 | a recursive list of conditions, one for every Skolem function | a diagonal argument with truth tables |
| The truth definitions of Lemma 9.3 | with prenex forms of the sentences | without them |
| Step 5 in the proof of Theorem 9.1 | a recursion in $M$ | overspill |

Not formalized: Section 10 on larger cardinals in the place of $\omega_1$, the remarks in Section 11, and the theorems of Kaufmann and Schmerl on countable models.

Not every file that is loaded is used in the proof. Fifteen of the copies in `Formalized/Vendor/AlphaCentauri` are loaded by files that the proof needs, but it does not use them.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [Foundation](https://github.com/FormalizedFormalLogic/Foundation) (Peano arithmetic, coding of finite sequences, Gödel numbers) and [TauCeti](https://github.com/TauCetiProject/TauCeti) (omitting types, saturated structures). The files in `Formalized/Vendor` are copied from [AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri) and from a later version of TauCeti. All these projects are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
