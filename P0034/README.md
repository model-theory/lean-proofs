# Fixed points of automorphisms of arithmetically saturated models of Peano arithmetic

This folder contains a proof in [Lean 4](https://lean-lang.org/) of a theorem of the paper

> A. Enayat, *Automorphisms of models of arithmetic: a unified view*, Ann. Pure Appl. Logic 145 (2007), 16–36, [doi:10.1016/j.apal.2006.05.013](https://doi.org/10.1016/j.apal.2006.05.013), Theorem 4.2.1.

**The theorem is due to A. Enayat, and it answers a question of J. H. Schmerl.** Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The theorem in Lean is the one of the paper. The proof uses iterated ultrapowers, as the paper does, but it was written for these files** and is described [below](#the-proof-in-lean).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A model $M$ of Peano arithmetic, PA, is *recursively saturated* if the following holds for every recursive set of formulas in one variable with finitely many parameters from $M$: if every finite part of the set is satisfied by an element of $M$, then one element of $M$ satisfies all formulas in it. The set $\mathbb N$ of the standard numbers is a *strong cut* of $M$ if for every function $f \colon M \to M$ that is definable with parameters there is a nonstandard element $c$ such that every value $f(n)$ with $n \in \mathbb N$ is either a standard number or larger than $c$. Recursively saturated models in which $\mathbb N$ is a strong cut are also called *arithmetically saturated*.

The fixed points of an automorphism of $M$ always form an elementary submodel. Which elementary submodels occur in this way, up to isomorphism? This is Question 2.7 in R. Kossak, *Automorphisms of recursively saturated models of Peano arithmetic: fixed point sets*, Log. J. IGPL 5 (1997), 787–794, [doi:10.1093/jigpal/5.6.787](https://doi.org/10.1093/jigpal/5.6.787), and Question 9 in the book of R. Kossak and J. H. Schmerl, *The Structure of Models of Peano Arithmetic*, 2006. J. H. Schmerl conjectured that all of them occur if $M$ is countable and arithmetically saturated.

* **The theorem of Enayat.** Let $M$ be a countable recursively saturated model of PA in which $\mathbb N$ is a strong cut. For every elementary submodel $M_0$ of $M$ there is an automorphism of $M$ whose fixed-point set is isomorphic to $M_0$.
* **With an elementary embedding.** Under the same hypotheses some elementary embedding of $M_0$ into $M$ maps $M_0$ onto the set of all fixed points of an automorphism of $M$. This is the same theorem in a slightly more precise form.
* **The converse.** The fixed points of every automorphism of a model of PA form an elementary submodel.
* **A check of the hypotheses.** For every model $K$ of PA there is a countable recursively saturated model that satisfies the same sentences and in which $\mathbb N$ is a strong cut.

J. H. Schmerl, *Fixed sets of automorphisms of countable, arithmetically saturated structures*, 2026, [arXiv:2605.20522v1](https://arxiv.org/abs/2605.20522v1), states a more general theorem, in which $M$ is any countable arithmetically saturated structure in a finite language, and any algebraically closed subset of $M$ takes the place of the submodel. The theorems here are about models of PA only.

| In the sources | In Lean, in `Challenge.lean` |
|---|---|
| PA and its models | `PA.lang`, `PA.Model` |
| recursive sets of formulas, recursively saturated models | `PA.termCode`, `PA.code`, `PA.IsRecursivelySaturated` |
| strong cuts (S. Coskey and R. Kossak, [arXiv:0908.1718v2](https://arxiv.org/abs/0908.1718v2), Section 6) | `PA.IsStrongCut` |
| the set of the fixed points of an automorphism, with the structure of $M$ | `PA.fixedPoints` |
| **Theorem 4.2.1 of Enayat** | **`P0034.exists_fixedPoints_equiv`**, **`P0034.exists_range_eq_fixedPoints`** |
| (well known) | `P0034.fixedPoints_isElementary`, `P0034.exists_countable_isStrongCut` |

## The proof in Lean

The main file is [`Formalized/P0034.lean`](../Formalized/P0034.lean). The names below are files in `Formalized/P0034`.

Let $M$ and $M_0$ be as in the theorem. The idea is to take the iterated ultrapower of $M_0$ along the ordered set $\mathbb Z$, for an ultrafilter on $\mathbb N$ and for functions that are coded in $M$. This model is isomorphic to $M$. The shift of $\mathbb Z$ gives an automorphism of it, and only the elements of $M_0$ are fixed. The files do not construct the iterated ultrapower. They compare the functions that are the names of its elements directly with the elements of $M$.

* **The ultrafilter** (`Ultrafilter`). A set of natural numbers is *coded* in $M$ if it consists of the standard numbers in some definable subset of $M$. There is a nonprincipal ultrafilter $D$ on $\mathbb N$ with the following property: if a sequence of sets is coded in $M$, then the set of all $j$ such that the $j$-th set belongs to $D$ is coded, too. It is constructed in countably many steps. In each step there are an infinite coded set $Z$ and a coded sequence of sets $S_0, S_1, \dots$, and we need an infinite coded subset of $Z$ that is, for every $j$, up to finitely many elements contained in $S_j$ or disjoint from it. Extend $Z$ and the sets $S_j$ to definable subsets of $M$, and let $e$ be a nonstandard element of the extension of $Z$. For $i = 0, 1, \dots$ let $y_i$ be the least element of $Z$ above $i$ that belongs to the same of the sets $S_0, \dots, S_{i - 1}$ as $e$. If $e$ is small enough, then all $y_i$ are standard numbers. Here the strong cut is used. The set of all $y_i$ is the one that we need.
* **Coded functions** (`Limits`, `Functions`). Let $\Omega$ be the set of all functions $\omega \colon \mathbb Z \to \mathbb N$, with the iterated ultrafilter of $D$. Consider the functions $f \colon \Omega \to M_0$ that depend only on finitely many values of $\omega$ and are coded in $M$. The set of all formulas that are satisfied by almost all values of $f$ is coded in $M$. So, by recursive saturation, some element of $M$ satisfies exactly these formulas.
* **Back and forth** (`Functions`, `Main`). In this way the elements of $M$ correspond to the functions $f$, if functions that are equal almost everywhere are identified. In one direction we need a function $g$ such that the pair $(f, g)$ has a given type. It uses an index $r \in \mathbb Z$ that is smaller than all indices on which $f$ depends: $g(\omega)$ is the least element that satisfies the first $\omega(r)$ formulas of the type together with $f(\omega)$.
* **The automorphism** (`Shift`, `Main`). The shift of $\mathbb Z$ acts on these functions and preserves the types. So it gives an automorphism of $M$. Suppose that a function $f$ is equal to its shift almost everywhere. Then it is equal to all its further shifts, and some of them depend only on indices that are larger than those of $f$. So $f$ is constant almost everywhere, and its value is an element of $M_0$.
* **The other theorems** (`Transfer`, `Existence`). The fixed points are closed under all functions that are definable without parameters, and so they form an elementary submodel. The model in the last theorem is a countable elementary submodel of an ultrapower. It is closed under functions that choose an element for every recursive type and a bound for every definable function.

In the library the models of PA and recursive saturation are those of the projects Foundation and AlphaCentauri. The files in `Formalized/Common/PeanoMathlib` and `Transfer` prove that the definitions in `Challenge.lean` agree with them.

Not formalized: the other theorems of the paper of Enayat, and the theorem for arbitrary structures.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [Foundation](https://github.com/FormalizedFormalLogic/Foundation) (Peano arithmetic, coding of finite sequences, Gödel numbers) and [TauCeti](https://github.com/TauCetiProject/TauCeti) (saturated ultraproducts). Some files in `Formalized/Vendor` are copied from [AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri). All these projects are under the Apache License 2.0.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the sources say was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
