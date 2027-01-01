# Dense cyclic orders are not weakly VC-minimal

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.3, of the paper

> *Dense cyclic orders are not weakly VC-minimal*, version 1 of 27 December 2026, <https://model-theory.github.io/papers/P0076/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $T$ be a complete first-order theory. Formulas have no parameters here, but their instances may use any. A formula $\varphi(x; y)$ in a single variable $x$ has *independence dimension at most one* if, for any two of its instances $A$ and $B$ in a model $M$ of $T$, one of the four sets $A \cap B$, $A \setminus B$, $B \setminus A$ and $M \setminus (A \cup B)$ is empty. The theory $T$ is *weakly VC-minimal* if every definable set in one variable is a Boolean combination of instances of such formulas.

V. Guingona and M. C. Laskowski, *On VC-minimal theories and variants*, [arXiv:1110.4274v1](https://arxiv.org/abs/1110.4274v1), introduce this notion, which weakens the notion of a VC-minimal theory of H. Adler. In Section 4 they ask:

* *If T is dp-minimal or of low VC-density, then is T a weakly VC-minimal theory?*
* *If T is convexly orderable, then is T the reduct of a VC-minimal theory? Is it weakly VC-minimal?* Only the second one of these two questions is answered here. (The example below is the reduct of a VC-minimal theory, that of dense linear orders, by Example 1.3 there. So it says nothing about the first one.)

Here $T$ has *low VC-density* if for every formula $\varphi(x; y)$ there is a number $K$ such that there are at most $K|B|^m$ types over $B$ in the formula $\varphi$, for all finite nonempty sets $B$ of tuples, where $m$ is the length of $x$. It is *convexly orderable* if every model has a linear order, which need not be definable, such that for every formula $\varphi(x; y)$ in a single variable $x$ there is a number $K$ for which all instances are unions of at most $K$ convex sets. Theories of both kinds are dp-minimal.

Guingona and Laskowski proved that every weakly VC-minimal theory is stable or interprets an infinite linear order. So a positive answer would have given the same for dp-minimal theories. But the answer is no in all three cases. Nevertheless every dp-minimal theory is stable or interprets an infinite linear order. Dp-minimal theories do not have the independence property, and A. Chernikov, [*Independent cuts and linear orders*](https://github.com/archernikov/linear-orders-NIP/tree/b39e35fe594168074de5f3569b47fe395e789920), 2026, proves this in Lean for all complete theories without the independence property.

**Theorem 1.3.** The theory of dense cyclic orders has low VC-density, and hence it is dp-minimal. It is not weakly VC-minimal.

It is also convexly orderable (Remark 4.3 of the paper). Guingona and Laskowski note this in Section 2 of their paper: convex orderability passes to reducts. That the theory has low VC-density also follows from a theorem of M. Aschenbrenner, A. Dolich, D. Haskell, D. Macpherson and S. Starchenko on weakly o-minimal theories, applied to the theory with a named point ([arXiv:1109.5438v1](https://arxiv.org/abs/1109.5438v1), Theorems 1.1 and 6.1). Adler, *Theories controlled by formulas of Vapnik–Chervonenkis codimension 1*, 2008, had observed that the theory is not VC-minimal.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Independence dimension at most one; Definition 1.1: weakly VC-minimal theories | `Theory.IndependenceDimensionLEOne`, `Theory.IsWeaklyVCMinimal` |
| Low VC-density, dp-minimal theories (Section 1) | `Theory.HasLowVCDensity`, `Theory.IsDpMinimal` |
| Convexly orderable theories (Remark 4.3) | `Theory.IsConvexlyOrderable` |
| Dense cyclic orders (Section 2) | `P0076.IsDenseCyclicOrder` |
| **Theorem 1.3**, and convex orderability (Remark 4.3) | **`P0076.exists_theory_of_denseCyclicOrders`** |
| Question 1.2 for dp-minimal theories: the answer | `P0076.not_forall_isDpMinimal_isWeaklyVCMinimal` |
| Question 1.2 for theories with low VC-density: the answer | `P0076.not_forall_hasLowVCDensity_isWeaklyVCMinimal` |
| The question on convexly orderable theories (Remark 4.3): the answer | `P0076.not_forall_isConvexlyOrderable_isWeaklyVCMinimal` |

Guingona and Laskowski define weak VC-minimality and VC-density in a monster model. In Lean the conditions are required in all models of the theory, up to a bound of Lean for their size. For complete theories this is the same. The file [`Formalized/Common/VCMinimalMonster.lean`](../Formalized/Common/VCMinimalMonster.lean) proves it, with the help of the files `SameType`, `Atoms`, `ElementarilyEquivalentTuples`, `FinitelyManyFormulas` and `Monster/Saturated` in `Formalized/Common`. The proof of the theorems does not use these six files.

## The proof in Lean

The main file is [`Formalized/P0076.lean`](../Formalized/P0076.lean). The theory and its models are in `Formalized/P0076/CyclicOrder.lean`, the definitions in `Formalized/Common/VCMinimal.lean`, and general facts about them in `Formalized/Common/VCMinimalBasic.lean`.

* **The theory is complete.** If one cuts a dense cyclic order at a point $p$, one gets a dense linear order with the least element $p$ and without a greatest element, and this order determines the cyclic order. So a back-and-forth argument shows the following: two finite tuples in two models satisfy the same formulas if they satisfy the same equations and are in the same cyclic order.
* **It has low VC-density.** Let $P$ be a finite set of $q$ points. Cut the circle at a point of $P$. The type of an $`m`$-tuple over $P$ depends only on the place of each point of the tuple with respect to $P$, for which there are at most $2q$ possibilities, and on the order of these points. So there are at most $(2q)^m$ types, up to a factor that depends only on $m$.
* **It is dp-minimal**, because every theory with low VC-density is.
* **It is convexly orderable.** Cut the circle at a point. An instance $\varphi(M; b)$ with a tuple $b$ of length $n$ is then a union of at most $2(n + 1)$ convex sets.
* **It is not weakly VC-minimal.** Let $A$ be an instance of a formula, and suppose that $A$ and its complement are both infinite. Choose a suitable point $x \in A$ and cut the circle there. In the order that this gives, there are points $x < x_1 < x_2 < y < y_1 < y_2$ such that the first three lie in $A$ and the last three do not. The tuples $(x, x_1, y, y_1)$ and $(y_2, x_1, x_2, y_1)$ are in the same cyclic order. So there is another instance $A'$ of the same formula that lies to the second tuple as $A$ lies to the first one: it contains $y_2$ and $x_1$, but not $x_2$ and $y_1$. Hence $A$ and $A'$ are independent. So all instances of formulas with independence dimension at most one are finite or cofinite, and so are their Boolean combinations. But an arc of the circle is neither finite nor cofinite.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The model | a monster model, with quantifier elimination and automorphisms | an arbitrary model, with a back-and-forth argument for finite tuples |
| Cutting the circle at $p$ | gives a linear order on the other points | $p$ stays in the order, as its least element |
| Two independent instances | two points of $A$ and two points of its complement that follow one another around the circle are rotated by one step. Both sets need only two elements | three points of $A$ and three points of its complement are used, and both sets are infinite |
| Low VC-density implies dp-minimality | cited; for the example there is also a direct argument | proved in general |
| Convex orderability | from the fact that it passes to reducts | proved directly |

The equivalence in Lemma 4.1 of the paper is not formalized: in the theory of dense cyclic orders, a formula has independence dimension at most one if and only if, for each of its instances, the instance or its complement has at most one element. Remark 4.2, that dense cyclic orders with a named point are VC-minimal, is not formalized either.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [TauCeti](https://github.com/TauCetiProject/TauCeti). Both are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
