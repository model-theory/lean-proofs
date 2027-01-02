# A negative answer to the Hjorth–Kechris problem

This folder gives a Lean proof of the Borel degree conclusion for $E_0$ in Corollary 1.1 of

> X. Peng, *The Borel spectrum of isomorphism for complete first-order theories*, [Hexagon 2612.02781v1](https://hexagonmath.org/2612.02781v1) (2026).

**A. B. Palabıyık proved this degree theorem and also gave a Lean proof.** The historical references are *A complete first-order theory with isomorphism of Borel degree $E_0$*, [version 1.4.1](https://github.com/aliberhanpalabiyik/Essentially-countable-isomorphism-relations-of-first-order-theories/blob/bbb473677d513bf0bb12d7ebdb2c5c52bc4b3b5d/paper/Isomorphism-E0.pdf) (2026), Theorem 1.1, and [`IsomorphismE0.article`](https://github.com/aliberhanpalabiyik/Essentially-countable-isomorphism-relations-of-first-order-theories/blob/bbb473677d513bf0bb12d7ebdb2c5c52bc4b3b5d/IsomorphismE0.lean#L80-L87). This implementation is independent of that code. J. Baldwin, G. Conant, J. Freitag, M. Harrison-Trainor and C. Terry also answer the question in [*Vaught's conjecture is false*, version 2](https://hexagonmath.org/2612.01919v2) (2026), Corollary 1.3, p. 4.

Only the formal proof presented here was made in the project [Open problems in model theory](https://model-theory.github.io/). It uses Matthew Harrison-Trainor's Lean implementation of the transfer of Conant, Freitag, Harrison-Trainor and Terry.

## The question and the two statements

Let $T$ be a first-order theory in a countable language. Consider **all** its models with universe $\mathbb N$, coded by the values of their function and relation symbols on tuples. Write $\cong_T$ for isomorphism.

A Borel reduction of $R$ to $S$ is a Borel map $f$ such that $x\mathrel R y$ if and only if $f(x)\mathrel S f(y)$. A relation is *essentially countable* if it reduces in this way to a Borel equivalence relation with countable classes on a standard Borel space. It is *smooth* if it reduces to equality of real numbers.

**Must $\cong_T$ be smooth if it is essentially countable? No, even for a complete theory.** D. Marker records the question of G. Hjorth and A. S. Kechris in the introduction to [*The Borel complexity of isomorphism for theories with many types*](https://homepages.math.uic.edu/~marker/marker-bci.pdf) (2007) and after Theorem 1.1. Marker calls smooth relations *tame* and asks equivalently whether such a counterexample exists.

| Result | In `Challenge.lean` |
|---|---|
| Negation of the proposed implication, with no completeness assumption | `P0107.hjorth_kechris` |
| A complete theory of Borel degree $E_0$, as in Palabıyık, Theorem 1.1, and Peng, Corollary 1.1 | `P0107.isomorphism_degree_e0` |

Two binary sequences are $E_0$-equivalent if they agree from some index onwards. The second statement gives one structure on $\mathbb N$ whose complete theory $T$ has a standard Borel model space and a Borel isomorphism relation. It gives Borel reductions in both directions between $\cong_T$ and $E_0$ for this **same** theory. It proves essential countability and excludes complete Borel invariants in every standard Borel space, including the reals and Cantor space.

[`Challenge.lean`](Challenge.lean) contains both statements and all their definitions beyond [Mathlib](https://github.com/leanprover-community/mathlib4). The symbol tables include constants and nullary relations. The expression `letI := modelBorel T` sets the measurable space on models to the one induced by the tables. [`Solution.lean`](Solution.lean) repeats these definitions and proves the statements. [How to check the proofs](../README.md#how-to-check-the-proofs) explains the comparison using [`comparator.json`](comparator.json).

## Proof and scope

The main file is [`Formalized/P0107.lean`](../Formalized/P0107.lean).

1. **Encoding finite changes.** Peng lists the finite changes of a binary sequence. Here the finite subsets of $\mathbb N$ act freely and transitively by symmetric difference. Fix an enumeration $g_0,g_1,\ldots$ of these subsets. A binary relation for $g_i$ records the displacement between two points. A single further binary relation records bit $i$ of the sequence seen from the starting point. Changing the starting point by $h$ flips exactly the bits in $h$. See [Action](../Formalized/P0107/Action.lean) and [Board](../Formalized/P0107/Board.lean).
2. **Transfer to first-order logic.** A finite tuple sees only a finite matrix of displacements and bits. For the chosen infinitary sentence this determines even the diagram expanded by names for all subformulas. [Diagrams](../Formalized/P0107/Diagrams.lean) proves countability at each arity. This supplies directly the condition used inside the construction of [Conant, Freitag, Harrison-Trainor and Terry, version 1](https://hexagonmath.org/2612.01919v1), in place of deriving it from thinness as in their Lemma 1.2. The proof applies [`sorted_transfer`](../Formalized/Vendor/VaughtTransfer/SortedTransfer.lean).
3. **All models.** [Clean](../Formalized/P0107/Clean.lean) removes the elements outside the sorts measurably, retaining their number, possibly infinite. [Classify](../Formalized/P0107/Classify.lean) combines this number, the countably many exceptional classes and the principal classification into an $E_0$ code. [Reaxiom](../Formalized/P0107/Reaxiom.lean) passes to a complete theory preserving the presentations on $\mathbb N$.
4. **The reverse reduction.** The decoder on the principal domain meets every $E_0$ class. [Section](../Formalized/P0107/Section.lean) chooses lifts measurably on a comeagre subset of Cantor space. [Residual](../Formalized/P0107/Residual.lean) embeds $E_0$ continuously into that subset. [Degree](../Formalized/P0107/Degree.lean) combines the maps. [Smooth](../Formalized/P0107/Smooth.lean) and [Invariants](../Formalized/P0107/Invariants.lean) rule out complete Borel invariants by Baire category.

Peng's Theorem A(ii) and Corollary 1.1 give much more. This proof treats $E_0$ and establishes Borel bireducibility. It does not show that the two reductions induce inverse bijections on classes, or obtain the refinements concerning graphs, smallness and decidability. The general transfer of Corollary 1.3 of Baldwin and coauthors is also outside its scope.

## Libraries and authorship

[`Formalized/Vendor/VaughtTransfer`](../Formalized/Vendor/VaughtTransfer) contains 165 files adapted for Lean 4.37.0 from [Matthew Harrison-Trainor's transfer code](https://github.com/MatthewHT/Vaughts-conjecture/tree/7caf260bfc27d6bbb0c4fdc7f3f4072913dc6357/lean/Transfer). The [licence](../Formalized/Vendor/VaughtTransfer/LICENSE) and [notices and changes](../Formalized/Vendor/VaughtTransfer/NOTICE) accompany the files. Both Lean files use that project's coding of models. VaughtTransfer and Mathlib are under the Apache License 2.0.

AI agents wrote the formalization specific to this problem, adapted the transfer code and prepared the statement file and documentation. Lean checked the proofs. No human expert has checked this formalization. See [`formalization.yaml`](formalization.yaml) for the sources, scope and checks.
