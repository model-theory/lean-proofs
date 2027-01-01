# A convexly orderable theory that is not a reduct of a VC-minimal theory

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.4, of the paper

> *A convexly orderable theory that is not a reduct of a VC-minimal theory*, version 3 of 1 January 2027, <https://model-theory.github.io/papers/P0077/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the two theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A theory is *VC-minimal* (H. Adler, [2008](https://web.archive.org/web/20091211055520/http://www.logic.univie.ac.at/~adler/docs/vcm.pdf)) if there is a set of formulas $\varphi(x; y)$ in a single variable $x$ with two properties. Any two sets that are defined by instances of these formulas are disjoint, or one of them contains the other, or their union is the whole model. All other definable sets of elements are Boolean combinations of such sets. A structure $M$ is *convexly orderable* if it has a linear order, which need not be definable, such that for every formula $\varphi(x; y)$ in a single variable $x$ there is a number $K$ for which all sets $\varphi(M; b)$ are unions of at most $K$ convex sets. A theory is convexly orderable if its models are.

Every VC-minimal theory is convexly orderable (V. Guingona and M. C. Laskowski, *On VC-minimal theories and variants*, [arXiv:1110.4274v1](https://arxiv.org/abs/1110.4274v1), Theorem 2.4), and convex orderability is preserved under reducts (J. Flenner and V. Guingona, [arXiv:1210.0404v2](https://arxiv.org/abs/1210.0404v2), Proposition 2.2). So every reduct of a VC-minimal theory is convexly orderable. V. Guingona, *On definability of types in dependent theories*, [thesis](https://hdl.handle.net/1903/11660), University of Maryland, 2011, page 123, asked whether the converse holds: "Does being the reduct of a structure with a VC-minimal theory characterize convexly orderability?" Guingona and Laskowski ask this in Section 2 of their paper, and in Section 4 for theories: "If $T$ is convexly orderable, then is $T$ the reduct of a VC-minimal theory?"

For the theories of infinite ordered groups, of abelian groups and of ordered fields, without additional structure, the answer is yes, because the convexly orderable ones among them are VC-minimal (Flenner and Guingona, Theorems 3.1 and 5.11; V. Guingona, [arXiv:1307.8004v1](https://arxiv.org/abs/1307.8004v1), Theorem 1.7).

**Theorem 1.4.** There is a complete theory in a countable language that is stable, convexly orderable and weakly VC-minimal, but not the reduct of any VC-minimal theory.

So the answer is no, for theories and for structures. *Weakly VC-minimal* means that every definable set of elements is a Boolean combination of instances of formulas such that no two instances *of the same formula* cross each other; two sets cross each other if they are not disjoint and not nested and their union is not the whole model.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Definition 1.1: VC-minimal and weakly VC-minimal theories | `Set.Crosses`, `Formula.unarySet`, `Theory.IsVCMinimal`, `Theory.IndependenceDimensionLEOne`, `Theory.IsWeaklyVCMinimal` |
| Definition 1.2: convexly orderable structures and theories | `Language.IsConvexlyOrderable`, `Theory.IsConvexlyOrderable` |
| stable theories | `Formula.HasOrderPropertyIn`, `Theory.HasOrderProperty`, `Theory.IsStableFormula`, `Theory.IsStable` |
| **Theorem 1.4** | **`P0077.exists_convexlyOrderable_not_reduct`** |
| the answer for structures (before Theorem 1.4) | **`P0077.exists_convexlyOrderable_structure_not_reduct`** |

## The proof in Lean

The main file is [`Formalized/P0077.lean`](../Formalized/P0077.lean); the names below are files in `Formalized/P0077`.

**The example** (`Defs`). There is an equivalence relation $E_1$ with classes $A_0, A_1, A_2, \dots$, and a finer equivalence relation $E_2$, which divides each $A_i$ into infinitely many infinite classes. A unary predicate $P_i$ marks at least $1$ and at most $i + 1$ elements in each $`E_2`$-class inside $A_i$, and each of the numbers $1, \dots, i + 1$ occurs infinitely often. The theory $T$ is the complete theory of this structure.

**The theory is stable, convexly orderable and weakly VC-minimal** (`Tame`, `Stable`). A formula contains only finitely many of the predicates. So for large $i$ it cannot see how many elements of an $`E_2`$-class inside $A_i$ are marked. More precisely, every formula is equivalent to a Boolean combination of the formulas $x = y$, $x \mathrel{E_1} y$, $x \mathrel{E_2} y$, $P_i(x)$ and "the $`E_2`$-class of $x$ contains exactly $a$ elements of $P_i$", with finitely many $i$ and $a$. The three properties follow from this.

**The theory is not a reduct of a VC-minimal theory.** Suppose that $T$ is the reduct of a VC-minimal theory $T'$, and fix a set of formulas for $T'$ as in the definition of VC-minimal theories.

1. If a member $D$ of a directed family of sets cuts pairwise disjoint pieces, each of which is an atom of the Boolean algebra generated by at most $q$ members of the family, then there are at most $2^q$ of these pieces (`Directed`).
2. By compactness, every $`E_1`$-class and every $`E_2`$-class is a union of atoms that are given by a bounded number of instances of finitely many formulas. By step 1, for each $i$ the set $P_i$ cuts such atoms in finitely many $`E_2`$-classes only. In all other $`E_2`$-classes the marked elements form a union of atoms (`Reduct`).
3. So the number of marked elements can be recognized without the predicate $P_i$, up to boundedly many possibilities. For every number $a$ there is a definable set $\Theta_a$ that meets $A_i$ for all large $i$, and every element lies in boundedly many of these sets. But each $A_i$ consists of a bounded number of atoms, too, and by step 1, for some large $i$, none of these atoms is cut by one of the first $m$ sets $\Theta_a$. If $m$ is large, this is a contradiction (`Reduct`).

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Numbers | begin with $1$ | begin with $0$. So the predicate $P_i$ in Lean is $P_{i+1}$ in the paper |
| Languages | $L \subseteq L'$ | a map from the symbols of $L$ to those of $L'$, which need not be injective |
| Models | a monster model | the models of the theory. The compactness theorem is used in step 2 only |
| Step 1 (Lemmas 3.1 and 3.2) | induction on the number of points | induction on the number of sets that describe a piece |
| Definable sets in the example (Lemma 2.1) | automorphisms of the structure | a back-and-forth argument between finite tuples |
| Convex orderability | an order on one model is enough, by a proposition of Guingona and Laskowski | an order is given on every model |
| Stability | types are counted | a direct argument with the order property and an ultrafilter |

The library also contains the answer of the paper to the second question of Guingona and Laskowski, whether every convexly orderable theory is weakly VC-minimal (Proposition 1.5): the theory of dense cyclic orders is convexly orderable and the reduct of a VC-minimal theory, but not weakly VC-minimal (`Cyclic`). It is not compared here. Four of the files in `Formalized/` that [`Solution.lean`](Solution.lean) imports belong to this answer only, and the two theorems above do not use them: `P0076.lean`, `P0076/CyclicOrder.lean`, `P0077/Cyclic.lean` and `Common/VCMinimalBasic.lean`.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [TauCeti](https://github.com/TauCetiProject/TauCeti). The definition of stable theories is copied from [PaperLib](https://github.com/google-deepmind/formal-papers). All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
