# Normal generators of perfect groups definable in o-minimal structures

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorem E of the paper

> A. Conversano, *Definable rank, o-minimal groups, and Wiegold's problem*, 2023, to appear in Israel J. Math., [arXiv:2307.12474v2](https://arxiv.org/abs/2307.12474v2).

**The theorem is due to A. Conversano.** Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The statement in Lean is that of the paper. The proof is a different one**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the two theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A group is *perfect* if it is equal to its commutator subgroup. J. Wiegold asked whether every finitely generated perfect group is the normal closure of one element. The paper studies an analogue for groups that are definable in an o-minimal structure, for example for groups of matrices over the real numbers that are given by polynomial equations and inequalities. In the place of all normal subgroups there are the definable ones, and there is no condition in the place of "finitely generated": let $`G`$ be a perfect group that is definable in an o-minimal structure. Is there an element of $`G`$ that lies in no proper definable normal subgroup of $`G`$? The paper calls such an element a *normal generator* of $`G`$ (Definition 1.2).

* **The answer is yes.** Every perfect group that is definable in an o-minimal structure has a normal generator.
* **A more general statement.** It is enough that $`G`$ has no proper definable normal subgroup $`N`$ for which $`G/N`$ is commutative.

Some hypothesis of this kind is needed. Every finite group is isomorphic to a group that is definable in any given o-minimal structure. In a group with four elements in which $`x^2 = 1`$ for all $`x`$, every element lies in a proper subgroup. This subgroup is normal, because the group is commutative, and it is definable, because it is finite. This is proved in Lean as well, in [`Formalized/P0068/Sanity.lean`](../Formalized/P0068/Sanity.lean).

The answer to the question of Wiegold itself is no. This is Theorem A of L. Chen and Y. Lodha, *The Wiegold problem and free products of left-orderable groups*, 2025, [arXiv:2510.26073v2](https://arxiv.org/abs/2510.26073v2).

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| O-minimal structures | `IsOMinimal` |
| Definable groups, always with parameters | `P0068.DefinableGroup` |
| Definable subgroups | `P0068.DefinableSubgroup` |
| **Theorem E**, with Definition 1.2 | **`P0068.exists_normal_generator_of_isPerfect`** |
| The more general statement (not in the paper) | `P0068.exists_normal_generator_of_no_commutative_quotient` |

Perfect groups are defined in Mathlib: the group is equal to its commutator subgroup.

The other theorems of the paper, on the definable rank of definable groups, are not formalized.

## The proof in Lean

The main file is [`Formalized/P0068.lean`](../Formalized/P0068.lean). In this description all normal subgroups are definable. Three facts on a definable group are used: if two definable subgroups $`H \subseteq K`$ have the same dimension, then $`H`$ has finite index in $`K`$; a definable subgroup of finite index has the dimension of the whole group; and there is no infinite descending chain of definable subgroups. They were proved for the entry [P0109](../P0109/README.md) (`Formalized/P0109/General/OMinimal/Components.lean`).

* **Maximal normal subgroups exist** ([`Formalized/P0068/Maximal.lean`](../Formalized/P0068/Maximal.lean)). Let $`N`$ be a proper normal subgroup, and let $`K`$ be a proper normal subgroup of the largest dimension that contains $`N`$. If $`K`$ has finite index in $`G`$, then among the proper normal subgroups that contain $`K`$ there is one of the least index, and it is maximal. Otherwise let $`B \supseteq K`$ be a proper normal subgroup. It has the same dimension as $`K`$, so $`B/K`$ is finite, and the centralizer of $`B/K`$ in $`G/K`$ has finite index. Its preimage in $`G`$ has the same dimension as $`G`$. This is more than the dimension of $`K`$, so the preimage is $`G`$. In other words, $`B/K`$ lies in the centre of $`G/K`$. So the preimage of this centre contains every such $`B`$. It is not $`G`$, because $`G/K`$ is not commutative. So it is maximal.
* **There are only finitely many** ([`Formalized/P0068/Normal.lean`](../Formalized/P0068/Normal.lean)). Let $`A`$, $`B`$ and $`C`$ be three different maximal normal subgroups. Then $`AC = BC = G`$. If $`(A \cap B)C`$ were not $`G`$, then $`A \cap B \subseteq C`$. But $`A \cap B`$ contains all commutators of elements of $`A`$ with elements of $`B`$, so $`G/C`$ would be commutative. Hence $`(A \cap B)C = G`$. In the same way one sees that no maximal normal subgroup contains an intersection of finitely many others. By the chain condition some intersection of finitely many of them is the smallest one, and so there are no others.
* **An element outside of all of them** ([`Formalized/P0068/Normal.lean`](../Formalized/P0068/Normal.lean)). Let $`x`$ lie outside of the maximal normal subgroups $`A_1, \dots, A_k`$, and let $`A`$ be another one. There is an element $`y`$ in $`A_1 \cap \dots \cap A_k`$ that does not lie in $`A`$. Then $`x`$ or $`xy`$ lies outside of all $`k + 1`$ subgroups. So there is an element outside of all maximal normal subgroups, and it lies in no proper normal subgroup.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The element | is found explicitly | is only shown to exist |
| The structure of definable groups | For a definably connected group without solvable radical: modulo the centre it is a direct product of definably simple groups, and the normal generator is made of elements of different prime orders in the factors. In general one passes to the quotient by the solvable radical | is not used |
| Groups that are not definably connected | The finite quotient by the smallest definable subgroup of finite index has a normal generator; it is combined with one for a definably connected quotient, with a finite subgroup that meets all cosets | are not a separate case |
| What is used of o-minimality | the facts on definably simple groups and on the radical | dimension, and the three facts above |

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers), among other things for the cell decomposition and the dimension of definable sets in o-minimal structures. The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. Files of a later version of TauCeti are copied to `Formalized/Vendor`. All of them are under the Apache License 2.0. The files on definable sets in `Formalized/Common` and `Formalized/P0109` were written for other entries of this repository.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
