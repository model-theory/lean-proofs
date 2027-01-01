# Short limit models can be isomorphic without tameness

This folder contains a proof in [Lean 4](https://lean-lang.org/) of all theorems and corollaries in the introduction of the paper

> *Short limit models can be isomorphic without tameness*, version 2 of 1 January 2027, <https://model-theory.github.io/papers/P0083/>.

These are Theorems 1.5 and 1.6 and Corollaries 1.7 and 1.8, with the answers to two questions. The last statement of Proposition 4.4 of the paper is included in the first theorem. **The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

An *abstract elementary class* $`\mathbf K`$ is a class of structures with a relation of *strong* substructure that satisfies the axioms of S. Shelah. Let $`\lambda`$ be a cardinal, not smaller than the Löwenheim–Skolem number of $`\mathbf K`$. A model $`N`$ of cardinality $`\lambda`$ is *universal* over a strong substructure $`M`$ of cardinality $`\lambda`$ if every strong extension of $`M`$ of cardinality $`\lambda`$ embeds into $`N`$ over $`M`$. A $`(\lambda, \delta)`$-*limit model* is the union of a continuous chain of length $`\delta`$ of models of cardinality $`\lambda`$ in which every model is universal over the one before it. If $`M`$ is the first model of the chain, then it is a limit model *over* $`M`$. Limit models take the place of saturated models in abstract elementary classes.

J. Beard and M. Mazari-Armida, *On the spectrum of limit models*, Ann. Pure Appl. Logic 176 (2025), [arXiv:2503.11605v3](https://arxiv.org/abs/2503.11605v3), study limit models under the following Hypothesis 4.2, which is called (H) here. The class is stable in $`\lambda`$, and its models of cardinality $`\lambda`$ have amalgamation, joint embedding and no maximal models. For these models there is an independence relation, similar to non-forking in stable theories, with uniqueness, extension, universal continuity and local character. Let $`\kappa_{\ast}`$ be the local character cardinal of this relation. Their Theorem 4.1 says: if (H) holds, $`\mathbf K`$ is $`\aleph_0`$-tame, $`\mathrm{cf}(\delta_1) < \kappa_{\ast}`$ and $`\mathrm{cf}(\delta_1) \ne \mathrm{cf}(\delta_2)`$, then the $`(\lambda, \delta_1)`$-limit model is not isomorphic to the $`(\lambda, \delta_2)`$-limit model. Here $`\theta`$-*tame* means that two Galois types over a model are equal if all their restrictions to sets of cardinality at most $`\theta`$ are equal. Problem 4.15 asks: "Is Theorem 4.1 true without the tameness assumption?"

The limit models with $`\mathrm{cf}(\delta) \ge \kappa_{\ast}`$ are isomorphic to each other if the relation also has non-forking amalgamation, and this does not need tameness (Theorem 3.1 of the article).

In the following, $`\mu`$ is a regular cardinal and $`\lambda`$ is an infinite cardinal.

**Theorem 1.5.** Suppose that $`\lambda^\mu = \lambda`$. There are an abstract elementary class with Löwenheim–Skolem number $`\lambda`$ and an independence relation on its models of cardinality $`\lambda`$ that satisfy (H) and have non-forking amalgamation, such that $`\kappa_{\ast} = \mu^+`$. Any two limit models over the same model $`M`$ of cardinality $`\lambda`$ are isomorphic over $`M`$, whatever their lengths are. Moreover, any two limit models of cardinality $`\lambda`$ are isomorphic.

By **Proposition 4.4**, the class is not $`\theta`$-tame for any $`\theta < \lambda`$.

So the answer to the problem is no. For example, the statement without tameness fails for $`\lambda = 2^{\aleph_0}`$ and the lengths $`\omega`$ and $`\omega_1`$.

**Theorem 1.6.** If (H) holds for some class and some independence relation on its models of cardinality $`\lambda`$, and if $`\mu < \kappa_{\ast}`$, then $`\lambda^\mu = \lambda`$.

Related theorems are known for complete first-order theories (S. Shelah) and for tame classes (S. Vasey, [arXiv:1609.03252v6](https://arxiv.org/abs/1609.03252v6), Theorem 10.8).

**Corollary 1.7.** Let $`\delta_1, \delta_2 < \lambda^+`$ be limit ordinals. There are a class and an independence relation that satisfy (H) in $`\lambda`$, such that $`\mathrm{cf}(\delta_1) < \kappa_{\ast}`$ and some $`(\lambda, \delta_1)`$-limit model is isomorphic to some $`(\lambda, \delta_2)`$-limit model, if and only if $`\lambda^{\mathrm{cf}(\delta_1)} = \lambda`$.

The classes also show that two notions of superstability are different. Suppose that a class is stable in $`\lambda`$ and that its models of cardinality $`\lambda`$ have amalgamation, joint embedding and no maximal models. It has *uniqueness of limit models* in $`\lambda`$ if any two limit models over the same $`M`$ are isomorphic over $`M`$. It is *superstable* in $`\lambda`$ if no type over the last model of a chain as above splits over all earlier models of the chain. W. Boney and S. Vasey, *A survey on tame abstract elementary classes*, [arXiv:1512.00060v4](https://arxiv.org/abs/1512.00060v4), Question 2.3.4, ask whether these two properties are equivalent. Let $`\kappa^{\ast}_\lambda(\mathbf K)`$ be the cardinal that corresponds to $`\kappa_{\ast}`$ with splitting in place of forking. It is defined by W. Boney and M. M. VanDieren, *Limit models in strictly stable abstract elementary classes*, [arXiv:1508.04717v6](https://arxiv.org/abs/1508.04717v6), who conjecture that it is the least regular $`\alpha`$ such that the $`(\lambda, \alpha)`$-limit models are isomorphic to the $`(\lambda, \lambda)`$-limit models.

**Corollary 1.8.** Suppose that $`\lambda^\mu = \lambda`$. There is a class as in the question that has uniqueness of limit models in $`\lambda`$, but that is not superstable in $`\lambda`$. For all regular $`\alpha \le \lambda`$, its $`(\lambda, \alpha)`$-limit models are isomorphic to its $`(\lambda, \lambda)`$-limit models, but $`\kappa^{\ast}_\lambda(\mathbf K) = \mu^+`$.

So the answer to the question of Boney and Vasey is no. For tame classes that have a monster model and are stable in some cardinal, R. Grossberg and S. Vasey proved that the two properties are equivalent if they are required for all sufficiently large cardinals ([arXiv:1507.04223v5](https://arxiv.org/abs/1507.04223v5), Corollary 1.3 and Remark 1.6).

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| abstract elementary classes, their Löwenheim–Skolem numbers, strong embeddings | `AEC`, `AEC.LS`, `AEC.IsStrong`, `AEC.Model` |
| amalgamation, joint embedding, no maximal models | `AEC.Amalgamation`, `AEC.JointEmbedding`, `AEC.NoMaximalModels` |
| Galois types and stability | `AEC.SameType`, `AEC.PointedExt`, `AEC.GaloisType`, `AEC.Stable` |
| tameness | `AEC.TypeOver`, `AEC.GaloisType.restrict`, `AEC.IsTame` |
| universal chains and limit models | `AEC.UniversalOver`, `AEC.IsUniversalChain`, `AEC.IsContinuousChain`, `AEC.IsLimitModel`, `AEC.IsLimitModelOver` |
| uniqueness of limit models | `AEC.UniqueLimitModels` |
| Definition 1.1: independence relations | `AEC.IsTriple`, `AEC.IndependenceRelation` |
| non-forking amalgamation | `AEC.IndependenceRelation.NonforkingAmalgamation` |
| Definition 1.2: (H) | `AEC.IndependenceRelation.SatisfiesH` |
| the local character cardinal $`\kappa_{\ast}`$ | `AEC.IndependenceRelation.localCharacterCardinal` |
| splitting, superstability, the cardinal $`\kappa^{\ast}_\lambda(\mathbf K)`$ | `AEC.Splits`, `AEC.IsSuperstable`, `AEC.splittingCardinal` |
| **Theorem 1.5** and the last statement of Proposition 4.4 | **`P0083.exists_limitModels_all_isomorphic`** |
| the answer to **Question 1.4** | **`P0083.not_forall_short_limitModels_not_isomorphic`** |
| **Theorem 1.6** | **`P0083.power_eq_self_of_lt_localCharacterCardinal`** |
| **Corollary 1.7** | **`P0083.exists_isomorphic_short_limitModels_iff`** |
| **Corollary 1.8** | **`P0083.exists_uniqueLimitModels_not_isSuperstable`** |
| the answer to the question of Boney and Vasey | **`P0083.not_forall_uniqueLimitModels_iff_isSuperstable`** |

The articles state the properties of independence relations, and the definition of splitting, for Galois types. In `Challenge.lean` they are stated for elements of strong extensions, which is shorter and means the same. The files [`Source.lean`](../Formalized/P0083/Source.lean) and [`SourceSplitting.lean`](../Formalized/P0083/SourceSplitting.lean) in `Formalized/P0083` contain the definitions as they stand in the articles, with their numbers. They prove that the answers to the two questions do not change if these definitions are used (`P0083.Source.statement_iff`, `P0083.Source.isSuperstable_iff`).

## The proof in Lean

The main file is [`Formalized/P0083.lean`](../Formalized/P0083.lean); the names below are files in `Formalized/P0083`.

**The example** (`Frame`). Let $`\Lambda`$ be a set of cardinality $`\lambda`$. The structures consist of *marks*, *rows*, *columns* and *readings*. Every mark has a kind, and there are $`\mu`$ kinds. Every column has a mark and an index in $`\Lambda`$. For every row $`x`$ and every mark $`a`$ there are readings of $`x`$ at $`a`$, and each of them has a value $`0`$ or $`1`$ at every column with the mark $`a`$. A group $`G`$ of functions from $`\Lambda`$ to $`\mathbb F_2`$ acts freely and transitively on the readings of $`x`$ at $`a`$, and $`g \in G`$ changes the values at the columns with the index $`u`$ by $`g(u)`$. The group does not contain the constant function $`1`$, but for every $`\xi \in \Lambda`$ it contains the function that is $`0`$ at $`\xi`$ and $`1`$ elsewhere.

If $`N`$ is a strong extension of $`M`$, then every new row $`x`$ *selects* a set of marks of $`M`$, at most one of each kind. If $`x`$ selects $`a`$, then some reading of $`x`$ at $`a`$ has the value $`1`$ at all columns of $`M`$ with the mark $`a`$. Otherwise some reading has the value $`0`$ at all these columns.

1. These structures form an abstract elementary class (`Class`, `Invariance`).
2. Every model of cardinality $`\lambda`$ has a universal extension that can be written down (`Universal`). It contains $`\lambda`$ new rows for every set of marks that a row may select. There are at most $`\lambda`$ such sets, because $`\lambda^\mu = \lambda`$. Amalgamation, joint embedding and stability follow.
3. An element $`c`$ of $`N`$ is independent from $`M`$ over $`B`$ if the marks and rows that belong to $`c`$ lie in $`B`$ or outside of $`M`$, and if those rows outside of $`M`$ select only marks of $`M`$ that lie in $`B`$. If $`c`$ is a column with a mark in $`B`$, then $`c`$ itself and the finitely many rows at which it differs from a column of $`B`$ with the same mark and the same index are among these elements. A new row can select a new mark in every member of a chain of length $`\mu`$. Then its type forks over every member of the chain, and it also splits over every member (`Splitting`). In chains of larger regular length this is impossible, because a row selects at most $`\mu`$ marks. This gives $`\kappa_{\ast} = \mu^+`$ (`Independence`). The property *uniqueness* of this relation is proved in `Uniqueness`, and non-forking amalgamation in `Amalgam`. Since non-forking implies non-splitting, $`\kappa^{\ast}_\lambda(\mathbf K) = \mu^+`$ as well.
4. The marks that a row selects can be seen from $`M`$, but not from $`N`$ alone. A reading that is constantly $`1`$ on the columns of $`M`$ with the mark $`a`$ can be replaced by a reading that has the value $`1`$ only at the columns with one index $`\xi`$. There are at most $`\lambda`$ rows, and so different rows can get different indices. After this change every column has the value $`1`$ for finitely many rows only. So a model is described by its marks, rows and columns and a finite set of rows for every column (`Data`, `Represent`).
5. For a limit model over $`M`$, this description consists of the numbers of its new marks, rows and columns: there are $`\lambda`$ new marks of every kind, $`\lambda`$ new rows for every set of marks of $`M`$ that a row may select, and $`\lambda`$ new columns for every mark, every index and every finite set of rows. The length of the chain does not occur. So two limit models over $`M`$ are isomorphic over $`M`$, and all limit models are isomorphic (`Full`).
6. A set of fewer than $`\lambda`$ elements of $`M`$ contains no column of some index $`\xi`$. Without these columns, a row that selects $`a`$ cannot be distinguished from a row that does not select $`a`$. So the class is not tame (`Tame`).

**Theorem 1.6** is about arbitrary classes. Suppose that $`\mu < \kappa_{\ast}`$ and $`\lambda^\mu > \lambda`$, and let $`\chi`$ be the least cardinal with $`\lambda^\chi > \lambda`$.

7. In some model $`N`$ there are an element $`c`$ and models $`P_\alpha \le Q_\alpha \le P_\beta`$ for all $`\alpha < \beta < \chi`$ such that $`Q_\alpha`$ is universal over $`P_\alpha`$, the type of $`c`$ over $`Q_\alpha`$ does not fork over $`P_\alpha`$, and the type of $`c`$ over $`P_{\alpha+1}`$ forks over $`P_\alpha`$ (`Steps`).
8. Every sequence of length $`\alpha < \chi`$ of elements of $`\Lambda`$ gives a strong embedding of $`P_\alpha`$ into the last model $`W`$ of a fixed chain of length $`\lambda \cdot \chi`$. It extends the embeddings that belong to the initial segments of the sequence (`Tree`).
9. So every sequence of length $`\chi`$ gives a type over $`W`$. Two different sequences give different types: for some submodels $`B \le C`$ of $`W`$, the restriction of one type to $`C`$ forks over $`B`$, and that of the other one does not. There are more than $`\lambda`$ sequences, and this contradicts stability (`Arithmetic`).

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Letters | $`\lambda`$ | `κ`, because `λ` has another meaning in Lean |
| The class | the models of cardinality at most $`\lambda`$ are defined, and the class is extended by a lemma of Shelah | defined for all cardinalities at once; for cardinalities at most $`\lambda`$ the definitions agree (`Represent`) |
| Strong extensions | the conditions (S1) and (S2) | only the condition on the new rows, (S2); it implies (S1) |
| Description of the models | coordinates and codes | combinatorial data |
| Amalgamation, extension property | free amalgams | one lemma on embeddings into the universal extension; free amalgams are used only for non-forking amalgamation |
| Stability | a description of all Galois types | the same lemma |
| The property *uniqueness* of the independence relation | the description of all Galois types | embeddings of the universal extension into itself |
| Existence of limit models | cited from the literature | proved: if every model of cardinality $`\lambda`$ has a universal extension, then there are limit models of all lengths over every model (`Formalized/Common/AECChains.lean`) |
| Theorem 1.6: existence of universal extensions | cited from the literature, where it follows from stability | two steps of the chain in which the type forks, and joint embedding |
| Theorem 1.6: the embeddings in step 8 | the models into which they go are constructed at the same time | they go into one chain that is chosen first |
| Theorem 1.6: the cardinal $`\chi`$ | it is regular | this is not used |

Proposition 4.2 of the paper, the description of all Galois types over a model, is not formalized. The proof in Lean does not need it.

## Libraries

The proof uses only [Mathlib](https://github.com/leanprover-community/mathlib4), which is under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
