# A characterization of NTP₂ theories by singular local character

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorem 1.3 for models, of Theorems 1.4 and 1.5, and of Corollary 1.6 of the paper

> *A characterization of NTP₂ theories by singular local character*, version 4 of 31 December 2026, <https://model-theory.github.io/papers/P0046/>.

**The statements in Lean are those of the paper, where Theorem 1.3 is stated for models only. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the five theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $T$ be a complete theory with monster model $U$, and let $|T|$ be the number of formulas of its language. *Models* are small elementary submodels of $U$, and a *global type* is a complete type over $U$ in finitely many variables. Let $\mu$ be a singular cardinal with $|T| < \mathrm{cf}(\mu)$.

If $T$ is simple, then every type over a set $A$ does not divide over some subset of $A$ of size at most $|T|$. This is called local character. I. Kaplan and P. Simon, *Some NIP-like phenomena in NTP₂*, [arXiv:1707.05087v2](https://arxiv.org/abs/1707.05087v2), prove a weaker property for NIP theories. If $A$ is a set of size $\mu$, then every type over $A$ does not divide over some subset of $A$ of size less than $\mu$. If $M$ is a model of size $\mu$, then every type over $M$ is finitely satisfiable in some model $N \preccurlyeq M$ of size less than $\mu$, and so it does not fork over $N$ (Theorem 5.1). The NTP₂ theories include all simple theories and all NIP theories. Kaplan and Simon ask the following questions.

* **Question 5.2.** Let $T$ be NTP₂. Is it true that every type over a model $M$ of size $\mu$ does not fork over some model $N \preccurlyeq M$ of size less than $\mu$, and that every type over a set $A$ of size $\mu$ does not divide over some subset of $A$ of size less than $\mu$?
* **Question 5.7.** Let $T$ be NTP₂, and let $p$ be a global type that does not fork over a model $M$ of size $\mu$. Is there a model $N \preccurlyeq M$ of size less than $\mu$, or at least a model $N \preccurlyeq U$ of size less than $\mu$, such that $p$ does not fork over $N$? A weaker version of the question is about types $p$ that are finitely satisfiable in $M$.
* **Question 5.8.** Let $T$ be NIP, and let $p$ be a global type that is invariant over a model $M$ of size $\mu$. Is there a model $N$ of size less than $\mu$, inside $M$ or at least inside $U$, such that $p$ is invariant over $N$?

For simple theories the answers to the first two questions are yes, because dividing has local character and forking is transitive. For NIP theories Kaplan and Simon prove the weaker version of Question 5.7 (Corollary 5.4). They say that the answer to the first version is not known even for NIP theories.

The answers to all questions are yes, and there is a converse.

* **The answer to Question 5.7** (Theorem 1.3 of the paper, for models). If $T$ is NTP₂ and the global type $p$ does not fork over a model $M$ of size $\mu$, then $p$ does not fork over some model $N \preccurlyeq M$ of size less than $\mu$.
* **The answer to Question 5.2.** Both statements are true in all NTP₂ theories.
* **The answer to Question 5.8** (Corollary 1.6). If $T$ is NIP and the global type $p$ is invariant over a model $M$ of size $\mu$, then $p$ is invariant over some model $N \preccurlyeq M$ of size less than $\mu$.
* **A characterization of NTP₂ theories** (Theorem 1.4). For every singular cardinal $\mu$ with $|T| < \mathrm{cf}(\mu)$, the theory $T$ is NTP₂ if and only if one of the following statements is true, and then all of them are true: the answer to Question 5.7; its weakest version, in which $p$ is finitely satisfiable in $M$ and $N$ need not be contained in $M$; the two statements in Question 5.2. It is enough to know one of them for types in a single variable.
* **Theories that are not NTP₂** (Theorem 1.5). If $T$ is not NTP₂, then there is a formula $\varphi(x; y)$, where $x$ is a single variable, such that for every cardinal $\mu > |T|$, regular or singular, there are a model $M$ of size $\mu$ and a global type $p$ that is finitely satisfiable in $M$ with the following property. For every set $B \subseteq U$ of size less than $\mu$, some formula $\varphi(x; b)$ belongs to $p$ and divides over $B$. If $B \subseteq M$, then one can choose $b$ in $M$.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Section 2.1: monster models | `P0046.IsMonster` |
| Section 2.3: dividing and forking | `P0046.SameTypeOver`, `P0046.Divides`, `P0046.Forks` |
| Section 2.4: NTP₂ theories and NIP theories | `P0046.IsNTP2`, `P0046.IsNIP` |
| Global types that do not fork, are finitely satisfiable, or are invariant | `P0046.GlobalType`, `P0046.GlobalType.DoesNotForkOver`, `P0046.GlobalType.IsFinitelySatisfiableIn`, `P0046.GlobalType.IsInvariantOver` |
| **Theorem 1.3** for models: the answer to Question 1.2 | **`P0046.exists_smaller_model_nonforking`** |
| The answer to **Question 1.1** | **`P0046.localCharacter_over_models_and_sets`** |
| **Corollary 1.6** | **`P0046.exists_smaller_model_invariant`** |
| Statements (ii) to (v) of Theorem 1.4 | `P0046.LocalCharacterForGlobalTypes`, `P0046.LocalCharacterForCoheirs`, `P0046.LocalCharacterOverModels`, `P0046.LocalCharacterOverSets` |
| **Theorem 1.4** | **`P0046.isNTP2_tfae`** |
| **Theorem 1.5** | **`P0046.exists_type_that_divides`** |

Questions 1.1 and 1.2 of the paper are Questions 5.2 and 5.7 of Kaplan and Simon.

## The proof in Lean

The main file is [`Formalized/P0046.lean`](../Formalized/P0046.lean); the names below are files in `Formalized/P0046`. Let $T$ be NTP₂ in steps 1 to 5.

1. **Forking over models.** Forking over a model is the same as dividing over it, and nonforking has the left extension property (`Conjugates`, `StrictLimits`; A. Chernikov and I. Kaplan). Nonforking over models satisfies the chain condition (`ChainCondition`; I. Ben Yaacov and A. Chernikov), and nonforking types over models can be amalgamated (`Amalgamation`; P. Simon).
2. **Patterns of formulas.** A. Chernikov proved that NTP₂ theories are *resilient*: let $`(e_i)_{i \in \mathbb{Z}}`$ be an indiscernible sequence, and let $`(f_j)_{j \in \mathbb{N}}`$ be a sequence with $f_0 = e_0$ that is indiscernible over all $e_i$ with $i \ne 0$; if the formulas $`\varphi(x; e_i)`$ are consistent, then so are the formulas $`\varphi(x; f_j)`$. Chernikov's formal proof is copied to `Formalized/Vendor/NTP2Resilience`, and `Formalized/Common/ResilienceTransfer.lean` extends it to languages and models of all sizes. It gives bounds for two kinds of patterns. In the first one, finitely many formulas $`\varphi(x; b_i)`$ have a common solution, and each of them $`k`$-divides over the parameters of the others (`RowPattern`). In the second one, there are tuples $a_0, \dots, a_{r-1}$ and, for every set $K$ of indices, a formula $`\varphi(x; b_K)`$ that is true for all $a_j$ with $j \in K$ and $`k`$-divides over all $a_j$ with $j \notin K$ (`IndiscernibleRows` and `SetsPattern` in `Formalized/Common`).
3. **Types over sets** (`Selection`, `TypesOverSets`). Suppose that a type over $A$ divides over all subsets of $A$ of size less than $\mu$. Since $|T| < \mathrm{cf}(\mu)$, one formula $\varphi(x; y)$ and one number $k$ are enough for all these subsets. Since $\mu$ is singular, one can choose arbitrarily many formulas $`\varphi(x; b_i)`$ in the type such that each of them $`k`$-divides over the parameters of all others. This contradicts step 2. For a type over a model $M$ one takes a model $N \preccurlyeq M$ that contains the subset, and uses step 1.
4. **Global types** (`SmallParts`, `Sequence`). Let $p$ be a global type that does not fork over $M$. In the same way, with the second kind of patterns, one finds for every set $A$ of size $\mu$ a model $N \preccurlyeq M$ of size less than $\mu$ such that no formula in $p$ with parameters from $A$ forks over $N$. It is enough to do this for the set $A$ that consists of $M$ and of a Morley sequence of $p$ over $M$: this uses the amalgamation in step 1, and again the second kind of patterns.
5. **Invariant types** (`NIP`). In an NIP theory a global type is invariant over a model if and only if it does not fork over it.
6. **Theories that are not NTP₂** (`Formalized/Common/NTP2OneVariable.lean`, `FinsetArray`, `TypesTP2`). There is a formula $\varphi(x; y)$ with the tree property of the second kind such that $x$ is a single variable (A. Chernikov). In a language with Skolem functions, take an array for it with $\mu$ rows. The model $M$ is generated by the first entries of the rows and by solutions of the first formulas in finitely many rows, and $p$ is a limit of these solutions along an ultrafilter. A small subset of $M$ depends on few rows only, and the first formulas of all other rows divide over it. For small sets that are not contained in $M$ one uses additional rows and the pigeonhole principle.

The definitions of forking, of NTP₂ and NIP theories, of global types and of monster models in the library are in `Formalized/Common` (`Forking`, `IndependenceProperty`, `InvariantTypes`, `Monster`). They are more general than those in `Challenge.lean`: dividing and forking are defined in every structure, by means of elementary extensions. `Solution.lean` proves that this makes no difference in a monster model.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Theorem 1.3 | for a set $A$, and the smaller set is a subset of $A$ | for a model $M$, and the smaller set is a model $N \preccurlyeq M$ |
| Theorems on NTP₂ theories that the proof needs | cited | proved. The theorem on resilience is a copy of the formal proof by A. Chernikov |
| Forking over a model is dividing | cited; the proof of Chernikov and Kaplan uses their broom lemma | another combinatorial lemma (`Conjugates`) |
| Patterns with a formula $`\varphi(x; b_K)`$ for every set $K$ of indices | the formula implies a disjunction of formulas that divide. The contradiction comes from a theorem of Kaplan and Simon (their Theorem 4.4) | for one formula that divides. A bound for the size is proved from resilience; the proof follows that of their Theorem 4.4 |
| The array in step 6 | any two formulas in a row are inconsistent. New function symbols give the solutions, and the rows become indiscernible by a compactness argument | for some number $k$, no $k$ formulas in a row have a common solution. The rows are mutually indiscernible from the beginning, only the Skolem functions of the language are added, and the solutions are limits of values of these functions |

The examples in Section 7 of the paper are not formalized. They show that the conditions on $\mu$ cannot be omitted, and that the corresponding statements on finite satisfiability and on invariant types are not true in the theory of the random graph.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) (saturated structures and complete types), [PaperLib](https://github.com/google-deepmind/formal-papers) (the definition of indiscernible sequences, Ramsey's theorem, and definable and algebraic closure) and a copy of the files of [ntp2-resilience](https://github.com/archernikov/ntp2-resilience) by A. Chernikov that prove that NTP₂ theories are resilient. The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. Parts of other files of TauCeti and PaperLib are copied to `Formalized/Vendor`, and so are the files of ntp2-resilience. All of them are under the Apache License 2.0.

One file that is loaded with the proof, `Formalized/Common/MorleySequence.lean`, is not used by the theorems above. It contains only two definitions.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean, except for the copied files, was written by AI agents as well, and so were the statement file and this text. The files that are copied from ntp2-resilience were written by another AI agent, according to the metadata of that project. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
