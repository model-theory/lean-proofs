# Randomly generically stable Keisler measures are generically stable

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the first main theorem, 1.3, of the paper

> *Randomly generically stable Keisler measures are generically stable*, version 1 of 26 December 2026, <https://model-theory.github.io/papers/P0140/>.

**The statement in Lean is that of the paper, for theories with one sort. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the theorem and all definitions that it needs beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly this statement ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $T$ be a complete theory in classical or continuous logic, let $\mathcal{U}$ be a monster model of $T$, and let $M$ be a small elementary submodel. A *global Keisler measure* $\mu$ is a regular Borel probability measure on the space of the types over $\mathcal{U}$ in a finite tuple $x$ of variables. It is a *frequency interpretation measure* over $M$ if it is definable over $M$ and long random samples approximate it uniformly: for every formula $\varphi(x, y)$, the expected value of

$$\sup_b \left| \frac{\varphi(x_1, b) + \dots + \varphi(x_n, b)}{n} - \mu(\varphi(x, b)) \right|$$

with respect to the Morley power $\mu^{(n)}(x_1, \dots, x_n)$ tends to $0$. For types this is the same as generic stability.

The *randomization* $T^R$ of $T$ is a theory of continuous logic whose models consist of random elements of models of $T$. It has a formula $\mathbb{E}[\varphi]$, the expected value of $\varphi$, for every formula $\varphi$ of $T$. A global type of $T^R$ *extends* $\mu$ if the value of $\mathbb{E}[\varphi(x, b)]$ at this type is $\mu(\varphi(x, b))$, for all formulas $\varphi(x, y)$ of $T$ and all $b$ in $\mathcal{U}$. The measure $\mu$ is *randomly generically stable* over $M$ if, for some probability space $\Omega$ without atoms, some global type of $T^R$ extends $\mu$ and is generically stable over the set $M^\Omega$ of the random elements of $M$. This notion is due to K. Khanaki ([arXiv:2605.15870v5](https://arxiv.org/abs/2605.15870v5), Definition 3.1).

G. Conant, K. Gannon and J. E. Hanson, *Generically stable Keisler measures*, [arXiv:2608.24605v2](https://arxiv.org/abs/2608.24605v2), proved that a definable measure is a frequency interpretation measure if and only if its *canonical* extension is generically stable (Theorem 1.1). They call such measures generically stable, and ask in Question 6.5: "Suppose $\mu \in \mathfrak{M}_x(\mathcal{U})$ is rgs over $M \prec \mathcal{U}$. Is $\mu$ generically stable over $M$?" Here rgs stands for randomly generically stable. This is a positive form of Question 3.9 of Khanaki, who asks whether there is an rgs measure whose canonical extension is not generically stable. It was known that the answer is yes for types (Khanaki, Proposition 3.5). In Section 6.3 of this version, Conant, Gannon and Hanson report that a query to an AI system had resulted in a proposed proof of a positive answer. They had not fully checked it, they do not present it, and they left the question open. As far as we know, this proof has not been published.

The answer is yes.

* **The theorem.** Let $M$ be a small subset of the monster model $\mathcal{U}$, and let $\mu$ be a global Keisler measure that is randomly generically stable over $M$. Then $\mu$ is definable over $M$, and it is a frequency interpretation measure over $M$.

With Theorem 1.1 of Conant, Gannon and Hanson it follows that there is no measure as in Khanaki's question. Their theorem is not formalized.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| structures and formulas of continuous logic, monster models | `ContinuousLogic.Structure`, `ContinuousLogic.Formula`, `ContinuousLogic.IsMonster` |
| global Keisler measures, definable measures (Section 1) | `ContinuousLogic.KeislerMeasure`, `KeislerMeasure.IsDefinable` |
| Morley powers, frequency interpretation measures (Section 2.2, Definition 2.1) | `KeislerMeasure.morleyPow`, `KeislerMeasure.IsFim` |
| generically stable types (Section 1) | `GlobalType.IsGenericallyStable` |
| the structure of random elements, the formulas $\mathbb{E}[\varphi]$ (Section 2.4) | `ContinuousLogic.RandomElement`, `Formula.expect` |
| randomly generically stable measures (Definition 1.1 (i)) | `P0140.IsRandomlyGenericallyStable` |
| **Theorem 1.3** | **`P0140.rgs_implies_fim`** |

The definitions differ from those in the literature in some points that do not change the notions: for example, the values of formulas are real numbers and need not lie in $[0, 1]$, and the structure of random elements is not completed. All of them are listed in [`formalization.yaml`](formalization.yaml), with the reasons. Two theorems in the library, which the theorem above does not use, confirm the definition of frequency interpretation measures. By `P0140.isFim_iff` in [`Formalized/P0140/Original.lean`](../Formalized/P0140/Original.lean) it is equivalent to the usual definition, by which there are formulas $\theta_n(x_1, \dots, x_n)$ over $M$ whose values with respect to $\mu^{(n)}$ tend to $1$ and whose realizations approximate $\mu$ uniformly. And `P0140.isFimClassical_of_isRandomlyGenericallyStable` in [`Formalized/P0140.lean`](../Formalized/P0140.lean) states the result for classical structures with classical formulas.

## The proof in Lean

The main file is [`Formalized/P0140.lean`](../Formalized/P0140.lean); it begins with a description of the proof. The names below are files in `Formalized/P0140` and in `Formalized/Common/ContinuousLogic`. Let $p$ be a type over a monster model of the randomization that extends $\mu$ and is generically stable over $M^\Omega$.

1. **Morley sequences** (`GenericallyStable`). Long Morley sequences in $p$ approximate $p$ uniformly. This follows from the definition by compactness.
2. **Random elements** (`Samples`). By elementarity, finitely many members of a Morley sequence can be replaced by random elements of $\mathcal{U}$ with finitely many values.
3. **Cells** (`P0140/Cells`, `P0140/Mean`). These random elements divide the probability space into finitely many events, the *cells*, on which all of them are constant. For every cell, $p$ determines a conditional expected value. So $\mu$ is a convex combination of finitely additive probability measures $\nu_s$ on the tuples from $\mathcal{U}$, one for each cell $s$. For most cells, $\nu_s$ is approximated uniformly by the average over finitely many points of $\mathcal{U}$. To see this, step 1 is applied to formulas with a random sign.
4. **Samples on the cells** (`P0140/Sampling`, `P0140/Walk`). For most cells $s$, random samples from $\nu_s$ approximate $\nu_s$. After a symmetrization, the variables of a sample are replaced one after the other by the points of step 3.
5. **Convex combinations** (`P0140/Mixture`, `P0140/ErrorBound`). A random sample from a convex combination is a mixture of samples from the single measures, and the number of the elements that belong to a cell is close to its expected value. So the expected error of long samples from the convex combination is small.
6. **Definability** (`P0140/Definable`, `Invariant`). By step 3 the function $b \mapsto \mu(\varphi(x, b))$ is a uniform limit of formulas over $\mathcal{U}$. It is invariant under the automorphisms of $\mathcal{U}$ that fix $M$, because they act on the random elements. So it is a uniform limit of formulas over $M$.
7. **Morley powers** (`P0140/Link`). Therefore the Morley powers of $\mu$ are defined, and they agree with the powers of the finitely additive measure of step 3 at the functions that occur.

### Where the proof leaves the paper

The idea is the same.

| | In the paper | In Lean |
|---|---|---|
| What a cell defines (Section 4) | a Keisler measure, which is shown to be definable over $M$ (Corollary 4.4) | a finitely additive probability measure on the set of all tuples from $\mathcal{U}$. All bounded functions can be integrated, and no question of measurability arises |
| Samples on the cells (Lemma 4.5) | the Morley powers of the measures on the cells are compared with those of $p$ | the variables are replaced by points one after the other (step 4) |
| $\mu$ is definable over $M$ (Corollary 4.4) | the approximations are formulas over $M$ | the approximations are formulas over $\mathcal{U}$, and $\mu$ is invariant (step 6) |

The random signs in step 3 are taken from the proof of Theorem 3.4 of Conant, Gannon and Hanson, as in the paper.

The paper contains more. By Corollary 1.4 the randomly generically stable measures, the frequency interpretation measures and the self-averaging measures are the same; the paper uses Theorem 1.1 of Conant, Gannon and Hanson for this. Corollary 1.5 is about Morley products and dependent measures. Theorem 1.6 characterizes generically stable measures by an order property. None of this is formalized. The theorem is about given monster models. That every structure of continuous logic has an elementary map to a monster model is a standard fact, which is not proved here.

## Libraries

The proof uses only [Mathlib](https://github.com/leanprover-community/mathlib4). The files that belong to classical logic, `P0140/Classical.lean`, `Common/ContinuousLogic/Classical.lean` and those that they load, are not used by the theorem. Some of them use [TauCeti](https://github.com/TauCetiProject/TauCeti), and `Formalized/Vendor` contains four lemmas that are copied from a later version of it. Both projects are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statement says what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
