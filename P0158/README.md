# Dp-minimal theories have VC-density one

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the two main theorems, 1.2 and 1.3, of the paper

> *Dp-minimal theories have VC-density one*, version 1 of 1 January 2027, <https://model-theory.github.io/papers/P0158/>.

Theorem 1.2 answers a question of I. Kaplan, A. Onshuus and A. Usvyatsov on dp-minimal theories. Theorem 1.3 **answers a part of a more general question**, which is [problem P0158](https://model-theory.github.io/problems/P0158/) of the collection *Open problems in model theory*: if a partial type has dp-rank at most $n$, does every formula have VC-density at most $n$ with respect to it? The part is the case $n = 1$ in theories without the independence property, and there the answer is yes. **The question is open** for $n \ge 2$, also in theories without the independence property, and for $n = 1$ in theories with the independence property.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the five theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $\varphi(x; y)$ be a first-order formula, where $x$ and $y$ are finite tuples of variables, and let $B$ be a finite set of $`y`$-tuples in a model of a theory $T$. The *type* of an $`x`$-tuple $a$ over $B$ in the formula $\varphi$ is given by the set $`\{b \in B : \varphi(a; b)\}`$. The *VC-density* of $\varphi$ is the infimum of all real numbers $r \ge 0$ for which there is a constant $C$ such that there are at most $C \cdot |B|^r$ types over $B$ in the formula $\varphi$, for every finite nonempty set $B$. For example, in an infinite linear order the formula $x < y$ has VC-density $1$, and the formula $`x_1 = y \lor x_2 = y`$ has VC-density $2$. If $p(x)$ is a partial type, then one can count only the types that are consistent with $p$, and this gives the VC-density of $\varphi$ *with respect to* $p$.

The *dp-rank* of $p$ is at most $n$ if there are no formulas $\varphi_0(x; y_0), \dots, \varphi_n(x; y_n)$ and tuples $b_{i,j}$, for $i \le n$ and $j < \omega$, such that for every function $\eta$ from $0, \dots, n$ to $\omega$ some realization of $p$ satisfies $\varphi_i(x; b_{i,j})$ exactly for $j = \eta(i)$. So a realization of $p$ cannot be related to $n + 1$ independent sequences. A theory is *dp-minimal* if the partial type $x = x$ in a single variable $x$ has dp-rank at most $1$. Examples are the theories of dense linear orders, of the field of $`p`$-adic numbers and of algebraically closed valued fields.

Kaplan, Onshuus and Usvyatsov, *Additivity of the dp-rank*, Trans. Amer. Math. Soc. 365 (2013), [arXiv:1109.1601v2](https://arxiv.org/abs/1109.1601v2), Question 5.6, ask: "Does every dp-minimal theory have $`VC^*`$-density 1?" Here the star stands for the way of counting that is described above.

**Theorem 1.2.** Let $T$ be a complete dp-minimal theory, and let $\varphi(x; y)$ be a formula, where $x$ is a single variable. Then $\varphi$ has VC-density at most $1$. In other words, for every $\varepsilon > 0$ there is a constant $C$ such that there are at most $C \cdot |B|^{1 + \varepsilon}$ types over $B$ in the formula $\varphi$, for every finite nonempty set $B$.

So the answer is yes. The same is true for finitely many formulas together, as Kaplan, Onshuus and Usvyatsov define the VC-density, and $1$ is the best bound if $T$ has an infinite model.

**Theorem 1.3.** Let $T$ be a complete theory without the independence property, let $p(x)$ be a partial type of dp-rank at most $1$, where $x$ is a tuple of any length, and let $\varphi(x; y)$ be a formula. Then $\varphi$ has VC-density at most $1$ with respect to $p$. More precisely, for every real number $r > 1$ there are a finite part $p_0$ of $p$ and a constant $C$ such that at most $C \cdot |B|^r$ types over $B$ in the formula $\varphi$ are consistent with $p_0$, for every finite nonempty set $B$.

Dp-minimal theories do not have the independence property, so Theorem 1.2 is a special case. The partial type can also belong to a tuple of variables, for example to the points on a given curve over an algebraically closed field.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| the traces of Section 1.1, that is, the types over $B$ in one formula, and those that are consistent with a partial type | `Formula.typeOver`, `Formula.typesOver` |
| VC-density, also with respect to a partial type (Sections 1.1 and 1.2) | `Theory.HasVCExponentOn`, `Theory.vcDensityOn` |
| dp-rank, and dp-minimal theories (Section 1.2) | `Theory.DpRankLE` |
| theories without the independence property, NIP (Section 1.2) | `Formula.HasIndependencePropertyAt`, `Theory.HasIndependenceProperty`, `Theory.IsNIP` |
| **Theorem 1.2**, the answer to Question 1.1 | **`P0158.vcDensity_le_one_of_dpMinimal`** |
| finitely many formulas together (Section 1.2) | `P0158.exists_card_types_le_of_dpMinimal` |
| $1$ is the best bound (Section 1.2) | `P0158.iSup_vcDensity_eq_one_of_dpMinimal` |
| **Theorem 1.3**, first sentence, the answer to a part of Question 1.4 | **`P0158.vcDensity_le_one_of_dpRank_le_one`** |
| **Theorem 1.3**, second sentence | **`P0158.exists_finite_part_of_dpRank_le_one`** |

The paper writes $F(x; w)$ for the formula and counts the sets $`\{a \in V : F(a; w)\}`$ for a finite set $V$ of $`x`$-tuples. So its $w$, $x$ and $V$ are $x$, $y$ and $B$ here. It works in a monster model of $T$, and it defines the dp-rank with indiscernible sequences: of any $n + 1$ mutually indiscernible sequences one stays indiscernible if a realization of $p$ is added to the parameters. In Lean the conditions are required in all models of $T$, and the dp-rank is defined with formulas, as above. For complete theories this is the same. [`Solution.lean`](Solution.lean) proves this for the VC-density and for dp-rank at most $1$.

### What others have proved

* **The converse.** A theory is dp-minimal if every formula $\varphi(x; y)$ with a single variable $x$ has a VC-density less than $2$. This is due to A. Dolich, J. Goodrick and D. Lippel, [arXiv:0910.3189v2](https://arxiv.org/abs/0910.3189v2), Section 3; see M. Aschenbrenner, A. Dolich, D. Haskell, D. Macpherson and S. Starchenko, [arXiv:1109.5438v1](https://arxiv.org/abs/1109.5438v1), Corollary 5.13. In general a partial type has dp-rank at most $n$ if all formulas have VC-density at most $n$ with respect to it (Kaplan, Onshuus and Usvyatsov, Theorem 5.4).
* **Indiscernible sequences.** The answer to the general question is yes for all $n$ and in all theories if $B$ runs only over the finite subsets of sequences that are indiscernible over the parameters of $p$ (Kaplan, Onshuus and Usvyatsov, Theorem 5.4; V. Guingona and C. D. Hill, [arXiv:1108.2554v4](https://arxiv.org/abs/1108.2554v4), Theorem 1.7).
* **Special dp-minimal theories.** For several kinds of dp-minimal theories more is known: every formula $\varphi(x; y)$ has VC-density at most $|x|$, the length of the tuple $x$. This is true for weakly quasi-o-minimal theories (Aschenbrenner et al., Corollary 5.8 and Theorem 6.8), for algebraically closed valued fields and variables of the field sort (S. Basu and D. Patel, [arXiv:1804.06429v3](https://arxiv.org/abs/1804.06429v3), Corollary 1), for infinite trees, viewed as ordered sets (A. Bobkov, [*VC-density for trees*](https://doi.org/10.1007/s00153-018-0652-1), Arch. Math. Logic 58 (2019)), for dp-minimal one-based groups (Y. Halevi and D. Palacín, [arXiv:1712.04503v3](https://arxiv.org/abs/1712.04503v3), Theorem 3.7), for VC-minimal theories (the entry [P0052](../P0052/README.md); for $|x| = 1$ see Aschenbrenner et al., page 20, and for $|x| = 2$ Guingona, [arXiv:1409.8060v1](https://arxiv.org/abs/1409.8060v1), Theorem 1.4), and for theories that stay NIP when any unary predicates are added (the entry [P0153](../P0153/README.md); for nowhere dense classes of finite graphs see also M. Pilipczuk, S. Siebertz and S. Toruńczyk, [arXiv:1705.09336v2](https://arxiv.org/abs/1705.09336v2), Theorem 4(1)). In the field of $`p`$-adic numbers the bound $2|x| - 1$ is known (Aschenbrenner et al., Theorem 1.2), and in its reduct to the linear structure the bound $|x|$, by a theorem of Bobkov; see A. Anderson, [arXiv:2104.07769v2](https://arxiv.org/abs/2104.07769v2), Section 6. In dp-minimal ordered groups without further structure the formulas with a single variable $x$ have VC-density at most $1$ (R. Farré, [arXiv:1706.05471v1](https://arxiv.org/abs/1706.05471v1), Proposition 4.4).
* **The partial type $x = x$ in other theories.** The answer to the general question is also yes for this partial type in all one-based groups (Halevi and Palacín, Theorem 3.7) and, if $x$ is a single variable, in ordered abelian groups with bounded regular rank (Farré, Theorem 8.3).

Whether the results of this entry are new is not known.

### What is open

The general question is Question 1.4 of the paper. It is open for $n \ge 2$, also in theories without the independence property, and for $n = 1$ in theories with the independence property. In theories without the independence property there is a bound for the VC-density that depends only on the dp-rank, but it is much larger than the dp-rank; see another paper of the same project, *VC-density is bounded in terms of dp-rank*, <https://model-theory.github.io/papers/P0051/>.

Guingona and Hill (Open Question 1.3) and Guingona (Open Question 1.1) ask the same with the bound $C \cdot |B|^n$ in the place of the infimum. Then the answer is no, already for dp-minimal theories and two single variables $x$ and $y$: see the entry [P0050](../P0050/README.md). So the number $\varepsilon$ in Theorem 1.2 cannot be omitted.

## The proof in Lean

The main file is [`Formalized/P0158.lean`](../Formalized/P0158.lean); the names below are files in `Formalized/P0158`. The proof is by contradiction. Suppose that Theorem 1.3 is false for some $p$, some formula $\varphi(x; y)$ and some exponent $r > 1$. Everything takes place in one saturated model of $T$. One may assume that the language is countable (`GridRank`, `Sublang`, `Final`).

1. **A random pair of points** (`Monomials`, `Count`, `Pair`, `PairBad`, `PairGraph`). By assumption there are finite sets $B$ of $`y`$-tuples and finite sets $W$ of realizations of finite parts of $p$ with different types over $B$, such that $W$ is too large. By linear algebra there are then more than $|B|^{2 - \xi}$ pairs of points of $B$, for some $\xi < 1$, such that all four combinations of truth values of $\varphi$ at the two points occur in $W$. One chooses such a pair $(X, Y)$ at random, with a distribution that maximizes a certain combination of entropies. Then there are numbers $\lambda < 1$ and $C$ such that $I(J; Y) \le \lambda I(J; X) + (1 + C) I(J; Y | X)$ for every random variable $J$, where $I$ is the mutual information. So $X$ and $Y$ have little information in common.
2. **Witnesses** (`Degenerate`, `Nets`, `TestNets`, `Witnesses`, `Stage`, `Stages`, `StagesExist`). For every pair one chooses four elements $`Z_{st}`$ of $W$, for $`s, t \in \{0, 1\}`$, such that $`\varphi(Z_{st}; X)`$ has the truth value $s$ and $`\varphi(Z_{st}; Y)`$ has the truth value $t$. By the minimax theorem this can be done at random in such a way that every formula with fixed parameters distinguishes them only with a small probability.
3. **The limit** (`Skolem`, `NetTable`, `Frame`, `Limit`, `Realize`, `Base`). This gives a sequence of finite probability spaces, with larger and larger sets $B$. Countably many formulas about the random elements that are very likely for almost all members of the sequence, with respect to an ultrafilter, can be realized together in the saturated model. In this limit the fixed elements form a model $M$, the points $X$ and $Y$ belong to models $`N_X`$ and $`N_Y`$ that contain $M$, and the four elements $`Z_{st}`$ have the same type over $M$.
4. **A generically stable type** (`TwoSequences`, `Grid`, `Split`, `AtomEntropy`, `AtomsSplit`, `Atoms`, `AtomSystem`, `GS`). Consider the types over $M$ that have two realizations of $p$ for which the instance $\varphi(x; X)$ has different truth values. The common type of the $`Z_{st}`$ over $M$ is one of them. Since $p$ has dp-rank at most $1$, a given formula divides these types into only boundedly many classes. So $X$ nearly determines the common type, as far as this formula is concerned, and $Y$ does so, too. By the inequality in step 1 the entropy of this part of the common type is bounded. It follows that the common type extends to a type $P$ that is definable over $M$ and finitely satisfiable in $M$. Such types are called generically stable.
5. **Dependence** (`Dependence`, `Lines`, `Witness`). As in stable theories there is a notion of independence for the realizations of generically stable types. A realization of $p$ cannot depend on two independent elements. So dependence is transitive for realizations of $p$. One of the $`Z_{st}`$, which we call $Z$, gives at $X$ and at $Y$ the opposite of the answer of $P$. The most difficult step shows that $Z$ then depends on a single tuple in $`N_X`$, which can be chosen as a realization of any given finite part of $p$, and likewise for $`N_Y`$.
6. **A random walk** (`Event`, `Chain`, `PathProb`, `ChainSc`, `Ends`, `Loss`). One chooses a sequence of pairs with witnesses at random. Every step keeps one of the two points, $X$ and $Y$ in turn, and chooses everything else anew. With positive probability the dependence of step 5 occurs at all members of the sequence, and then the first and the last copy of $Z$ depend on each other. But by the inequality in step 1 information gets lost: in every two steps it shrinks by the factor $\lambda$.
7. **The contradiction** (`FourSequences`, `RichSubset`, `CountUniform`, `Weak`, `Packing`, `End`, `Core`). A formula shows the dependence of the two ends. It gives a relation that is true for the two ends with a probability that is bounded from below, but that would be unlikely if they were independent. By a weak form of the theorem, with the exponent $4$ and for points that also realize $p$, this formula defines only few sets. So the first end can be approximated by members of small finite families, more and more exactly. On one of these levels the two ends have more information in common than step 6 allows.
8. **The theorems** (`Bound`, `Final`, `Finite`). The bound in the saturated model gives the bound in all models. Finitely many formulas are coded by one formula. That dp-minimal theories do not have the independence property is proved in `Formalized/Common/DpMinimalNIP.lean`.

The facts that the paper cites are proved here as well, among them those on generically stable types (`Formalized/Common/GenericallyStable`) and the theorem that the independence property shows up in a formula with a single variable (`Formalized/Common/NIPOneVariable.lean`).

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The limit (Section 4.1) | a probability measure on a space of types, which is countably additive | only probabilities in the finite spaces, the bound for the probability of a finite union, and the saturation of the model |
| Fixed elements, and elements that depend on $X$ or $Y$ (Section 4.1) | countable sets of functions that are closed under Skolem functions | terms in an auxiliary language with symbols for Skolem functions, tables and nets |
| The order of the products (Lemma 3.1) | first by the number of factors | the colexicographic order |
| A tuple on which $Z$ depends (Proposition 7.1), the case of an infinite sequence of pairwise independent elements | two copies of the sequence, together with a parameter, in general position over a larger model. This uses a lemma on types in infinitely many variables (Lemma 7.2) | two copies of the sequence alone, where the type of one of them over $M$ and the other one is finitely satisfiable in $M$. Lemma 7.2 and the larger model are not used |
| The chain (Section 8) | a path of points, with a copy of $Z$ for every two neighbours | a random walk whose members are pairs of points together with their witnesses |
| An event at all steps of the chain (Lemma 8.2) | the spectral theorem and Jensen's inequality | the norms of iterated conditional expectations are logarithmically convex |
| The weak bound (Proposition 9.1) | with the exponent $3$. It uses a theorem of Kaplan, Onshuus and Usvyatsov on the dp-rank of pairs | with the exponent $4$. Four sequences and a counting argument replace this theorem |
| The end (Section 10) | the additional randomness of the two ends is fixed first (Section 10.2) | this is not necessary, because it is a part of the members of the random walk. The constants are different |

### More in the library

The theorem that dp-minimal theories do not have the independence property is `P0158.isNIP_of_isDpMinimal`. It is known (P. Simon, *A Guide to NIP Theories*, 2015, Proposition 2.11 and Observation 4.13). The converse for every $n$, with the bound $C \cdot |B|^n$ in the hypothesis, is one of the theorems of the entry [P0050](../P0050/README.md).

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes, and some lemmas from a later version of TauCeti are copied to `Formalized/Vendor`. All of them are under the Apache License 2.0. The proof also uses files of the entries [P0050](../P0050/README.md), on the dp-rank, and [P0153](../P0153/README.md), on the theorem of Vapnik and Chervonenkis.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
