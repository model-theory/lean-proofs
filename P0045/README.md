# Invariant types with the same Morley sequences need not be compatible in NTP₂ theories

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the negative answer to Question 1.2, and of Theorem 1.3, of the paper

> *Invariant types with the same Morley sequences need not be compatible in NTP₂ theories*, version 7 of 1 January 2027, <https://model-theory.github.io/papers/P0045/>.

**The statements in Lean are those of the paper, for both of its examples. For the first one, the statement file says only that there is a theory with these properties. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

**Also proved by others.** A. Chernikov has also proved that the answer to Question 1.2 is no, in Lean (2026, [ntp2-incompatible-invariant-types](https://github.com/archernikov/ntp2-incompatible-invariant-types/tree/c00f9d33710b8d781443d543d355988801054509)). It belongs to a draft with the title *Incompatible invariant types with the same Morley sequence type*, which is not in that repository. The counterexample there is similar to the first one here. In it, $2^{2^{\aleph_0}}$ types have the same Morley sequences over $M$, and no two of these are compatible over $M$; here this is true of the second example. That project has no example like the second one, a theory of fields. The proof here was found independently, and for the first example it has a similar structure. The introduction of the paper compares the two. Nothing here is taken from that project.

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $T$ be an NTP₂ theory with monster model $U$, and let $M$ be a small elementary submodel of $U$. A *global type* is a complete type over $U$. It is $`M`$-*invariant* if it is fixed by all automorphisms of $U$ over $M$. A *Morley sequence* of such a type $p$ over $M$ is a sequence $a_0, a_1, \dots$ such that every $a_i$ realizes the restriction of $p$ to $M$ and all $a_j$ with $j < i$. All Morley sequences of $p$ over $M$ have the same type over $M$, which is denoted by $`p^{(\omega)}|_M`$. A set $B$ is *independent* from $C$ over $M$ if the type of $B$ over $C$ does not fork over $M$.

Two $`M`$-invariant types $p$ and $q$ are *compatible* over $M$ if the following holds for all small sets $B, C \supseteq M$ such that $B$ is independent from $C$ over $M$: the partial type $`p|_B \cup q|_C`$ has a realization that is independent from $B \cup C$ over $M$. P. Simon, *On amalgamation in NTP₂ theories and generically simple generics*, [arXiv:1708.00182v1](https://arxiv.org/abs/1708.00182v1), Question 2.6, asks whether $p$ and $q$ must be compatible over $M$ if $`p^{(\omega)}|_M = q^{(\omega)}|_M`$.

Simon remarks that this is true in the two classes of theories that NTP₂ theories generalize. In a simple theory, any two $`M`$-invariant types with the same restriction to $M$ are compatible over $M$. In an NIP theory, the condition implies $p = q$. S. Mutchnik, *Properties of independence in NSOP₃ theories*, [arXiv:2305.09908v2](https://arxiv.org/abs/2305.09908v2), studies a similar question for another independence relation, and explains in the introduction that a positive answer to the question of Simon would give an independence theorem for such types in all NTP₂ theories.

The answer is no, also for types in a single variable.

* **The answer to Question 1.2.** There is a complete NTP₂ theory in a countable language with the following property. In every monster model $U$ of it there are a countable elementary submodel $M$ and two $`M`$-invariant global types $p$ and $q$ in a single variable such that $`p^{(\omega)}|_M = q^{(\omega)}|_M`$, but $p$ and $q$ are not compatible over $M$.
* **Theorem 1.3.** This is true (a) for the theory of the generic coloured ultrametric space, and (b) for the theory, in the language of rings, of the field $`\mathbb F_q((t^{\mathbb Q}))`$ of generalized power series with rational exponents and coefficients in a finite field. In both cases $p$ and $q$ can be chosen with the following properties.
  1. Both types are finitely satisfiable in $M$, and hence $`M`$-invariant.
  2. $`p^{(\omega)}|_M = q^{(\omega)}|_M`$.
  3. There are countable sets $B, C \supseteq M$ such that $B$ is independent from $C$ over $M$, but the partial type $`p|_{B'} \cup q|_C`$ forks over $M$ for every set $B'$ that has the same type as $B$ over $M$. For $B' = B$ it is even inconsistent.

In the definition of Simon, $B$ may be replaced by a conjugate $B'$ over $M$, and it is required that $B'$ is independent from $C$, or that $C$ is independent from $B'$. The third property shows that the answer does not depend on this.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Section 2.1: types over sets, dividing and forking | `SameType`, `SameTypeOver`, `Formula.Divides`, `Formula.Forks`, `TypeForks` |
| Section 2.1: TP₂, NTP₂ theories | `Formula.HasTreePropertyTwoIn`, `Theory.HasTreePropertyTwo`, `Theory.IsNTP2` |
| Section 2.1: monster models | `P0045.IsMonster` |
| Section 1: global types, invariant types, Morley sequences | `GlobalType`, `GlobalType.Contains`, `GlobalType.Realizes`, `GlobalType.IsInvariant`, `GlobalType.IsMorleySequence`, `P0045.SameMorleySequences` |
| Section 2.1: types that are finitely satisfiable in $M$ | `GlobalType.IsFinitelySatisfiableIn` |
| Definition 1.1: compatible types | `GlobalType.Compatible` |
| Theorem 1.3: the properties (i), (ii) and (iii) | `P0045.IsCounterexample` |
| Theorem 1.3 (b): the theory of a field in the language of rings | `P0045.fieldTheory` |
| **Question 1.2**: the answer | **`P0045.exists_not_compatible`** |
| **Question 1.2**: the answer, for all versions of the definition | **`P0045.exists_forks_for_all_conjugates`** |
| **Theorem 1.3** for the theory in (a) | **`P0045.exists_counterexample_ultrametric`** |
| **Theorem 1.3** for the theory in (b) | **`P0045.exists_counterexample_hahnSeries`** |

## The proof in Lean

The main file is [`Formalized/P0045.lean`](../Formalized/P0045.lean); the names below are files in `Formalized/P0045`, if nothing else is said.

**The criterion** (`Criterion`). Both examples have a set of points with an ultrametric, and every ball has one of two colours. The variable $x$ of the types stands for a height, which determines the size of a ball. Let $z$ be a point that can be approximated by points of $M$. By $p$, the ball of height $x$ around $z$ is red, and by $q$ it is not. Then there are a height $e$ above all heights of $M$ and a point $y$ in the ball of height $e$ around $z$ such that $M \cup \lbrace y, e \rbrace$ is independent from $M \cup \lbrace z \rbrace$ over $M$. For $x < e$, the balls of height $x$ around $y$ and around $z$ are the same, but $p$ and $q$ give them different colours. The same argument, with a formula that divides over $M$, works for every conjugate of the pair $(y, e)$. So if $p$ and $q$ are finitely satisfiable in $M$ and have the same Morley sequences over $M$, then they have the three properties of Theorem 1.3. The criterion is stated for two formulas, and it assumes only what the proof uses.

**The coloured ultrametric spaces.**

1. *The spaces* (`Defs`). A coloured ultrametric space consists of a linear order of heights and a set of points. Any two different points $u$ and $v$ separate at a height $\delta(u, v)$, and larger heights mean that the points are closer to each other. For every height $t$ the points are divided into balls of height $t$: two points lie in the same ball if they separate only above $t$. Every ball is either red or not red. A space is *generic* if heights and points with all consistent finite prescriptions exist in it.
2. *The theory* (`Space`, `Model`, `Theory`). There is a countable generic space. Its points are the finitely supported functions from the rational numbers to the natural numbers, and its heights are the rational numbers. A finite partial isomorphism between generic spaces can be extended to every further element, so it preserves all formulas if it preserves the colours. The theory consists of all sentences that are true in the countable space. Its models are generic spaces, too, because the conditions on a generic space can be expressed by sentences.
3. *The theory is NTP₂* (`NTP2`). Suppose that a formula $\varphi(x; y)$ has TP₂. In a finite part of the array with $m$ columns, the position of $x$ without the colours can be described in a number of ways that is bounded by a polynomial in $m$. For a fixed position, colour the balls at random. The truth value of a formula $`\varphi(x; b_{ij})`$ depends on a bounded number of colours, and in every row only a bounded number of formulas can be true at the same time. So in every row the formula can be satisfied only for a bounded number of columns. For large $m$ this contradicts the existence of solutions for all choices of columns.
4. *The two types* (`Example`, `Ultrametric`). Remove one point $z$ from a countable model and call the rest $M$; it is an elementary submodel. Both types $p$ and $q$ say that $x$ is a height directly above all heights of $M$, and that the balls of height $x$ around the points of $M$ are not red. By $p$, the ball of height $x$ around $z$ is red, and by $q$ it is not. Morley sequences over $M$ consist of heights only and do not notice the point $z$, so they have the same type over $M$ for $p$ and for $q$.

**The field.** Let $F$ be a finite field with $q$ elements, and let $K = F((t^{\mathbb Q}))$. Here all elements are points, and a nonzero element $x$ stands for the height $-v(x)$, where $v(x)$ is the least exponent of $x$. The ball of this height around $y$ is red if $xy$ is not of the form $w^q - w$.

1. *The colours* (`PowerSeries`). An element of $K$ is of the form $w^q - w$ if and only if its constant term is zero. For the proof one solves the equation over an algebraic closure of $F$, where the field of series is algebraically closed, and shows that the coefficients of the solution lie in $F$. So for $z = \sum_{i \in S} t^i$ the ball of height $i$ around $z$, which belongs to $x = t^{-i}$, is red if and only if $i \in S$.
2. *The two types* (`HahnField`, and `Formalized/Common/FinitelySatisfiableTypes`). Let $M$ be a countable elementary submodel of $K$ that contains the powers of $t$ and their finite sums. The types are limits of the sequence $t^{-1}, t^{-2}, \dots$ along nonprincipal ultrafilters on the natural numbers. There are $2^{2^{\aleph_0}}$ ultrafilters, but at most $2^{\aleph_0}$ types of sequences over $M$. So there are two different ultrafilters whose limits have the same Morley sequences over $M$. They are separated by a set $S$, and then $z = \sum_{i \in S} t^i$ is the point that the criterion needs. In this way one even gets $2^{2^{\aleph_0}}$ types any two of which have the three properties over the same $M$ (`P0045.exists_set_isCounterexample`).
3. *The theory is NTP₂* (`Formalized/Common/HahnField`). S. Anscombe and B. Boissonneau, *Elimination results for tame fields with finite residue fields*, [arXiv:2604.26129v1](https://arxiv.org/abs/2604.26129v1), Question 5.1, asked whether this is true, and proved that all formulas of the additive fragment of the language are NTP₂ in this theory (Corollary 5.7). Suppose that a formula $\varphi(x; y)$ has TP₂. One finds a row of the array, an elementary submodel $N$ that contains its parameters $c_j$, an automorphism $g$ of $N$ with $g(c_j) = c_{j+1}$, and a solution $a$ of $\varphi(x; c_0)$ whose quantifier-free type over $N$, as a tuple in a valued field, is invariant under $g$. On the other hand, every model of the theory is contained in an algebraically closed valued field with an automorphism that induces the map $x \mapsto x^q$ on the residue field, and it is relatively algebraically closed in the fixed field of this automorphism. A count of such automorphisms shows that many of the formulas $\varphi(x; c_j)$ have a common solution, and this is a contradiction. The head of [`NTP2`](../Formalized/Common/HahnField/NTP2.lean) explains the steps.

The definitions of forking, of NTP₂ theories, of global types, of finitely satisfiable types and of monster models are in `Formalized/Common` (`Forking`, `InvariantTypes`, `FinitelySatisfiableTypes`, `Monster`). There, saturated structures are defined by complete types in a language with constants; `Solution.lean` proves that this is the same as in `Challenge.lean`.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The criterion of Section 2 | for definable colourings of the balls of an ultrametric space whose heights are linearly ordered | for two formulas, with fewer assumptions |
| The language in (a) | two sorts for heights and points, a function $\delta$, constants for a point and for a greatest height | one sort and three relation symbols: the order of the heights, the relation that $u$ and $v$ lie in the same ball of height $t$, and the colours. There is no greatest height |
| The generic space | a Fraïssé limit | written down explicitly |
| Elementary equivalence | quantifier elimination | finite partial isomorphisms are extended directly |
| The count for NTP₂ in (a) | for a single variable $x$, with three rows | for a tuple $x$, with more rows |
| The types in (a) | extensions of partial types that are finitely satisfiable in $M$ | limits of heights of $M$ along an ultrafilter |
| The types in (b) | a sequence of powers of $t$ is chosen with Ramsey's theorem, and then the limits along all nonprincipal ultrafilters have the same Morley sequences | all powers $t^{-i}$, and a count of ultrafilters and types |
| The valuation in (b) | the valuation ring is defined by a formula in the language of rings (Lemma 4.2) | not needed; a simpler formula takes the place of the comparison of two values |
| The colours in (b) | Hensel's lemma and explicit solutions for the powers of $t$ (Lemma 4.1) | the elements $w^q - w$ are the series without constant term |
| NTP₂ in (b) | cited from the [paper on problem P0086](https://model-theory.github.io/papers/P0086/) of the same project, Theorem 1.1 | proved, for all divisible ordered abelian groups in place of $\mathbb Q$ |
| Property (iii) of Theorem 1.3 | the partial type $`p\vert_{B'} \cup q\vert_C`$ forks over $M$ | the type of every realization of it over $B' \cup C$ forks over $M$. By compactness this is the same |

In `Challenge.lean` the theorem for the theory in (a) says that there is a theory with these properties; the theory itself is defined in `Formalized/P0045/Defs.lean` and `Formalized/P0045/Theory.lean`. Not formalized are the remarks in the introduction of the paper: that the theory in (a) is $\aleph_0$-categorical, that both theories have the strict order property, and that neither of them is simple or NIP.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) (among other things for saturated structures, for valued fields as structures and for the valuation of a field of Hahn series) and [PaperLib](https://github.com/google-deepmind/formal-papers) (among other things for the theorem that the field of Hahn series over an algebraically closed field is algebraically closed if the group of exponents is divisible, and for ultrapowers). All of them are under the Apache License 2.0. Some files of TauCeti are copied to `Formalized/Vendor`, and the files of PaperLib that are needed to `PaperLib`.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
