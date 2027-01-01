# Kim's pseudolinearity conjecture for simple theories

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorem 1.5 of the paper

> *A dichotomy for Morley sequences in supersimple theories and Kim's pseudolinearity conjecture*, version 1 of 30 December 2026, <https://model-theory.github.io/papers/P0112/>,

**in the case that the points of the curves are tuples of elements, and not of hyperimaginaries.** The folder [`P0112`](../P0112) contains Theorems 1.3, 1.6 and 1.7 of the paper.

**Apart from this restriction, the statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the three theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $D$ be the set of realizations of a Lascar strong type of SU-rank $1$ over $\emptyset$, in a monster model of a simple theory. If $a, b \in D$ and the type of $(a, b)$ over a set $B$ has SU-rank $1$, then we think of $(a, b)$ as a generic point of a curve in the plane $D^2$ that is defined over $B$. The canonical base $\mathrm{Cb}(ab/B)$ takes the place of the coefficients of the curve, and its SU-rank is the dimension of the family of all conjugates of the curve. B. Kim, [*The group configuration theorem and its applications*](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1555-10.pdf), RIMS Kôkyûroku 1555 (2007), 61–69, calls $D$ *$`k`$-linear* if all these ranks are at most $k$, and *linear* if it is $`1`$-linear. Kim's *pseudolinearity conjecture* (3.4) says: if $D$ is $`k`$-linear, then it is linear.

For example, an algebraically closed field is not $`k`$-linear for any $k$, because there are polynomials of all degrees. For strongly minimal sets the conjecture is a theorem of S. Buechler (J. Symb. Log. 56 (1991), 1184–1194), whose proof uses pairs of models. It was also known for stable theories, for ω-categorical simple theories (I. Tomašić and F. O. Wagner, J. Math. Log. 3 (2003), 239–255), and for $k \le 3$ in all simple theories (D. Arras, [*Étude de la linéarité dans les théories simples*](https://theses.hal.science/tel-01391685), thesis, 2016, Theorem 3.3.7). The last three proofs use groups that act on a set of rank $1$.

* **The conjecture** (`P0112b.pseudolinearity_conjecture`). If $D$ consists of tuples of elements and is $`k`$-linear for some $k$, then $D$ is $`1`$-linear.
* **Theorem 1.5** (`P0112b.suRank_canonicalBase_eq_one`). Let $a$ and $b$ be tuples of elements that are independent over a set $A$, and let their types over $A$ have SU-rank $1$. Consider all pairs $c$ with the same type over $A$ as $(a, b)$ and all sets $B \supseteq A$ such that the type of $c$ over $B$ has SU-rank $1$. If the SU-ranks of the canonical bases $\mathrm{Cb}(c/B)$ over $A$ have a finite upper bound, then all of them are equal to $1$.
* **Canonical bases exist** (`P0112b.exists_isCanonicalBase`), and their SU-rank does not depend on the choice. This theorem is due to B. Hart, B. Kim and A. Pillay. It is here because the other two theorems say something about all canonical bases.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| simple theories, monster models | `Theory.IsSimple`, `P0112b.IsMonster` |
| hyperimaginaries | `HyperSort`, `Hyperimaginary`, `P0112b.Hyp`, `P0112b.elements` |
| independence | `P0112b.IndiscernibleOver`, `P0112b.NotDivides`, `P0112b.Independent` |
| the SU-rank | `P0112b.SURankGE`, `P0112b.suRank` |
| Lascar strong types, parallel strong types | `P0112b.SameLascarType`, `P0112b.HaveCommonExtension`, `P0112b.Parallel` |
| canonical bases | `P0112b.IsCanonicalBase` |
| linear types and curves | `P0112b.IsLinear`, `P0112b.IsCurve` |
| **Conjecture 1.4** | **`P0112b.pseudolinearity_conjecture`** |
| **Theorem 1.5** | **`P0112b.suRank_canonicalBase_eq_one`** |

The canonical base is a hyperimaginary, the class of an infinite tuple modulo a type-definable equivalence relation. Independence of sets of hyperimaginaries is defined by automorphisms and indiscernible sequences. For sets of elements this is the usual nonforking by formulas; the library proves it (`Formalized/Common/Hyperimaginary/Forking.lean`).

## The proof in Lean

The main files are [`Formalized/P0112/Pseudolinearity.lean`](../Formalized/P0112/Pseudolinearity.lean) and [`Formalized/P0112/Curves.lean`](../Formalized/P0112/Curves.lean).

**1. From curves to sequences** (`Formalized/P0112/Curves.lean`, `Formalized/Common/Hyperimaginary/CanonicalBase.lean`). Let $e$ be the canonical base of a curve on the type of $(a, b)$ over $A$. A Morley sequence over $B$ in the strong type of the curve is an indiscernible sequence of points of $D^2$. If its first $m$ terms are independent over $A$, then the rank of $e$ over $A$ is at least $m$. If its first two terms are dependent, then the rank is at most $1$. So let there be a curve whose canonical base has rank at least $2$. This gives an indiscernible sequence on the type of $(a, b)$ that is not a Morley sequence over $A$, but whose first two terms are independent. One has to show that there are such sequences whose first $m$ terms are independent, for every $m$. They give curves whose canonical bases have arbitrarily large rank.

**2. Functions and composition** (`Formalized/P0112/GraphData.lean`, `Formalized/P0112/Columns.lean`, `Formalized/P0112/Array.lean`). Such a sequence is regarded as a sequence of points on the graph of a function in a family with $k$ degrees of freedom. For $k \ge 2$, a composition of such functions belongs to a family with at least $2k - 1$ degrees of freedom, on the same type. This is the main step of the proof of the theorems in [`P0112`](../P0112), and it is explained there.

**3. Canonical bases** (`Formalized/Common/Hyperimaginary/CanonicalBase.lean`, `Formalized/Common/Simple/Parallel.lean`). Let the strong type be given over a model that is enumerated by the tuple $m$. The canonical base is the class of $m$ modulo the relation "the copies of the type over $`\sigma(m)`$ and $`\tau(m)`$ are parallel". This relation is type-definable, because any two parallel copies have common nonforking extensions with a third copy.

[`Solution.lean`](Solution.lean) proves that the definitions of `Challenge.lean` agree with those of the library.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The points of the curves | may be hyperimaginaries | tuples of elements, finite or infinite |
| The sets $A$ and $B$ | may consist of hyperimaginaries | sets of elements; this is no restriction, because one can replace the hyperimaginaries by elements that represent them (this step is not formalized) |
| The composed function | may belong to another type; the paper compares the values of an invariant of indiscernible sequences for many types and assumes that there is a largest finite value | belongs to the same type; from a sequence with $m \ge 2$ independent terms one gets one with $m + 1$ independent terms |
| The ranks of canonical bases | by the usual facts on canonical bases: $c$ is independent from $B$ over $e$, and $e$ is bounded over $B$ | without these facts; it is used that parallel types fork over the same subsets of their domains |
| Facts on simple theories | cited | proved, from the theory of Kim-independence in NSOP₁ theories (`Formalized/Common/NSOP1`), because in simple theories Kim-independence is nonforking |

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. Parts of other files of TauCeti and PaperLib are copied to `Formalized/Vendor`. All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
