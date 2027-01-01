# A countably categorical simple theory that is not low

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorem 1.2, Corollary 1.3 and Theorem 1.4 of the paper

> *A countably categorical simple theory that is not low*, version 3 of 31 December 2026, <https://model-theory.github.io/papers/P0111/>,

and of the negative answers to three questions that follow from Theorem 1.2.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the five theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $`T`$ be a complete theory. A formula $`\varphi(x;y)`$ is *low* in $`T`$ if there is a number $`k`$ with the following property: whenever $`b_0, b_1, \dots`$ is an indiscernible sequence in a model of $`T`$ and the set of the formulas $`\varphi(x;b_0), \varphi(x;b_1), \dots`$ is inconsistent, any $`k`$ of these formulas are inconsistent. The theory is *low* if all its formulas are low. In a simple theory this is a uniformity property of forking: $`\varphi(x;y)`$ is low if and only if the relation "$`\varphi(x;b)`$ divides over $`c`$" between $`b`$ and $`c`$ is type-definable, where $`c`$ may be infinite (I. Ben-Yaacov, A. Pillay and E. Vassiliev, *Lovely pairs of models*, Ann. Pure Appl. Logic 122 (2003), Lemma 2.3).

If $`T`$ is countably categorical, then this relation is definable for finite $`c`$, by the theorem of Ryll-Nardzewski. E. Casanovas and F. O. Wagner asked (*Local supersimplicity and related concepts*, J. Symb. Log. 67 (2002), Question 2; here in the words of D. Palacín, [arXiv:1102.3631v2](https://arxiv.org/abs/1102.3631v2)): *Is every ω-categorical simple theory low?* The answer is yes for supersimple theories (Casanovas and Wagner), for CM-trivial theories, for theories with strong stable forking and for theories of bounded finite weight (Palacín). It is also yes for theories with quantifier elimination in a finite relational language (A. Aranda López, [*Omega-categorical simple theories*](https://etheses.whiterose.ac.uk/id/eprint/7838/), PhD thesis, Leeds 2013, Proposition 3.1.1); J. Baldwin, J. Freitag and S. Mutchnik ([arXiv:2405.08211v3](https://arxiv.org/abs/2405.08211v3), Theorem 6.2) prove that these are even one-based and supersimple of finite rank. There are simple theories that are not low, by examples of Casanovas (*The number of types in simple theories*, 1999) and of Casanovas and B. Kim (*A supersimple nonlow theory*, 1998), but these are not countably categorical. G. Day and S. Mutchnik ask the question again in [arXiv:2606.18533v2](https://arxiv.org/abs/2606.18533v2), and they add that the same is not even known for NSOP₁ theories and for NTP₂ theories. All simple theories have these two properties.

* **Theorem 1.2** (`P0111.exists_graph`). There is a graph on the natural numbers whose complete theory is countably categorical and simple, but not low. For arbitrarily large $`k`$ there is an indiscernible sequence of vertices such that any $`k`$ of them have a common neighbour, but no $`k+1`$ of them do. So the formula "$`x`$ and $`y`$ are adjacent" is not low.
* **The answers** (`P0111.not_all_simple_isLow`, `P0111.not_all_nsop1_isLow`, `P0111.not_all_ntp2_isLow`). Not every countably categorical simple theory is low, and the same holds for NSOP₁ theories and for NTP₂ theories.
* **Theorem 1.2, Corollary 1.3 and Theorem 1.4 for one graph** (`P0111.exists_graph_all`). There is a graph as in Theorem 1.2 whose theory $`T`$ also has the following properties. In every monster model of $`T`$ there are elements $`a`$ and $`b`$ and a countable set $`B`$ that contains $`b`$, such that no hyperimaginary $`b' \in \mathrm{bdd}(B)`$ that is bounded over a finite tuple and has $`b \in \mathrm{bdd}(b')`$ satisfies $`\mathrm{Cb}(a/b') \subseteq \mathrm{bdd}(\mathrm{Cb}(a/B))`$. Here $`\mathrm{Cb}(a/B)`$ is the canonical base. It exists for every element $`a`$ and every small set $`B`$ of hyperimaginaries; this is a part of the theorem. Moreover, $`T`$ is not $`3`$-ample, and it eliminates hyperimaginaries.

The statement on canonical bases answers a question of Palacín ([arXiv:1102.3631v2](https://arxiv.org/abs/1102.3631v2), end of Section 4), which is in a slightly different form already in D. Palacín and F. O. Wagner, *Elimination of hyperimaginaries and stable independence in simple CM-trivial theories*, Notre Dame J. Form. Log. 54 (2013), [arXiv:1006.5526v5](https://arxiv.org/abs/1006.5526v5), Section 3: is there always such a $`b'`$ with $`\mathrm{Cb}(a/b') \subseteq \mathrm{bdd}(\mathrm{Cb}(a/B))`$? This is true in CM-trivial theories, and it is the only consequence of CM-triviality that Palacín needs to show that countably categorical CM-trivial simple theories are low. CM-trivial theories are the simple theories that are not $`2`$-ample. So countably categorical simple theories that are not $`2`$-ample are low, and $`2`$ cannot be replaced by $`3`$ here.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| simple theories | `Formula.HasTreePropertyIn`, `Theory.HasTreeProperty`, `Theory.IsSimple` |
| NTP₂ theories and NSOP₁ theories | `Theory.IsNTP2`, `Theory.IsNSOP1`, with `Formula.HasTreePropertyTwoIn` and `Formula.HasSOPOneIn` |
| low theories | `P0111.IsIndiscernible`, `P0111.IsConsistent`, `P0111.IsKInconsistent`, `P0111.IsLow` |
| countably categorical theories | the definition of Mathlib |
| monster models | `IsMonster` |
| hyperimaginaries and imaginaries, elimination of hyperimaginaries | `Hyperimaginary`, `Hyperimaginary.IsImaginary`, `P0111.EliminatesHyperimaginaries` |
| the bounded closure, independence | `P0111.bdd`, `P0111.Independent` |
| $`n`$-ample theories | `P0111.IsAmple` |
| canonical bases, quasi-finitary hyperimaginaries | `P0111.IsCanonicalBase`, `P0111.IsQuasiFinitary` |
| **Theorem 1.2** | **`P0111.exists_graph`** |
| **the answer to Question 1.1** | **`P0111.not_all_simple_isLow`** |
| the answers for NSOP₁ and for NTP₂ theories | `P0111.not_all_nsop1_isLow`, `P0111.not_all_ntp2_isLow` |
| **Theorem 1.2, Corollary 1.3 and Theorem 1.4** | **`P0111.exists_graph_all`** |

## The proof in Lean

The main file is [`Formalized/P0111.lean`](../Formalized/P0111.lean). The other files are in `Formalized/P0111`, if nothing else is said. Steps 1 to 4 prove Theorem 1.2, and steps 5 to 9 prove Corollary 1.3 and Theorem 1.4.

**1. The structure** (`Defs.lean`, `Numbers.lean`). The graph consists of the points of a structure with points and *lines*, where the lines have the levels $`1, 2, 3, \dots`$ The *predimension* $`\delta`$ of a finite set of points and lines adds a weight $`a`$ for every point and $`b_i`$ for every line of level $`i`$. It subtracts $`c_i`$ for every point on a line of level $`i`$, and $`\theta_1`$ for every edge. For an edge between two points on a common line of level $`i`$ it adds the discount $`\varepsilon_i`$ again. All prices $`c_i`$ together are equal to $`a`$, and all discounts $`\varepsilon_i`$ together are equal to $`\theta_1`$. If $`m`$ is large and two points lie on common lines of the levels $`1, \dots, m`$, then an edge between them costs almost nothing, much less than the weight that is left for a point on these lines. So a new point on the lines can be adjacent to many points on them, but not to arbitrarily many. This gives the sequences of the theorem (`Neighbours.lean`).

**2. Submodularity** (`Submodular.lean`, `Closing.lean`, `Gap.lean`). The discounts destroy the inequality $`\delta(A \cup B) + \delta(A \cap B) \le \delta(A) + \delta(B)`$. It holds again for sets that are closed under certain points and lines.

**3. The generic structure** (`Glue.lean`, `Generic.lean`, `Model.lean`). The finite structures in the construction satisfy two conditions: not too many points lie on many lines, and every closed subset with $`t`$ points has predimension at least $`f(t)`$ for a slowly growing, unbounded function $`f`$. Two such structures can be glued over a common strong subset. The generic structure is homogeneous, and its automorphism group has only finitely many orbits on the $`n`$-tuples of points, for every $`n`$. So the theory of the graph is countably categorical.

**4. Simplicity** (`Row.lean`, `Independent.lean`, `Copies.lean`). Suppose that a formula has the tree property. Then there are a tuple $`x`$, an infinite sequence of tuples with a limit $`y`$, and $`k`$ conjugates of $`y`$ over an infinite set $`D`$ for which the formulas have no common solution. The decrease of the dimension of $`x`$ over the sequence shows that $`x`$ and $`y`$ are independent over $`D`$: the only relations between them are edges that cost nothing over $`D`$. Therefore one can glue one new copy of $`x`$ over $`D`$ to all $`k`$ conjugates at the same time, in the same way as $`x`$ is glued to $`y`$. This copy is a common solution.

**5. The graph determines the lines** (`Path.lean`, `Flags.lean`, `FlagMap.lean`, `PathCost.lean`, `Lines.lean`). Every automorphism of the graph extends to an automorphism of the structure of points and lines. This is Theorem 8.1 of the paper, and the proof is the same. An $`m`$-flag consists of one line of each level up to $`m`$. If a large finite set of points has infinitely many common neighbours, then with few exceptions these points lie on all lines of one flag. So an automorphism of the graph permutes the flags. To recognize a single line, one compares two flags that contain it and differ in one other line. Because of the common line, an edge between a point of the one flag and a point of the other one is a little cheaper, and a long path back and forth between the two flags shows this difference.

**6. Points and lines over a monster model** (`Supports.lean`, `Geometry.lean`, `Big.lean`, `Formalized/Common/CountablyCategorical.lean`). In the countable graph, the set of the points on a line is definable with finitely many points as parameters. The corresponding definable sets of a monster model $`\mathfrak M`$ are its lines. They have the same properties as in the countable structure, and the automorphisms of the graph act on them. By compactness two structures can also be glued over an infinite set (`Gluing.lean`).

**7. Independence of hyperimaginaries** (`Bounded.lean`, `Dividing.lean`, `Interbounded.lean`, `Nonforking.lean`). For a small set $`X`$ of hyperimaginaries let $`E(X)`$ be the set of the points and lines that have only a small number of conjugates over $`X`$. Automorphisms that fix all elements of $`E(X)`$ fix all elements of $`X`$. Moreover, small sets $`A`$ and $`B`$ are independent over a small set $`S`$ if and only if $`E(A \cup S)`$ and $`E(B \cup S)`$ have only the intersection $`E(S)`$, their union is strong, and the only relations between them are edges that cost nothing over $`E(S)`$.

**8. Ampleness and elimination of hyperimaginaries** (`Ample.lean`). With step 7 both become statements on closed sets of points and lines. For a hyperimaginary $`e`$ and a finite set of elements of $`E(e)`$ that is invariant under the automorphisms that fix $`e`$, these automorphisms permute the finite set in a certain way, and this is described by an imaginary. So $`e`$ is interdefinable with a sequence of imaginaries.

**9. Canonical bases** (`MinBase.lean`, `FiniteOrbits.lean`, `CanonicalBase.lean`, `BasesExample.lean`). For a point $`a`$ and a strong set $`B`$ there is a least strong set $`D \subseteq B`$ over which $`a`$ and $`B`$ are independent. The canonical base consists of the hyperimaginaries that are fixed by the automorphisms that map $`D`$ to itself and do not change the type of $`a`$ over $`D`$. For the example, take lines $`\ell_1, \ell_2, \dots`$, one of each level. The set $`B`$ consists of independent points $`z_0, z_1, \dots`$ on all these lines and of a further point $`b`$ on them, and $`a`$ is one more point on these lines, which is adjacent to $`b`$. The points $`z_0, z_1, \dots`$ determine all the lines, and the edge between $`a`$ and $`b`$ costs nothing over infinitely many lines. So $`a`$ and $`b`$ are independent over $`\{z_0, z_1, \dots\}`$. But a hyperimaginary $`b'`$ that is bounded over a finite tuple knows only finitely many lines, and over finitely many lines $`a`$ and $`b`$ are dependent.

[`Solution.lean`](Solution.lean) proves that the definitions in the namespace `P0111` of `Challenge.lean` agree with those of the library.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Simplicity | in a monster model: types of independent sets do not divide, and every finite tuple is independent from every set over a countable subset; then the theory is simple by the local character of dividing | inside the countable structure: no relation between tuples of points that is invariant under automorphisms has the tree property. The main idea is the same |
| Strong sets | defined for finite sets by the predimension, and for infinite sets by means of hulls of finite sets | one definition for finite and infinite sets; for finite sets it is equivalent to the one in the paper |
| Closed sets | an estimate for the total change of the predimension | every single step lowers a potential |
| The theory | axioms for the class of rich structures | the complete theory of the graph of one rich structure on the natural numbers |
| Differences of values of the predimension (Lemma 3.8) | a lower bound | the same bound divided by 2, which is enough |
| Hyperimaginaries (Lemma 7.9) | the calculus of independence for hyperimaginaries, and theorems of Kim and of Palacín and Wagner for the elimination of hyperimaginaries | from the definition of dividing, and with imaginaries that are written down |
| The monster model | a monster model of the theory of the structure with points and lines; the results are then transferred to the graph | a monster model of the theory of the graph; its lines are certain definable sets |
| Canonical bases | uses that they exist in simple theories; the example comes from a formula that is not low, by an argument of Palacín | proves that they exist here; almost the same example, and a direct proof that it has the property |
| The sequences | computes the largest number of points with a common neighbour | shows that any $`k`$ points have a common neighbour and that some larger number of points does not; the exact number exists because the sequence is indiscernible |

Not formalized: that the theory of the structure with points and lines is simple, with the description of nonforking in this theory (Theorem 7.8; for the graph the description is step 7), the infinite dividing chain (Proposition 7.2), and the proposition that the theory of the graph does not have stable forking (Proposition 8.7).

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. Parts of other files of TauCeti and PaperLib are copied to `Formalized/Vendor`. All of them are under the Apache License 2.0. Gluing one set to all members of a sequence at the same time is also an idea in the project [compact-lascar](https://github.com/archernikov/compact-lascar) by A. Chernikov, for simple theories of another kind; no files are taken from it.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
