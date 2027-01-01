# An NSOP₁ theory without the existence axiom

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.5, of the paper

> S. Mutchnik, *An NSOP₁ theory without the existence axiom*, 2024, [arXiv:2407.13082v1](https://arxiv.org/abs/2407.13082v1).

**The theorem and the idea of the example are due to S. Mutchnik.** Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The theorem in Lean is that of the paper, but the proof is another one.** Its example is a variant of the one in the paper: instead of colourings of the vertices of a graph it uses orientations of the edges, and its theory is shown to be NSOP₁ in a different way. The places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains three theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A complete theory $`T`$ satisfies the *existence axiom* if no complete type over a set $`A`$ forks over $`A`$. All simple theories satisfy it. The class of the *NSOP₁ theories* contains all simple theories. J. Dobrowolski, B. Kim and N. Ramsey, *Independence over arbitrary sets in NSOP₁ theories* ([Ann. Pure Appl. Logic 173 (2022)](https://doi.org/10.1016/j.apal.2021.103058), [arXiv:1909.08368v1](https://arxiv.org/abs/1909.08368v1)), study Kim-independence over arbitrary sets in the NSOP₁ theories that satisfy the existence axiom, and ask whether every NSOP₁ theory satisfies it (Question 6.6). The answer is no.

* **The theorem of Mutchnik.** There is a complete NSOP₁ theory that does not satisfy the existence axiom. Its language is countable.
* **All types over the empty set can fork.** There is such a theory in which, for every model and every nonempty finite tuple $`a`$ from it, the type of $`a`$ over the empty set forks over the empty set. In the example of the paper, which has two sorts, this is true for all tuples with an entry in one of these sorts.

| In the sources | In Lean, in `Challenge.lean` |
|---|---|
| dividing and forking (Dobrowolski, Kim and Ramsey, Definition 2.1) | `Formula.Divides`, `Formula.Forks`, `TypeForks`, with `SameType` and `SameTypeOver` |
| SOP₁ and NSOP₁ theories (M. Džamonja and S. Shelah, *On ◁\*-maximality*, Definition 2.2; Dobrowolski, Kim and Ramsey, Definition 2.8) | `Formula.HasSOPOneIn`, `Theory.HasSOPOne`, `Theory.IsNSOP1` |
| the existence axiom (Mutchnik, Definition 1.2) | `Theory.HasExistence` |
| **Theorem 1.5 of Mutchnik** | **`P0062.exists_nsop1_not_hasExistence`** |
| **the answer to Question 6.6 of Dobrowolski, Kim and Ramsey** | **`P0062.not_forall_nsop1_hasExistence`** |
| **the stronger property of the example** | **`P0062.exists_nsop1_forall_typeForks`** |

Section 3 of the paper, on theories in which the type over the empty set implies a disjunction of three formulas that 2-divide, and its remarks on Kim-independence in the example are not formalized.

## The proof in Lean

The main file is [`Formalized/P0062.lean`](../Formalized/P0062.lean); the names below are files in `Formalized/P0062`, or in `Formalized/Common` if this is said.

**The structures** (`Structure`). Let $`f`$ be a function from a set $`M`$ to itself. It gives a graph on $`M`$, whose edges are the pairs $`\{v, f(v)\}`$ with $`f(v) \ne v`$. For every element $`p`$ of $`M`$ let an orientation of this graph be given in which at most two edges leave a vertex: they lead from $`v`$ to $`o_0(p, v)`$ and to $`o_1(p, v)`$. So an element $`p`$ has to decide for every edge which of its ends it leaves, and it can decide for the same end $`v`$ only twice. This is a universal class of structures, with the three functions $`f`$, $`o_0`$ and $`o_1`$.

**The model completion** (`Extension`). The orientation in which $`\{v, f(v)\}`$ leaves $`v`$ for every $`v`$ uses only one of the two places at each vertex. If the orientation of a new point $`p`$ is prescribed on a finite set $`Y`$ of vertices, then let all other edges leave $`v`$ in this way. Only the edges $`\{y, f(y)\}`$ with $`y \in Y`$ and $`f(y) \notin Y`$ may have to leave $`f(y)`$, and there is one free place at this vertex. This is enough if $`f`$ is injective on the set of these $`y`$, and a larger finite set $`Y`$ has this property. It follows that the class has a model completion $`T^+`$ with quantifier elimination. A general criterion for this, in terms of partial embeddings on finite sets, is in `Common/PartialEmbedding`.

**NSOP₁** (`NSOPOne`). Suppose that $`\varphi(x; y)`$ has SOP₁ in $`T^+`$. By Ramsey's theorem and compactness there are in a model $`N`$ a tuple $`a`$ and tuples $`c_i`$ and $`d_i`$ for $`i \in \mathbb{N}`$ such that $`a`$ satisfies all formulas $`\varphi(x; c_i)`$, but $`\varphi(x; d_1)`$ and $`\varphi(x; c_2)`$ have no common solution, such that $`c_1`$ and $`d_1`$ have the same type over $`c_0`$, and such that the sequence of the pairs $`(c_i, d_i)`$ is indiscernible over $`a`$ (`Common/SOPOne`). Three copies of $`N`$ are glued: the first and the second one along the isomorphism between the substructures that are generated by $`d_1`$ and by $`c_1`$, the first and the third one along the substructure generated by $`c_2`$, and the second and the third one along the set of the elements that are the value of one term at $`(a, c_i)`$ for all $`i`$. If $`p`$ and $`v`$ do not belong to the same copy, then let the edge $`\{v, f(v)\}`$ leave $`v`$ in the orientation of $`p`$. In a model that contains the result, the common copy of $`a`$ satisfies $`\varphi(x; d_1)`$ and $`\varphi(x; c_2)`$, a contradiction.

**The example** is the theory $`T`$ of the two functions $`o_0`$ and $`o_1`$ in the models of $`T^+`$. It is complete, and it is NSOP₁, because NSOP₁ passes to reducts (`Common/NSOP1Reduct`).

**Moving a root** (`Root`). Let $`w`$ be a *root*, that is, $`f(w) = w`$, and let $`f(v) = w`$. Put $`f'(v) = v`$ and $`f'(w) = v`$, and $`f' = f`$ elsewhere. Then $`f'`$ gives the same graph with the same orientations, but $`v`$ is the root. If the structure with $`f`$ is a model of $`T^+`$, then so is the structure with $`f'`$: in a finite language the models are the structures in which every finite part of an extension has a copy, and this does not change. Suppose that the pair $`(v, w)`$ satisfies the same quantifier-free formulas in the structure with $`f'`$ as the pair $`(w, v)`$ in the structure with $`f`$. Then $`(v, w)`$ and $`(w, v)`$ have the same type in $`T`$, because $`T`$ does not know the function $`f`$.

**Forking.** Let $`\theta(x; y, z)`$ say that $`o_0(x, y) = z`$ or $`o_1(x, y) = z`$, that is, that the edge $`\{y, z\}`$ leaves $`y`$ in the orientation of $`x`$. In a model of $`T^+`$ there are a root $`w`$ and infinitely many $`v_i`$ with $`f(v_i) = w`$ such that $`o_0(p, x) = o_1(p, x) = p`$ for all $`p, x \in \{w, v_i\}`$. So all pairs $`(w, v_i)`$ have the same type. Since at most two edges leave $`w`$, no $`x`$ satisfies three of the formulas $`\theta(x; w, v_i)`$. So $`\theta(x; w, v_0)`$ divides over the empty set, and so does $`\theta(x; v_0, w)`$, because $`(v_0, w)`$ has this type in $`T`$ as well. But every $`x`$ satisfies one of these two formulas.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The example | has two sorts: the vertices of a graph without cycles whose edges have two colours, and points that stand for colourings of the vertices with two colours. Around a vertex, at most one neighbour along an edge of the first colour has the first colour, and at most two neighbours along edges of the second colour have the second one | has one sort. The points stand for orientations of a graph in which at most two edges leave a vertex. The edges have no colours, and the graph may have cycles |
| The formulas | one of them 2-divides and the other one 3-divides | both 3-divide |
| The theory | is given by axioms (T1 to T4), whose consistency is proved | is the theory of a reduct of a model completion |
| Types | are described by closed sets: finite paths between two vertices of a closed set lie in it, and so do the vertices that a point of the set chooses (Lemma 2.4 and Corollary 2.5) | are given by quantifier-free formulas after the function $`f`$ has been added |
| Extension of a colouring or orientation | Claims 2.1 and 2.2, for closed sets of vertices and for connected sets that are far from each other | the default orientation and the choice of the finite set $`Y`$ |
| NSOP₁ | by a theorem of I. Kaplan and N. Ramsey, *On Kim-independence* (Theorem 9.1 there), which derives NSOP₁ from the properties of an abstract independence relation; such a relation is defined with closed sets, and the independence theorem is proved for it | directly from the definition, with a tree of formulas, by gluing three copies of one model |

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), from [TauCeti](https://github.com/TauCetiProject/TauCeti) the compactness theorem for formulas with free variables, quantifier elimination and saturated structures, and from [PaperLib](https://github.com/google-deepmind/formal-papers) Ramsey's theorem for increasing tuples. Some lemmas of a later version of TauCeti are copied to `Formalized/Vendor/TauCeti`. The construction of model completions in `Formalized/Common/ModelCompanion.lean` is taken in part from the project [compact-lascar](https://github.com/archernikov/compact-lascar) by A. Chernikov. All four projects are under the Apache License 2.0. The files `UniversalClass`, `ModelCompanion` and `SOPOne` in `Formalized/Common` were written for other entries.

## How it was made

The proof in Lean was written by AI agents, except for the parts that are taken from compact-lascar, and so were the statement file and this text. Lean has checked the proof. That the statements say what the sources say was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
