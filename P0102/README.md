# The model companion of globally valued fields

This folder contains a proof in [Lean 4](https://lean-lang.org/) of three theorems of the paper

> *Linear criteria for existential closedness and the model companion of globally valued fields*, contributed by Yawara Ishida and Kota Takeuchi, hexagon:2612.11326v1, <https://hexagonmath.org/2612.11326>.

The first theorem is a conjecture of I. Ben Yaacov, P. Destic, E. Hrushovski and M. Szachniewicz, *Globally valued fields: foundations*, [arXiv:2409.04570v2](https://arxiv.org/abs/2409.04570v2), Conjecture 1.4 and again Conjecture 12.7: *The theory $`GVF_e`$ has a model companion, for every Archimedean error $`e \ge 0`$.* So the answer to the question in this conjecture is yes.

**The statements in Lean are those of the paper. The proof is not the one of the paper**, although it has several steps in common with it; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean), with the definitions of [Mathlib](https://github.com/leanprover-community/mathlib4) that it uses. It contains the theorems and all other definitions that they need, with explanations. For the conjecture the first part of the file is enough. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A *globally valued field* is a field $K$ with a function $h$ that assigns a height to every finite tuple of elements of $K$. Its axioms are: $h(x) = -\infty$ if and only if $x = 0$; $h(1, 1) = 0$; $h(x)$ does not depend on the order of the entries; $h(x \otimes y) = h(x) + h(y)$ for the tuple $x \otimes y$ of all products $x_i y_j$; $h(x) \le h(x, y)$; $h(x + y) \le h(x, y) + e$; and the product formula, $h(c) = 0$ for every single element $c \ne 0$. The number $e$ is the *Archimedean error*. The height of an element is $\mathrm{ht}(c) = h(1, c)$. The main examples are the algebraic numbers with a multiple of the Weil height, and the algebraic closures of fields of rational functions.

For every real number $e \ge 0$ the globally valued fields with Archimedean error at most $e$ are the models of a theory $GVF_e$ in unbounded continuous logic. In this logic formulas have real values, and quantifiers are suprema and infima over elements of bounded height. A theory $T$ is a *model companion* of $GVF_e$ if every model of one of the two theories embeds into a model of the other, and every embedding between two models of $T$ preserves the values of all formulas.

The conjecture asks whether the existentially closed globally valued fields can be described by axioms. Intuitively, these are the globally valued fields in which all polynomial equations together with inequalities for heights have a solution if they have one in an extension. Known examples are the algebraic closure of $k(t)$ for a field $k$, with the height $0$ on $k$ and any positive height of $t$ (I. Ben Yaacov and E. Hrushovski, [arXiv:2212.07269v1](https://arxiv.org/abs/2212.07269v1), Theorem 2.1), and the field of algebraic numbers with the Weil height (M. Szachniewicz, [arXiv:2306.06275v1](https://arxiv.org/abs/2306.06275v1), Theorem 3.2.15).

**Theorem 1.** For every real number $e \ge 0$ the theory $GVF_e$ has a model companion.

**Theorem 2.** The models of the model companion are the existentially closed globally valued fields with Archimedean error at most $e$.

**Theorem 3** (the linear criterion). For a globally valued field $K$ with Archimedean error at most $e$ the following are equivalent.

1. $K$ is existentially closed.
2. $K$ is algebraically closed and contains an element of positive height, and a system of linear equations $Dx = b$ over $K$ with $b \ne 0$ does not get smaller solutions in extensions of $K$: for every solution $x$ in an extension with Archimedean error at most $e$ and every $\varepsilon > 0$ there is a solution $y$ in $K$ with $h(y) < h(x) + \varepsilon$.
3. $K$ is algebraically closed and contains an element of positive height, and there is a constant $C$ such that every subspace $W$ of dimension $r \ge 1$ of a space $K^m$ has, for every $\varepsilon > 0$, a basis whose heights add up to at most $`h(W) + C\, r \log(r + 1) + \varepsilon`$. Here $h(W)$ is the height of the tuple of the Plücker coordinates of $W$.
4. The same as 3, with the bound $`h(W) + \rho\, r \log r + \varepsilon`$, where $\rho = \mathrm{ht}(2) / \log 2$.

| Statement | Source | In Lean, in `Challenge.lean` |
|---|---|---|
| **Theorem 1** | Conjectures 1.4 and 12.7 of *Globally valued fields: foundations*; a part of Theorem 1.7 of the paper | **`P0102.gvf_has_model_companion`** |
| **Theorem 2** | a part of Theorem 1.7 of the paper | **`P0102.gvf_models_companion_iff`** |
| **Theorem 3** | Theorem 1.5 of the paper | **`P0102.gvf_existentially_closed_tfae`** |

| Definition | Source | In Lean, in `Challenge.lean` |
|---|---|---|
| global heights with Archimedean error at most $e$; the models of $GVF_e$ | *foundations*, Definitions 1.1 and 11.8 | `GVF.TupleFun`, `GVF.IsGlobalHeight` |
| the height of an element | *foundations*, Example 11.4 | `GVF.ht` |
| embeddings of globally valued fields | *foundations*, Section 12 (embeddings of structures); the paper, Section 1.2 | `GVF.IsEmbedding` |
| formulas, their values, models of a theory | *foundations*, Definitions 11.5 and 11.6 | `GVF.Formula`, `GVF.Formula.value`, `GVF.Models` |
| model companions | *foundations*, Definitions 12.3 and 12.5 | `GVF.IsModelCompanion` |
| existentially closed models | *foundations*, Definitions 12.1 and 12.3 | `GVF.Formula.IsQuantifierFree`, `GVF.IsExistentiallyClosed` |
| the condition on linear equations in Theorem 3 | the paper, Theorem 1.5 | `GVF.IsExistentiallyClosedForLinearSystems` |
| Plücker heights, and the condition on bases in Theorem 3 | the paper, Definition 1.4 | `GVF.pluckerHeight`, `GVF.HasSmallBases` |

In the original definitions a structure is a set with operations, heights and a gauge that satisfy certain bounds, and $GVF_e$ is a set of sentences. In `Challenge.lean` all structures are globally valued fields, and a model companion is given by $GVF_e$ and a set of further sentences. Both forms of Theorem 1 are equivalent. This is proved in `Solution.lean` (`P0102.Statement.exists_isModelCompanion_iff`); the theorem in the general form is `P0102.exists_modelCompanion` in [`Formalized/P0102/BigLift/Companion.lean`](../Formalized/P0102/BigLift/Companion.lean). The tuple $0$ has the height $-1$ and not $-\infty$, because the values of formulas have to be real numbers; Example 11.4 of *Globally valued fields: foundations* makes the same convention. `Solution.lean` also proves that a main example fits the definitions: for every field $k$ the algebraic closure of $k(t)$ has a global height with Archimedean error $0$ for which $t$ has the height $1$ and all elements of $k$ have the height $0$ (`P0102.Statement.exists_isGlobalHeight_algebraicClosure`).

**What is in the paper, but not in these theorems.** Theorem 1.7 of the paper gives two other descriptions of the model companion. It is given by an explicit list of sentences; the library proves this for a list that is not literally the one of the paper (`P0102.BigLift.isModelCompanion_axB`), but it is not compared with a statement in `Challenge.lean`. And it is the common theory of certain fields of algebraic numbers and of algebraic functions; this is not proved here; for $e > 0$ it needs a bound for bases over number fields. Property (U) (Theorem 5.14 of the paper) is proved in the library for fields with condition (S) only, and it is not one of the compared statements. Corollary 6.6, the applications of the paper and its example are not formalized.

## The proof in Lean

The names below are folders in [`Formalized/P0102`](../Formalized/P0102). As above, $h(W)$ is the height of the Plücker coordinates of the subspace $W$, and $\rho = \mathrm{ht}(2) / \log 2$.

1. **Small bases in an extension** (`BigLift`). Every globally valued field has an algebraically closed extension in which every subspace $W$ of dimension $r$ has, for every $\varepsilon > 0$, a basis whose heights add up to at most $`h(W) + \rho\, r \log r + \varepsilon`$. The height of a countable field $K$ is an integral over absolute values (`Places`). It extends to an extension field that is generated by the coordinates of a point, with a small height of this point, unless there are forms over $K$ with small coefficients that prevent this. For an ideal $I$ consider the spaces of forms of degree $D$ modulo $I$, and their heights in place of their dimensions. With the forms that prevent small points, and by induction on $I$, one sees that these heights are large if $W$ has no small vectors in any extension. For $I = 0$ they are bounded in terms of $h(W)$. This bounds the sum of the smallest heights that $r$ linearly independent vectors of $W$ can have, one after the other, in extensions of $K$.
2. **Small bases imply existential closedness** (`PropertyU`, `V4`). This is the step from 3 to 1 in Theorem 3. One shows first that every variety over $K$ has points at which a given tuple of functions has a height that is not much larger than in a given extension of the height to the function field. With the help of matrices of small height one such bound controls all conditions of an existential formula at the same time.
3. **The linear criterion** (`V4`, `BigLift`). By step 1 every globally valued field $K$ has an extension with small bases. If systems of linear equations do not get smaller solutions in extensions, then the vectors of such a basis can be replaced by vectors over $K$, one after the other. This gives the step from 2 to 4. The other steps follow from the definitions.
4. **The model companion** (`V4`, `BigLift`). That a globally valued field is algebraically closed, contains an element of positive height, and satisfies the bound in condition 4 for $r = 2^k$, where $`\rho\, r \log r = k r\, \mathrm{ht}(2)`$, is expressed by sentences. By step 2 all globally valued fields that satisfy these sentences are existentially closed, and by step 1 every globally valued field embeds into one of them. So these sentences, together with $GVF_e$, are a model companion.

### Where the proof leaves the paper

The paper has the same steps 2, 3 and 4, and for steps 3 and 4 the same proofs; step 2 is proved differently, and step 1 is another one.

| | In the paper | In Lean |
|---|---|---|
| Heights on countable fields are integrals over absolute values | cited from *Globally valued fields: foundations*, Corollary 7.11 | proved with the theorem of Choquet |
| Step 1: an extension with small bases | an ultraproduct of fields of algebraic numbers and of algebraic functions. This uses the theorems of Ben Yaacov and Hrushovski and of Szachniewicz named above, which say that these fields are existentially closed, and bounds for bases over number fields and function fields | constructed directly, without the arithmetic of number fields |
| Step 2: points of small height on varieties | arithmetic intersection numbers and the Hilbert–Samuel formula of H. Chen and A. Moriwaki | an upper limit of heights of spaces of forms; the inequalities for it are proved with determinants and commutative algebra |
| Step 4: the sentences | the list in Appendix B | another list, which expresses the same conditions |

Step 1 is modelled on the theorem of S. Zhang on successive minima over number fields (*Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. 8 (1995), Theorem 5.2), in which a sum of successive minima is bounded by a height.

Results of others on existentially closed globally valued fields, also announced ones, are named in [`formalization.yaml`](formalization.yaml) with their sources. Whether the results of this entry are new is not known. We have not searched the literature for the arguments that are not in the paper, and we claim nothing about their novelty.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers), from which the theorem of Choquet is taken. The files of PaperLib that the proof needs are in the folder [`PaperLib`](../PaperLib), without changes. All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. Lean has checked the proof. That the statements say what the conjecture and the paper say was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
