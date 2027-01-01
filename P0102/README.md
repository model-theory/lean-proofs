# The model companion of globally valued fields

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorem 1.5, of Theorem 1.7 except for a part that is named [below](#what-is-proved), and of Theorem 5.14 and Corollary 6.6 of the paper

> *Linear criteria for existential closedness and the model companion of globally valued fields*, contributed by Yawara Ishida and Kota Takeuchi, hexagon:2612.11326v1, <https://hexagonmath.org/2612.11326>.

The first theorem is a conjecture of I. Ben Yaacov, P. Destic, E. Hrushovski and M. Szachniewicz, *Globally valued fields: foundations*, [arXiv:2409.04570v2](https://arxiv.org/abs/2409.04570v2), Conjecture 1.4 and again Conjecture 12.7: *The theory $`GVF_e`$ has a model companion, for every Archimedean error $`e \ge 0`$.* So the answer to the question in this conjecture is yes.

**The statements in Lean are those of the paper. The proof is not the one of the paper**, although it has several steps in common with it; the places are listed [below](#where-the-proof-leaves-the-paper). Its first step is proved as in a note of the same project, *A proof without number fields that globally valued fields have a model companion*, version 5 of 1 January 2027, <https://model-theory.github.io/notes/N003/>.

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean), with the definitions of [Mathlib](https://github.com/leanprover-community/mathlib4) that it uses. It contains the theorems and all other definitions that they need, with explanations. For the conjecture the first part of the file is enough; the theorems stand there in the order of the list below. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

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

The next theorems are the rest of Theorem 1.7 of the paper. For integers $k \ge 0$ and $m \ge r = 2^k$ a globally valued field $K$ satisfies $`(\mathrm B_{k,m})`$ if for every matrix $B$ over $K$ with $m - r$ rows and $r$ columns, and for the matrix $X$ with the identity matrix above $B$, the column space of $X$ has for every $\varepsilon > 0$ a basis whose heights add up to at most $`h(\wedge^r X) + k r\, \mathrm{ht}(2) + \varepsilon`$. Here $`h(\wedge^r X)`$ is the height of the tuple of all minors of size $r$ of $X$. The *standard fields* are, for every prime number $p$, the algebraic closure of $`\mathbb F_p(t)`$ with the global height for which $t$ has the height $1$, and the field of algebraic numbers with $a$ times the Weil height, for $a > 0$ with $a \log 2 \le e$. Let $`T^*_e`$ be their common theory: the set of all sentences that have the value $0$ in all of them.

**Theorem 4.** There is an explicit countable set $\Sigma$ of sentences such that a model $K$ of $`GVF_e`$ gives all of them the value $0$ if and only if $K$ is algebraically closed, contains an element of positive height and satisfies $`(\mathrm B_{k,m})`$ for all $k \ge 0$ and $m \ge 2^k$. The sentences are those of Appendix B of the paper.

**Theorem 5.** For every $e \ge 0$ the theory $`GVF_e \cup \Sigma`$ is a model companion of $`GVF_e`$.

**Theorem 6.** A model $K$ of $`GVF_e`$ is existentially closed if and only if it is algebraically closed, contains an element of positive height and satisfies $`(\mathrm B_{k,m})`$ for all $k \ge 0$ and $m \ge 2^k$.

**Theorem 7.** For $e \ge 0$ the theory $`T^*_e`$ is a model companion of $`GVF_e`$ if and only if, for every multiple of the Weil height with $`\mathrm{ht}(2) \le e`$, every subspace $W$ of dimension $r$ of a space $`\overline{\mathbb Q}^m`$ has, for every $\varepsilon > 0$, a basis whose heights add up to at most $`h(W) + \rho\, r \log r + \varepsilon`$.

**Theorem 8.** The theory $`T^*_0`$ is a model companion of $`GVF_0`$.

**Theorem 9.** A global height on the algebraic closure of $`\mathbb F_p(t)`$ is determined by the height of $t$, and a global height on the field of algebraic numbers is determined by the height of $2$.

The last two theorems are about the growth of the defects. The *defect* of $K$ in the rank $r$ is at most $c \ge 0$ if every subspace $W$ of dimension $r$ has, for every $\varepsilon > 0$, a basis whose heights add up to at most $h(W) + c + \varepsilon$. The defects of $K$ have *slow growth* if for every $\kappa > 0$ there are infinitely many ranks $r$ in which the defect is at most $`r^{1+\kappa}`$.

**Theorem 10** (property (U)). Let $K$ be an algebraically closed globally valued field with an element of positive height whose defects have slow growth. Let $L$ be an extension of $K$, $z$ a tuple in $L$, $B$ a tuple of polynomials over $K$ with $B(z) \ne 0$, and $g$ a polynomial over $K$ with $g(z) \ne 0$. For every $\varepsilon > 0$ there is a tuple $x$ in $K$ that satisfies all polynomial equations over $K$ that $z$ satisfies, with $g(x) \ne 0$, $B(x) \ne 0$ and $h(B(x)) < h(B(z)) + \varepsilon$.

**Theorem 11.** For an algebraically closed model $K$ of $`GVF_e`$ with an element of positive height the following are equivalent: $K$ is existentially closed; the defects of $K$ have slow growth; the defect of $K$ in every rank $r \ge 1$ is at most $`\rho\, r \log r`$.

| Statement | Source | In Lean, in `Challenge.lean` |
|---|---|---|
| **Theorem 1** | Conjectures 1.4 and 12.7 of *Globally valued fields: foundations*; a part of Theorem 1.7 of the paper | **`P0102.gvf_has_model_companion`** |
| **Theorem 2** | a part of Theorem 1.7 of the paper | **`P0102.gvf_models_companion_iff`** |
| **Theorem 3** | Theorem 1.5 of the paper | **`P0102.gvf_existentially_closed_tfae`** |
| **Theorem 4** | Proposition 6.4 and Appendix B of the paper | **`P0102.gvf_models_axioms_iff`** |
| **Theorem 5** | Theorem 1.7(c) of the paper | **`P0102.gvf_axioms_isModelCompanion`** |
| **Theorem 6** | Theorem 1.7(b) of the paper | **`P0102.gvf_existentially_closed_iff_satisfiesB`** |
| **Theorem 7** | Theorem 1.7(a) and Proposition 2.8 of the paper; see below | **`P0102.gvf_standardTheory_isModelCompanion_iff`** |
| **Theorem 8** | Theorem 1.7(a) of the paper for $e = 0$ | **`P0102.gvf_standardTheory_zero_isModelCompanion`** |
| **Theorem 9** | *foundations*, Lemmas 10.1 and 10.2, for the heights of Example 1.2 of the paper | **`P0102.gvf_standard_height_unique`** |
| **Theorem 10** | Theorem 5.14 of the paper; there $K$ is countable | **`P0102.gvf_propertyU_of_slowGrowth`** |
| **Theorem 11** | Corollary 6.6 of the paper | **`P0102.gvf_existentially_closed_tfae_growth`** |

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
| the matrix $X$ and the conditions $`(\mathrm B_{k,m})`$, with $m = 2^k + n$ | the paper, Definition 1.6 | `GVF.stack`, `GVF.SatisfiesB` |
| the cut-off functions $\varphi_R$ | the paper, Appendix B | `GVF.cut` |
| the sentences $`\alpha_{n,L}`$, $\iota$, $`\beta_{k,m,L}`$ and the set $\Sigma$ | the paper, Appendix B | `GVF.monic`, `GVF.alpha`, `GVF.iota`, `GVF.detZ`, `GVF.BVar`, `GVF.BCVar`, `GVF.betaE`, `GVF.betaP`, `GVF.beta`, `GVF.axioms` |
| the standard fields and their common theory $`T^*_e`$ | the paper, Example 1.2 and Theorem 1.7 | `GVF.standardTheory` |
| defects of slow growth | the paper, Definition 1.4(c) | `GVF.HasSlowGrowth` |
| property (U), for the locus of a point of an extension | the paper, Definition 3.6 | `GVF.HasPropertyU` |

In the original definitions a structure is a set with operations, heights and a gauge that satisfy certain bounds, and $GVF_e$ is a set of sentences. In `Challenge.lean` all structures are globally valued fields, and a model companion is given by $GVF_e$ and a set of further sentences. Both forms of Theorem 1 are equivalent. This is proved in `Solution.lean` (`P0102.Statement.exists_isModelCompanion_iff`); the theorem in the general form is `P0102.exists_modelCompanion` in [`Formalized/P0102/BigLift/Companion.lean`](../Formalized/P0102/BigLift/Companion.lean). The tuple $0$ has the height $-1$ and not $-\infty$, because the values of formulas have to be real numbers; Example 11.4 of *Globally valued fields: foundations* makes the same convention. In `GVF.standardTheory` the standard fields are given by their fields and by the height of $t$ or of $2$, and not by the formulas of Example 1.2 of the paper; by Theorem 9 this determines the heights. In the sentences of $\Sigma$ the cut-off functions are defined on all real numbers, and the submatrices with $r$ rows are given by the sets of their rows. In `GVF.HasPropertyU` a variety is the locus of a point $z$ of an extension, the tuple $B$ consists of polynomials, and the open set is the complement of a hypersurface $g = 0$; the paper has a projective variety, a tuple of rational functions and an open subset. The two forms are equivalent (a common denominator changes neither of the two heights), but this equivalence is not formalized. `Solution.lean` also proves that a main example fits the definitions: for every field $k$ the algebraic closure of $k(t)$ has a global height with Archimedean error $0$ for which $t$ has the height $1$ and all elements of $k$ have the height $0$ (`P0102.Statement.exists_isGlobalHeight_algebraicClosure`).

**What is in the paper, but not in these theorems.** Theorem 1.7(a) of the paper says that $`T^*_e`$ is the model companion of $`GVF_e`$ for every $e \ge 0$. Here this is proved for $e = 0$ (Theorem 8). The same holds for what the parts (b) and (c) of Theorem 1.7 say about $`T^*_e`$: that its models are the existentially closed models of $`GVF_e`$, and that $\Sigma$ axiomatizes it. For $e > 0$ it needs the bound for bases over the field of algebraic numbers (Proposition 2.8 of the paper), which the paper deduces in Appendix A from a theorem of S. Zhang on successive minima. This bound is not formalized, and Theorem 7 says that nothing else is missing: the statement of Theorem 1.7(a) for $e$ is equivalent to this bound. `Solution.lean` also contains the step from a theorem of the literature to Theorem 1.7(a) for all $e$ (`P0102.Statement.standardTheory_isModelCompanion_of_firstMinimum`). Its hypothesis, `P0102.FirstMinimum` in [`Formalized/P0102/NumberField/Minima.lean`](../Formalized/P0102/NumberField/Minima.lean), is Théorème 1.1 of Gaudron and Rémond, the absolute Siegel lemma; it is a statement and not an axiom, and this step is not one of the compared statements. Not formalized are the applications of the paper (its Section 7) and its example (Section 8), and Fact 2.7 of the paper for other fields than the algebraic closures of the fields $`\mathbb F_p(t)`$. For the field of algebraic numbers it would follow from the same bound.

## The proof in Lean

The names below are folders in [`Formalized/P0102`](../Formalized/P0102). The steps 1 to 4 prove the first three theorems, and the steps 5 to 7 the others. As above, $h(W)$ is the height of the Plücker coordinates of the subspace $W$, and $\rho = \mathrm{ht}(2) / \log 2$.

1. **Small bases in an extension** (`BigLift`; Theorem 1.2 and Corollary 1.3 of the note). Every globally valued field has an algebraically closed extension in which every subspace $W$ of dimension $r$ has, for every $\varepsilon > 0$, a basis whose heights add up to at most $`h(W) + \rho\, r \log r + \varepsilon`$. The height of a countable field $K$ is an integral over absolute values (`Places`). It extends to an extension field that is generated by the coordinates of a point, with a small height of this point, unless there are forms over $K$ with small coefficients that prevent this. For an ideal $I$ consider the spaces of forms of degree $D$ modulo $I$, and their heights in place of their dimensions. With the forms that prevent small points, and by induction on $I$, one sees that these heights are large if $W$ has no small vectors in any extension. For $I = 0$ they are bounded in terms of $h(W)$. This bounds the sum of the smallest heights that $r$ linearly independent vectors of $W$ can have, one after the other, in extensions of $K$.
2. **Small bases imply existential closedness** (`PropertyU`, `V4`). This is the step from 3 to 1 in Theorem 3. One shows first that every variety over $K$ has points at which a given tuple of functions has a height that is not much larger than in a given extension of the height to the function field. With the help of matrices of small height one such bound controls all conditions of an existential formula at the same time.
3. **The linear criterion** (`V4`, `BigLift`). By step 1 every globally valued field $K$ has an extension with small bases. If systems of linear equations do not get smaller solutions in extensions, then the vectors of such a basis can be replaced by vectors over $K$, one after the other. This gives the step from 2 to 4. The other steps follow from the definitions.
4. **The model companion** (`V4`, `BigLift`). That a globally valued field is algebraically closed, contains an element of positive height, and satisfies the bound in condition 4 for $r = 2^k$, where $`\rho\, r \log r = k r\, \mathrm{ht}(2)`$, is expressed by sentences. By step 2 all globally valued fields that satisfy these sentences are existentially closed, and by step 1 every globally valued field embeds into one of them. So these sentences, together with $GVF_e$, are a model companion.

5. **The sentences of the paper** (`V4`, `Solution.lean`). The sentences of Appendix B of the paper are written in `Challenge.lean`, and their values are computed in `Solution.lean` (`P0102.Statement.value_alpha_eq_zero_iff_isAlgClosed`, `value_iota_eq_zero_iff`, `value_beta_eq_zero_iff`). The bound $J = (mr + r^2 + kr)(L + 1) + 1$ of the paper for the heights of the entries of the matrix $C$ is enough. So the sentences of the paper have the same models as those of step 4. This gives Theorems 4, 5 and 6.
6. **The standard fields** (`FunctionField`, `Extensions`, `V4`). In the algebraic closure of $`\mathbb F_p(t)`$ every subspace has, for every $\varepsilon > 0$, a basis whose heights add up to at most $h(W) + \varepsilon$. Suppose that the field of algebraic numbers has the bases of Theorem 7; for $e = 0$ nothing is supposed. Then the standard fields are models of the sentences of step 4, so these sentences belong to $`T^*_e`$. Conversely, a model $M$ of the sentences is a model of $`T^*_e`$: if $2$ has a positive height in $M$, then $M$ contains a standard field; if the characteristic of $M$ is a prime number $p$, then $M$ contains the algebraic closure of $`\mathbb F_p(t)`$ with a multiple of its height, and this field embeds into a model of $`T^*_e`$. In both cases the subfield is existentially closed by step 2. So $M$ embeds into an ultrapower of a model of $`T^*_e`$, and this embedding preserves the values of all sentences. If the characteristic is $0$ and $2$ has the height $0$, then any two such models embed into one globally valued field, because their heights are trivial on the rational numbers (`Extensions/Joint.lean`); so they have the same theory, and one of them is an ultraproduct of standard fields. This gives Theorem 8 and one direction of Theorem 7. The other direction follows from Theorems 2 and 3. Theorem 9 is proved with the product formula on the places of function fields and of number fields (`FunctionFieldUniqueness.lean`, `NumberFieldUniqueness.lean`).
7. **Slow growth** (`Slow`). In step 2 the volume of a tuple of functions is an upper limit of heights of spaces of forms, and a bound for the defect is used in the rank of each of these spaces. If the defects are small only in infinitely many ranks, the lower limit is used instead: the dimension of the spaces of forms of degree $n$, divided by $n^d$, converges (`P0102.Slow.eventually_sub_le_secRank`), the heights of these spaces are monotone in $n$, and so the lower bounds that the re-embedding lemma gives hold for all large degrees (`P0102.Slow.reembed`). This gives Theorem 10, and Theorem 11 follows from it as Theorem 3 follows from step 2.

### Where the proof leaves the paper

The paper has the same steps 2, 3 and 4, and for steps 3 and 4 the same proofs; step 2 is proved differently, and step 1 is another one. The last rows of the table are about the theorems 7 to 10.

| | In the paper | In Lean |
|---|---|---|
| Heights on countable fields are integrals over absolute values | cited from *Globally valued fields: foundations*, Corollary 7.11 | proved with the theorem of Choquet |
| Step 1: an extension with small bases | an ultraproduct of fields of algebraic numbers and of algebraic functions. This uses the theorems of Ben Yaacov and Hrushovski and of Szachniewicz named above, which say that these fields are existentially closed, and bounds for bases over number fields and function fields | constructed directly, without the arithmetic of number fields |
| Step 2: points of small height on varieties | arithmetic intersection numbers and the Hilbert–Samuel formula of H. Chen and A. Moriwaki | an upper limit of heights of spaces of forms; the inequalities for it are proved with determinants and commutative algebra |
| Step 4: the sentences in the proof of Theorem 1 | the list in Appendix B | another list, which expresses the same conditions; Theorems 4 and 5 are about the list of the paper |
| Theorems 7 and 8: small bases over the algebraic closure of $`\mathbb F_p(t)`$ (Proposition 2.8) | the theorem of Riemann and Roch for vector bundles on a curve, and the Frobenius map | the theorem of Birkhoff and Grothendieck for $`\mathbb F_p(t)`$, a finite separable extension, and the Frobenius map (`FunctionField`) |
| Theorems 7 and 8: the standard fields are existentially closed (Fact 2.7) | cited from Ben Yaacov and Hrushovski and from Szachniewicz | follows from Theorem 3 and the bound for their bases (`V4/StandardFields.lean`) |
| Theorem 9 | cited from *foundations*, Lemmas 10.1 and 10.2 | proved in another way (`FunctionFieldUniqueness.lean`, `NumberFieldUniqueness.lean`) |
| Theorem 10 for defects of slow growth | the arithmetic Hilbert–Samuel formula | a lower limit of heights of spaces of forms (`Slow`) |

Step 1 is modelled on the theorem of S. Zhang on successive minima over number fields (*Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. 8 (1995), Theorem 5.2), in which a sum of successive minima is bounded by a height. For the field of algebraic numbers, S. David and P. Philippon gave an elementary proof of a weaker form of this theorem, for the smallest of the minima (*Minorations des hauteurs normalisées des sous-variétés des tores*, Ann. Scuola Norm. Sup. Pisa 28 (1999), [Section 6](https://www.numdam.org/item/ASNSP_1999_4_28_3_489_0/)). It is a predecessor of step 1: there, too, a variety is cut by a form that is small on it. Section 2 of the note names other predecessors.

**Results of others.** For globally valued fields without Archimedean absolute values, I. Ben Yaacov conjectured axioms for the model companion, in [slides of 2013](https://ivv5hpp.uni-muenster.de/u/tent/benyaacov.pdf), slide 18, and in [slides of 2017](https://web.archive.org/web/20230610191114/https://www.math.uni.wroc.pl/~rzepecki/bedlewo/slides/BenYaacov.pdf), slide 5. Besides algebraic closedness and a density condition they ask for small vectors in every valued vector space over the field, a property that the slides call *fullness*. The slides of 2017 say that all existentially closed fields are full, and state that a valued vector space over a full field contains a small vector if it contains one over an extension (slide 17). This is close to the steps from 1 to 3 and from 3 to 2 in Theorem 3, with one vector in the place of a basis. N. Hultberg proved a lower bound for heights of varieties over arbitrary globally valued fields ([arXiv:2601.04972v1](https://arxiv.org/abs/2601.04972v1), Proposition 2.6.8). It gives for every subspace one vector over an extension that is small in comparison with the height of the subspace, and one over the field itself if this is existentially closed.

These and other results on existentially closed globally valued fields, also announced ones, are named in [`formalization.yaml`](formalization.yaml) with their sources. Whether the results and the arguments of this entry are new is not known.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers), from which the theorem of Choquet is taken. The files of PaperLib that the proof needs are in the folder [`PaperLib`](../PaperLib), without changes. All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. Lean has checked the proof. That the statements say what the conjecture and the paper say was checked by AI agents only; no human expert has checked it. The theorems 4 to 11 were added in the second version of this entry. The details are in [`formalization.yaml`](formalization.yaml).
