# Zilber's trichotomy for structures interpretable in algebraically closed valued fields

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the conjecture of P. Kowalski and S. Randriambololona on strongly minimal structures in algebraically closed valued fields. It belongs to the paper

> *Zilber's trichotomy for structures interpretable in algebraically closed valued fields*, version 4 of 1 January 2027, <https://model-theory.github.io/papers/P0021/>.

The conjecture is the last statement of Theorem 1.2 there. Both parts of this theorem are proved here, too, and Corollary 1.3 on structures that are not 1-based. **The statements in Lean are those of the paper**; the corollary is even proved without the hypothesis that the Morley rank is finite. **The proof differs from the one in the paper**, and it contains a proof of what the paper quotes from the literature; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the four theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

*Definable* means definable with parameters. A structure $M$ is *strongly minimal* if it is infinite and if, in every structure that is elementarily equivalent to it, all definable sets of elements are finite or cofinite. A strongly minimal structure is *locally modular* if there is no definable family of plane curves whose set of parameters has rank two and in which every curve has an infinite intersection with only finitely many others. Vector spaces are locally modular. Algebraically closed fields are not, because of the family of all lines $y = sx + t$.

In the 1980s B. Zilber conjectured that every strongly minimal structure that is not locally modular interprets an infinite field. E. Hrushovski refuted this, but it is true in several geometric settings. Kowalski and Randriambololona ([arXiv:1408.3298v2](https://arxiv.org/abs/1408.3298v2), Conjecture 1.1) translated a question of Y. Peterzil on o-minimal structures to algebraically closed fields with a nontrivial valuation: *Let M be a strongly minimal structure which is not locally modular and interpretable in an algebraically closed valued field. Then M interprets a field.* An infinite field is meant.

The universe of such a structure $M$ is the quotient of a definable set of tuples from the valued field $K$ by a definable equivalence relation. B. Castle, A. Hasson and J. Ye ([arXiv:2405.02209v2](https://arxiv.org/abs/2405.02209v2)) proved the conjecture if the universe is a definable set of tuples itself (Theorem 11.5), and for all quotients if the residue field has characteristic zero or if the quotient $`K/\mathcal{O}`$ of the additive group of $K$ by the valuation ring $`\mathcal{O}`$ is locally linear (Definition 12.21 and Theorem 12.27). The following theorems have no condition on the characteristics.

* **The conjecture is true** (`P0021.interprets_infinite_field`). Let $K$ be an algebraically closed field with a nontrivial valuation, and let $M$ be a strongly minimal structure that is interpretable in the valued field $K$. If $M$ is not locally modular, then an infinite field is interpretable in $M$.
* **The universe has an embedding** (`P0021.exists_embedding_field_or_residueField`). Under the same hypotheses there is, for some $n$, an injective map from the universe of $M$ to $K^n$ or to $k^n$ that is definable in the valued field $K$. Here $k$ is the residue field.
* **The field is $K$ or the residue field** (`P0021.interprets_field_or_residueField`). Under the same hypotheses an infinite field $F$ is interpretable in $M$ that has the following properties. If the universe of $M$ has a definable embedding in a power of $K$, then there is an isomorphism from $F$ onto $K$ that is definable in the valued field $K$. If it has a definable embedding in a power of $k$, then there is such an isomorphism from $F$ onto $k$. Every subset of a power of $F$ that is definable in $M$ is definable in the field $F$.
* **Structures that are not 1-based** (`P0021.interprets_field_or_residueField_of_not_isOneBased`). A structure $N$ is *1-based* if in every elementary extension of $N$ every strongly minimal set, possibly a quotient, is locally modular with the structure that is induced on it. Let $N$ be any structure that is interpretable in the valued field $K$. If $N$ is not 1-based, then an infinite field is interpretable in $N$ that is isomorphic to $K$ or to $k$ by an isomorphism that is definable in the valued field $K$.

Every uncountable algebraically closed field has a nontrivial valuation. So the first theorem contains Zilber's trichotomy for the strongly minimal structures that are interpretable in such a field (Castle, Hasson and Ye, Corollary 11.6).

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Section 1.1: algebraically closed valued fields as structures | `P0021.valuedFieldLang`, `P0021.valuedField`, `P0021.DefinableIn` |
| Section 1.1: structures and fields that are interpretable in a structure | `P0021.InterpretedIn`, `P0021.InterpRing` |
| Section 1.1: strongly minimal structures | `Language.IsStronglyMinimal` |
| Section 1.1: locally modular structures, and the rank of a definable set | `P0021.IsLocallyModular`, with `P0021.IteratedInfinite`, `P0021.RankGE` and `P0021.HasRank` |
| Section 1.3: embeddings in a power of $K$ or of $k$, and isomorphisms onto $K$ or $k$, that are definable in the valued field | `P0021.InterpretedIn.EmbedsInField`, `P0021.InterpretedIn.EmbedsInResidueField`, `P0021.InterpretedIn.IsDefinableToField` and `P0021.InterpretedIn.IsDefinableToResidueField`, with `P0021.InterpretedIn.Represents` |
| Section 1.3: subsets of powers of $F$ that are definable in $M$, or in the field $F$ | `P0021.InterpRing.IsDefinable`, `P0021.DefinableInField` |
| Section 1.3: 1-based structures | `P0021.IsOneBased`, with `P0021.InducedStructure` |
| **Theorem 1.2, last statement: Conjecture 1.1** | **`P0021.interprets_infinite_field`** |
| **Theorem 1.2(i)** | **`P0021.exists_embedding_field_or_residueField`** |
| **Theorem 1.2(ii)** | **`P0021.interprets_field_or_residueField`** |
| **Corollary 1.3** | **`P0021.interprets_field_or_residueField_of_not_isOneBased`** |

The proofs use definitions of the library: those in [`Formalized/Common/Trichotomy/Defs.lean`](../Formalized/Common/Trichotomy/Defs.lean), and the language of valued fields in TauCeti, in which the additional relation symbol says that $y = ax$ for an element $a$ of the valuation ring. [`Solution.lean`](Solution.lean) proves that they agree with the definitions in `Challenge.lean`, and that the same sets are definable in the two languages.

## The proof in Lean

The main file is [`Formalized/P0021.lean`](../Formalized/P0021.lean); its introduction describes the proof file by file. Let $\Gamma$ be the value group of $K$, and suppose that $M$ is not locally modular.

**First step: the embedding** (files in `Formalized/P0021`). A definable set of elements of $M$ is called *related* to $`K/\mathcal{O}`$ or to $\Gamma$ if there is a definable finite-to-finite correspondence between it and a subset of a power of $`K/\mathcal{O}`$ or of $\Gamma$.

* *Definable sets.* By quantifier elimination (`Common/ValuedFieldQE`) definable sets are described by comparisons of the values of polynomials.
* *Germs* (`Germs`). For a definable family of subsets of a power of $`K/\mathcal{O}`$ or of $\Gamma$, the germ of a member at a given point depends only on a point of a power of $k$.
* *Curves* (`Curves`, `Planes`, `QuotientSorts`). Suppose that an infinite definable set of elements of $M$ is related to $`K/\mathcal{O}`$ or to $\Gamma$. Many plane curves of $M$ pass through a suitable point, and only a bounded number of them have the same germ there. So infinitely many curves are described by points of a power of $k$. It follows that an infinite definable subset of $`K/\mathcal{O}`$ or of $\Gamma$ is covered by a definable family of finite sets of bounded size that is indexed by a power of $k$, and this is impossible.
* *The map* (`Kinds`, `EmbedField`, `Limits`, `Norms`, `EmbedResidue`). An element of $M$ corresponds to a definable set of tuples from $K$, its representatives. In one case it is determined, up to finitely many possibilities, by the polynomials that vanish on the projections of this set, and this gives a map to $K^n$. In the other case it is determined by residues, and this gives a map to $k^n$.

**Second step: the field** (files in `Formalized/P0021/Subsets`). Now the universe of $M$ may be taken to be a definable subset of $K^n$. If it is a subset of $k^n$, then the following is applied to an elementary extension of the field $k$ that has a nontrivial valuation. The field $K$ is replaced by a saturated elementary extension, and $M$ by the extension that is defined by the same formulas.

* *Counting* (`Near`, `Openness`, `CountLemma`). An isolated solution of a system of polynomial equations with as many equations as unknowns persists if the parameters are moved a little. By counting the common points of a definable set and two curves one sees that certain algebraic relations in $M$ remain true for limits of generic points.
* *Dimension one* (`DimensionOne`). The universe of $M$ has dimension at most one. The proof uses a theorem of R. Hartshorne, that a complete intersection is connected in codimension one (`Common/CompleteIntersection`).
* *Labels* (`Curves` and the files up to `LabelsExist`). The elements of a small ball in $K$ are represented by parameters of curves in $M$. The parameter of $x + y$ is algebraic in $M$ over those of $x$ and $y$, and for infinitely many $l$ the parameter of $lx$ is algebraic over that of $x$, up to translations.
* *The group and the field* (`Normal` and the files up to `Field`). The translations by the elements of the ball give a strongly minimal commutative group $V$ that is interpretable in $M$. The multiplications by infinitely many elements of $K$ belong to a definable family of subgroups of $V \times V$, and from this family one obtains an interpretation of the field $K$.
* *The end* (`Transfer`, `Answer`). If a field is interpretable in an elementary extension of $M$, then the same formulas with other parameters define a field in $M$. It is infinite, because every equation $x^2 + x = a$ has a solution in it.

**Which field it is** (files in `Formalized/P0021/Field`).

* *The isomorphism* (`RingGraph`, `Transfer`, `PureField`, `PointIsomorphism`). In the saturated extension the interpreted field is $K$ itself, and the map from the representatives of its elements to $K$ is definable in the valued field. That certain formulas define such an interpretation is a definable condition on their parameters. So there is one for the given $K$ and $M$, too. If the universe of $M$ is a subset of $k^n$, then one obtains an isomorphism that is definable in an elementary extension of $k$ with a valuation. The graph of this isomorphism is contained in a relation with finite fibres that is definable without the valuation, and with a smallest relation of this kind one sees that the isomorphism itself is definable without the valuation.
* *The structure on the field* (`Dimension`, `Zeros`, `PlaneCurves`, `Families`, `Purity`). Every subset of $F$ that is definable in $M$ is finite or cofinite. If an irreducible plane curve over $F$ had two disjoint infinite subsets that are definable in $M$, then generic polynomials of bounded degree would have too many zeros on the curve. From this it follows, by induction on the number of variables, that all subsets of powers of $F$ that are definable in $M$ are definable in the field.
* *Structures that are not 1-based* (`InterpretedExtension`, `SaturatedInterpretation`, `StronglyMinimalSets`, `QuotientTransfer`). A strongly minimal set that is definable in an elementary extension of $N$ and is not locally modular is moved to the structure that the formulas of $N$ define in a saturated extension of $K$. There the theorem gives a field and an isomorphism, and the formulas that define them are transferred to $N$ and $K$.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| First step: the setting | a saturated extension of $K$, generic points and the dp-rank | $K$ is arbitrary; the statements are about definable families, with explicit bounds for finite sets |
| First step: $M$ is not related to $`K/\mathcal{O}`$ | by a theorem on local linearity (Theorem 5.3): a definable subset of a power of $`K/\mathcal{O}`$, if it is made small enough, agrees near a given point with a coset of a definable subgroup | the statement on germs (Proposition 4.1 of the paper), for families of sets, is sufficient |
| Facts 2.1 and 7.2 on algebraically closed valued fields | quoted | proved in the form in which they are needed |
| Second step, and Theorem 1.2(ii) | quoted: Theorem 11.5 and Corollary 11.6 of Castle, Hasson and Ye | another proof, for what the paper needs of these two theorems |
| Corollary 1.3 | for structures of finite Morley rank | without this hypothesis; the proof follows that of the paper |

The plan of the second step is that of the proof for structures in o-minimal fields in another paper of the same project, *Zilber's trichotomy holds for strongly minimal structures interpreted in o-minimal structures*, <https://model-theory.github.io/papers/P0010/>. The theorem there is Peterzil's conjecture. We regard it as a theorem of B. Castle and A. Hasson, who have announced a proof (*Strongly minimal relics of T-convex fields*, Model Theory 5 (2026), [page 184](https://doi.org/10.2140/mt.2026.5.179)). The general lemmas on strongly minimal structures are in the folder [`Formalized/Common/Trichotomy`](../Formalized/Common/Trichotomy).

Not formalized: Theorems 1.4, 1.5 and 5.3, on the local linearity of $`K/\mathcal{O}`$, and Remark 7.5 on $`C`$-minimal fields. Remark 7.4, by which an infinite set cannot be embedded both in a power of $K$ and in a power of $k$, is a part of the proof of Theorem 1.2(ii) (`P0021.finite_of_embeds`).

The file `Formalized/P0021/Main.lean` contains two more theorems: a strongly minimal structure on a definable subset of a power of $`K/\mathcal{O}`$ is locally modular (`P0021.isLocallyModular_of_quotient`), and no infinite field is definable in a power of $`K/\mathcal{O}`$ (`P0021.finite_of_field`). The proofs of the four compared theorems do not use them, and they do not use the file `Fields`, which belongs to the second one. The file `Formalized/Common/IndependenceProperty.lean` is loaded with another file, and they do not use it either.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). All three are under the Apache License 2.0. The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes, and some lemmas from a later version of TauCeti are copied to `Formalized/Vendor`. The definition of strongly minimal structures in `Challenge.lean` is taken from PaperLib.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
