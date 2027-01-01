# Minimal fields are algebraically closed

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorems, 1.1, 1.2 and 1.3, of Corollaries 1.4, 1.5 and 3.1, of Theorem 8.3 and of Proposition 8.5 of the paper

> *Minimal fields are algebraically closed*, anonymath:99YEVVTZ56GGv1, <https://anonymath.ai/papers/99YEVVTZ56GG>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the main places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the eleven theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

An infinite structure is *minimal* if each of its subsets that is definable with parameters is finite or has a finite complement. Minimality is a condition on a single structure, and its elementary extensions need not be minimal. By quantifier elimination, algebraically closed fields are minimal. K.-P. Podewski (*Minimale Ringe*, 1975) conjectured the converse. K. Krupiński, P. Tanović and F. O. Wagner, *Around Podewski's conjecture*, Fund. Math. 222 (2013), [arXiv:1201.5709v2](https://arxiv.org/abs/1201.5709v2), state it as follows: *A minimal field is algebraically closed.*

F. O. Wagner proved the conjecture in positive characteristic ([*Minimal fields*](https://doi.org/10.2307/2695078), J. Symb. Log. 65 (2000)). In characteristic zero it was known in special cases, among them uncountable fields, minimal fields that are not the model-theoretic algebraic closure of a finite set (see K. Fukuzaki, [*On minimal fields*](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1390-5.pdf), Lemma 2), large fields (J. Koenigsmann), bounded fields (G. Conant, J. Freitag, C. Terry and J. Ye, [arXiv:2611.31356v2](https://arxiv.org/abs/2611.31356v2)), and fields on which every definable partial order is definable from equality (Krupiński, Tanović and Wagner).

A. Henriksson has also proved the conjecture in characteristic zero, by another proof, which has a proof in Lean as well: *A proof of Podewski's conjecture in characteristic zero*, hexagon:2612.12063v1 (2026), <https://hexagonmath.org/2612.12063>. Parts of the other results are known as well; they are named below. Whether the other results of this entry are new is not known.

* **Podewski's conjecture** (`P0095.isMinimal_iff_isAlgClosed`, `P0095.isAlgClosed_of_isMinimal_expansion`). A field is minimal if and only if it is algebraically closed. If a minimal structure is a field with additional structure, then this field is algebraically closed.
* **Partial orders** (`P0095.partial_order_definable_from_equality`). Every strict partial order on a minimal field that is definable with parameters is definable with parameters from equality alone. In characteristic zero this is Conjecture 2 of Krupiński, Tanović and Wagner. They proved, in every characteristic, that a minimal field has no definable strict partial order with an infinite chain for which incomparability is an equivalence relation (Theorem 3 there).
* **Minimal rings** (`P0095.isMinimal_ring_dichotomy`). If an associative ring, possibly without identity, is minimal, then all products are zero, or the ring is an algebraically closed field.
* **Cutting out finite sets** (`P0095.not_isLocallyFinite_iff_cutting_out`). A field $K$ is *locally finite* if each of its finite subsets generates a finite subfield. The field $K$ is not locally finite if and only if for every finite set $B \subseteq K$ there is a finite set $\Omega \subseteq K$ with the following property. For every finite set $S \subseteq K$ that contains $\Omega$ and for every $A \subseteq B$ there is a fractional linear transformation $g$ without pole in $B$ such that $A = \lbrace b \in B : g(b) \in S \rbrace$.
* **Arithmetic** (`P0095.arithmetic_of_cofinal_family`). Let $K$ be a field with additional structure that is not locally finite. Suppose that some uniformly definable family of finite subsets of $K$ is *cofinal*, which means that every finite subset of $K$ is contained in a member of the family. Then the family of all finite subsets of $K$ is uniformly definable. For every element $\theta$ of $K$ that is transcendental over the prime field, the set of all powers $\theta^n$ is definable in $K$, and in characteristic zero the set of the natural numbers is definable in $K$. A structure that is isomorphic to $(\mathbb N, +, \cdot)$ is definable in $K$. For global fields $K$ the finite subsets are uniformly definable already in the field $K$ alone, by a theorem of R. S. Rumely (1980), and the same holds for all infinite finitely generated fields of characteristic different from $2$, by a theorem of P. Dittmann and F. Pop ([*Characterizing finitely generated fields by a single field axiom*](https://doi.org/10.4007/annals.2023.198.3.4), Ann. of Math. 198 (2023), [arXiv:2012.01307v2](https://arxiv.org/abs/2012.01307v2), page 1 and Theorem 1.2). The way from the finite sets to arithmetic is known; see J. Koenigsmann, *Undecidability in number theory*, [arXiv:1309.0441v1](https://arxiv.org/abs/1309.0441v1), Lemma 2.15, and A. Berarducci and F. Gallinaro, *Projective curves and weak second-order logic*, [arXiv:2503.10473v5](https://arxiv.org/abs/2503.10473v5), Section 3.
* **Fields that are a part of a structure** (`P0095.arithmetic_of_cofinal_family_of_part`, `P0095.undecidable_of_cofinal_family`, `P0095.wild_of_cofinal_family`). The theorem on arithmetic is also true if $K$ is only a part of a structure $M$. This means that $K$ is a definable subset of $M$ with definable operations, for example one of several sorts. If the language is finite, then the theory of $M$ is undecidable. Some definable subset of $K$ is infinite and has an infinite complement in $K$. There is a formula $\psi(x, z)$, where $x$ is a single variable for elements of $K$, that has the independence property, the strict order property and the tree property of the second kind. And the Grothendieck ring of $M$ is the zero ring.
* **Finite subsets of arbitrary infinite fields** (`P0095.finite_subsets_definable_of_cofinal_family`). If some uniformly definable family of finite subsets of $K$ is cofinal, then the family of all finite subsets of $K$ is uniformly definable also for the infinite fields $K$ that are locally finite.
* **Fields with few definable sets** (`P0095.isMinimal_of_finitely_many_classes`). Let $K$ be an infinite field, possibly with additional structure, whose definable subsets fall into only finitely many classes, if two sets whose symmetric difference is finite belong to the same class. Then $K$ is minimal, and so it is algebraically closed. B. Poizat proved in positive characteristic that such a field is algebraically closed ([*Quelques tentatives de définir une notion générale de groupes et de corps de dimension un et de déterminer leurs propriétés algébriques*](https://doi.org/10.1142/S1793744209000043), Confluentes Math. 1 (2009), Section 4).

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| minimal structures | `FirstOrder.Language.IsMinimal` |
| fields and rings with additional structure | `P0095.DefinesRing` |
| locally finite fields | `P0095.IsLocallyFinite` |
| uniformly definable families, cofinal families of finite sets | `P0095.IsUniformlyDefinable`, `P0095.HasCofinalFamily` |
| a structure isomorphic to $(\mathbb N, +, \cdot)$ is definable | `P0095.DefinesNat` |
| a structure contains a field (Section 1), cofinal families in this case | `P0095.IsDefinableRing`, `P0095.HasCofinalFamilyOn` |
| the theory of a structure is undecidable | `P0095.HasUndecidableTheory`, with `P0095.formulaCode`, `P0095.termCode` |
| the independence property, the strict order property and the tree property of the second kind of a formula | `P0095.HasIndependencePropertyOn`, `P0095.HasStrictOrderPropertyOn`, `P0095.HasTreePropertyTwoOn` |
| the Grothendieck ring (Section 3) | `P0095.grothendieckRelations`, with `P0095.DefinableSets`, `P0095.InDefinableBijection` |
| **Theorem 1.1**, without additional structure and with the converse | **`P0095.isMinimal_iff_isAlgClosed`** |
| **Theorem 1.1** | **`P0095.isAlgClosed_of_isMinimal_expansion`** |
| **Theorem 1.2** | **`P0095.not_isLocallyFinite_iff_cutting_out`** |
| **Theorem 1.3** (i) to (iii), if the field is the whole structure | **`P0095.arithmetic_of_cofinal_family`** |
| **Theorem 1.3** (i) to (iii) | **`P0095.arithmetic_of_cofinal_family_of_part`** |
| **Theorem 1.3** (iv) | **`P0095.undecidable_of_cofinal_family`** |
| **Corollary 3.1** | **`P0095.wild_of_cofinal_family`** |
| **Theorem 8.3** | **`P0095.finite_subsets_definable_of_cofinal_family`** |
| **Proposition 8.5** | **`P0095.isMinimal_of_finitely_many_classes`** |
| **Corollary 1.4** | **`P0095.partial_order_definable_from_equality`** |
| **Corollary 1.5** | **`P0095.isMinimal_ring_dichotomy`** |

In Mathlib a structure has only one sort. As usual, a structure with several sorts is regarded as a structure with one sort: its elements are those of the disjoint union of the sorts, and there is a predicate for each sort. So a field that is one of the sorts is a definable subset of the structure. The library proves that this does not change the definable sets (`P0095.ManySorted.definable_iff`), and it proves Theorem 1.3 (i) to (iii) also for structures with several sorts themselves (`P0095.ManySorted.DefinesRing.arithmetic_of_hasCofinalFamily`).

## The proof in Lean

The main file is [`Formalized/P0095.lean`](../Formalized/P0095.lean). The explanations at its beginning and in `Formalized/P0095/Sorts.lean`, `Formalized/P0095/Sorts/Defs.lean` and `Formalized/P0095/Sorts/Wild.lean` also name files that are not here. These files prove other statements of the paper, which the theorems of this entry do not need.

**1. Positive characteristic** (`Formalized/P0095/PosChar.lean`). This is the proof of Wagner. In a minimal field $K$ of characteristic $p > 0$, every element is an $`n`$-th power for all $n > 0$ and has the form $x^p - x$. Hence $K$ contains an algebraic closure $k$ of the field with $p$ elements. For any finite set of elements of $k$, some power of the Frobenius map fixes all of them, and an element outside of $k$ has infinitely many images under the powers of this map. It follows that the field $k$ is an elementary substructure of the field $K$, and so $K$ is algebraically closed.

**2. Cutting out finite sets.** Let $K$ be a field that is not locally finite, and let $S$ be a finite subset that contains a large enough finite set $\Omega$. First, let a nonempty finite family of pairs of distinct points be given. If $\Omega$ is large enough for this family, then some fractional linear transformation maps exactly one point of the pair into $S$, for more than a twentieth of the pairs. This uses the values of random polynomials, or finite groups of such values in positive characteristic (`Formalized/P0095/Neighbours.lean`, `Formalized/P0095/CutPosNeighbours.lean`). One may assume that $K$ is countable. For the pairs $(x, x+1)$ one then obtains in the limit an ergodic action of the group $(K, +)$ on a probability space, with a set $E$ whose measure is neither $0$ nor $1$ (`Formalized/P0095/Ergodic.lean`). Secondly, for suitable $u$ in $K$, the translations by $l/(u-b)$ for the elements $b$ of $B$ behave almost like independent ones, on average over $l$ in $K$ (`Formalized/P0095/JointErgodicity.lean`). So for every $A \subseteq B$ there are $u$ and $l$ such that, with positive probability, exactly the translates that belong to elements of $A$ lie in $E$ (`Formalized/P0095/Pattern.lean`). This gives the transformation $g$ (`Formalized/P0095/Cutting.lean`, `Formalized/P0095/CutPos.lean`). For the converse, let $K$ be infinite and locally finite, and let $S$ be a finite subfield that contains a set $B$ of four elements. A transformation that maps three elements of $S$ into $S$ maps all elements of $S$ into $S$, except for its pole. So no transformation without pole in $B$ cuts out three of the four elements of $B$ (`Formalized/P0095/CuttingOut.lean`).

**3. Arithmetic** (`Formalized/P0095/Arithmetic.lean`). By step 2, every finite set is cut out from one member of the given family by another one. So it is determined by the parameters of two members and the four coefficients of a transformation, and formulas may contain quantifiers over finite sets. In characteristic zero, the natural numbers are the iterates of $0$ under $x \mapsto x+1$, and iterates can be described with finite sets. In positive characteristic, the powers of a transcendental element take the place of the numbers. The product of two numbers is then described by a finite set that records its computation. The same argument works for a field that is a part of a structure (`Formalized/P0095/Sorts.lean`). For the undecidability one considers all structures that are defined by the same formulas with other parameters and that satisfy the axioms of Robinson's arithmetic. The sentences that are true in all of them form a consistent theory that contains Robinson's arithmetic, and so this theory is undecidable. It could be decided if the theory of the given structure could be decided. What is needed on Robinson's arithmetic comes from PaperLib. In `Formalized/P0095/Sorts/Codes.lean` the result is stated with explicit codes of formulas.

**4. The quantifier "for all but finitely many"** (`Formalized/P0095/Naturals.lean`, `Formalized/P0095/Orders.lean`, `Formalized/P0095/LocallyFinite.lean`). In a minimal field this quantifier preserves definability. If it did not commute with itself for some definable relation, then some uniformly definable family of finite sets would be cofinal, and by step 3 an infinite set with an infinite complement would be definable. This is impossible in a minimal field. Step 3 does not apply to locally finite fields. For them one needs another argument, with quantifiers over finite sets that are closed under the multiplication.

**5. Characteristic zero** (`Formalized/P0095/Dimension.lean`, `Formalized/P0095/Symmetric.lean`). By step 4 and a theorem of Krupiński, Tanović and Wagner, a minimal field $K$ of characteristic zero is algebraically closed. Otherwise there is a proper finite extension in which all elements outside of $K$ have the same degree $n$ over $K$. By counting dimensions, the generic monic polynomial of degree $n$ is irreducible. But it has a root in $K$, because a polynomial that is not constant takes all but finitely many values in $K$.

**6. The other theorems.** A minimal field with additional structure is also minimal as a field without it (`Formalized/P0095/Structures.lean`). For a definable partial order on a minimal field, step 4 shows that only finitely many elements are comparable with infinitely many others, and that only finitely many pairs of comparable elements lie outside of this finite set. For each of its elements, the sets of all larger and of all smaller elements are finite or have finite complements. So the order is definable from equality (`Formalized/P0095/Orders.lean`). In a minimal ring, a definable endomorphism of the additive group is zero or surjective with a finite kernel. So if not all products are zero, the ring is a division ring. Its multiplication is commutative because every minimal group is abelian, a theorem of J. Reineke that is proved here as well (`Formalized/P0095/Rings.lean`). That algebraically closed fields are minimal follows from quantifier elimination (`Formalized/P0095/Converse.lean`).

**7. Consequences of step 3** (`Formalized/P0095/Sorts/Wild.lean`). A single formula $\psi(x, z)$ defines all finite subsets of $K$, for suitable values of $z$. So it has all patterns that one can make of finite sets, in particular the three in Corollary 3.1. The set $N$ of the natural numbers, or of the powers of a transcendental element, is definable, and $x \mapsto x + 1$ or the multiplication by this element is a bijection from $N$ to $N$ without one point $e$. So for every definable set $X$ the sets $X \times N$ and $X \times (N \setminus \lbrace e \rbrace)$ have the same class in the Grothendieck ring, and the class of $X \times \lbrace e \rbrace$, which is the class of $X$, is zero.

**8. Fields with few definable sets** (`Formalized/P0095/FewSets.lean`). If there are only finitely many classes, then two different translations act on them in the same way. It follows that every definable set is equal to all its translates up to finite sets. So every infinite definable subgroup of the additive or of the multiplicative group is the whole group. If some definable set $X$ is infinite and has an infinite complement, then the sets of all $x$ such that exactly one of $x$ and $x + a$ lies in $X$ are finite, and the unions of two of them form a cofinal family. By step 3, or by its counterpart for locally finite fields, this gives a definable set that contradicts what we have shown before.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Podewski's conjecture in positive characteristic | the first part of Wagner's proof for locally finite fields, and Theorem 1.2 for all others | Wagner's proof for all fields |
| Theorem 1.2, the characteristic | all characteristics at the same time, with random polynomials | random polynomials in characteristic zero, finite additive groups in positive characteristic |
| Theorem 1.2, pairs of points | more than a tenth of given pairs $(x, x+1)$ | more than a twentieth of arbitrary given pairs |
| Theorem 1.2, the averages in ergodic theory | over a sequence of finite sets that are almost invariant under translations | with an invariant mean on the field |
| Theorem 1.2, the ergodic measure | an extreme point of a compact convex set of invariant measures | an ergodic component of an invariant measure |
| Characteristic zero, step 5 | without a notion of dimension | with a dimension for definable sets of tuples |

Smaller differences are named at the beginning of the Lean files.

Not part of this entry: Corollary 8.4, by which no uniformly definable family of finite subsets of a minimal field is cofinal (the library has it, `P0095.not_hasCofinalFamily_of_isMinimal`), the other steps of the proof, and the remarks, examples and questions of the paper.

### More in the library

The following results are not compared.

* Theorem 1.3 for a field that is interpretable in a structure, that is, the quotient of a definable set of tuples by a definable equivalence relation (`P0095.ImaginarySort.DefinesRing.arithmetic_of_hasCofinalFamily`, `P0095.ImaginarySort.DefinesRing.isUndecidable_completeTheory`), and the undecidability for all languages whose symbols are numbered in a computable way (`P0095.IsDefinableRing.isUndecidable_completeTheory`).
* An infinite field $K$, possibly with additional structure, is minimal if and only if $X + 1$ and $X$ have a finite symmetric difference for every definable set $X \subseteq K$ (`P0095.isMinimal_iff_almostEqual_add_one`). And $K$ is minimal if, for every single formula $\varphi(x, y)$, the sets that are defined by $\varphi(x, c)$, for all tuples $c$, fall into only finitely many classes (`P0095.isMinimal_of_forall_finite_classes`).

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The definition of minimal structures is that of PaperLib. The files of PaperLib that the proof needs are in the folder [`PaperLib`](../PaperLib), without changes. All of them are under the Apache License 2.0.

## Other proofs in Lean

The proof here uses neither of these two.

* The project [open-math-agents](https://github.com/lefttosolve2/open-math-agents/pull/270626) has a proof of step 5 (2026). It proves the conjecture for those minimal fields of characteristic zero in which the quantifier "for all but finitely many" commutes with itself.
* The proof in Lean of A. Henriksson, whose paper is named above, is [podewski-lean](https://github.com/ad-he-nx/podewski-lean/tree/851a0958db82607e79e9f9dbd99df45ce2def4d2) (2026). It proves the conjecture in characteristic zero, and that no minimal field of characteristic zero, with or without additional structure, has a uniformly definable cofinal family of finite sets.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
