# Castle and Hasson's theorem, conjectured by Peterzil: another proof

Peterzil's conjecture says that a strongly minimal structure that is interpreted in an o-minimal structure and is not locally modular interprets an algebraically closed field. **This is Castle and Hasson's theorem:** Benjamin Castle and Assaf Hasson have announced it in [*Strongly minimal relics of $`T`$-convex fields*](https://doi.org/10.2140/mt.2026.5.179), Model Theory 5 (2026), no. 2, 179–228, on page 184. Their proof has not yet appeared. The files contain another proof.

This proof is in [Lean 4](https://lean-lang.org/) and is about structures that are interpreted in an arbitrary o-minimal structure. The theorems are Theorem 1.2 and Corollary 1.3 of the paper

> *Zilber's trichotomy holds for strongly minimal structures interpreted in o-minimal structures*, version 5 of 1 January 2027, <https://model-theory.github.io/papers/P0010/>.

**The statements in Lean are those of the paper**, and both are proved in full. **The proof differs in part from the one in the paper**, and it quotes no theorem from the literature; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the five theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

B. Zilber conjectured that every strongly minimal structure that is not locally modular interprets an algebraically closed field. E. Hrushovski refuted this in general. In 2005, Y. Peterzil asked whether it holds for strongly minimal structures that are interpretable in o-minimal structures (see P. Kowalski and S. Randriambololona, *Strongly minimal reducts of valued fields*, [arXiv:1408.3298v2](https://arxiv.org/abs/1408.3298v2), page 1). For expansions of fields this is Conjecture 2 in B. Castle, *The o-minimal Zilber conjecture in dimension greater than 2*, Adv. Math. 502 (2026), [arXiv:2406.09285v1](https://arxiv.org/abs/2406.09285v1):

> Suppose $R$ is an o-minimal expansion of a real closed field, and $M$ is a non-locally modular strongly minimal $`R`$-relic. Then $M$ interprets a copy of the algebraically closed field $R[i]$.

An $`R`$-relic is a structure whose definable sets are all interpretable in $R$. The o-minimal dimension of $M$ is $2$: A. Hasson, A. Onshuus and Y. Peterzil ([arXiv:math/0702748v1](https://arxiv.org/abs/math/0702748v1)) excluded the dimension $1$, and Castle the dimensions above $2$. P. E. Eleftheriou, A. Hasson and Y. Peterzil ([arXiv:1810.01650v3](https://arxiv.org/abs/1810.01650v3), Theorem 9.5) proved the conjecture for the structures of dimension $2$ that expand a group. So Castle reduced the conjecture to one step: if $M$ has the dimension $2$, then $M$ interprets a strongly minimal group. Castle and Hasson announce that they have proved it. By their description the proof uses the main ideas of Castle's paper, supplemented with a new and local version of the paper of Eleftheriou, Hasson and Peterzil.

In the paper of their announcement ([arXiv:2410.22442v1](https://arxiv.org/abs/2410.22442v1), Corollary 3.7) they also show that the case of an arbitrary o-minimal structure with a dense order follows from the case of expansions of real closed fields.

Let $U$ be an o-minimal structure. Its order need not be dense. Let $M$ be a strongly minimal structure that is interpreted in $U$ and that is not locally modular. Interpretations may use parameters.

* **The field** (`P0010.interprets_field_on_interval`). There is a real closed field $J$ that is definable in $U$, whose universe is an open interval of $U$ and whose order is the order of $U$. The algebraically closed field $J[i]$ is interpretable in $M$, its universe is a strongly minimal set, and the isomorphism between the interpreted field and $J[i]$ is definable in $U$. There is a relation between the elements of $J[i]$ and the elements of $M$ that is interpretable in $M$ and whose two projections have finite fibres and images with finite complements.
* **Expansions of fields** (`P0010.interprets_field_adjoin_i`). If $U$ is an expansion of an ordered field $R$, then $R$ is real closed, and the first theorem holds with $R$ in place of $J$.
* **The only field** (`P0010.exists_definable_ringEquiv`). Let $U$ be an expansion of an ordered field $R$. Every algebraically closed field that is interpretable in $M$ is isomorphic to $R[i]$, by an isomorphism that is definable in $R$. This is a case of a theorem of M. Otero, Y. Peterzil and A. Pillay (*On groups and rings definable in o-minimal expansions of real closed fields*, Bull. Lond. Math. Soc. 28 (1996), 7–14, [doi:10.1112/blms/28.1.7](https://doi.org/10.1112/blms/28.1.7), Theorem 1.1).
* **The dimension** (`P0010.dimension_eq_two`). If $U$ is an expansion of an ordered field, then the dimension of $M$ is $2$. This was known, as explained above. Here it follows from the second theorem.
* **The group** (`P0010.interprets_stronglyMinimal_group`). A strongly minimal group is interpretable in $M$, namely the additive group of the field. There is no assumption on the dimension of $M$.

So the second theorem contains the conjecture for expansions of fields, and the first one answers the question of Peterzil for all o-minimal structures. If the order of $U$ is discrete, then there is no field $J$; so every strongly minimal structure that is interpreted in such a structure $U$ is locally modular.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| o-minimal structures | `FirstOrder.Language.IsOMinimal` |
| strongly minimal structures, groups and fields | `FirstOrder.Language.IsStronglyMinimal`, `FirstOrder.Language.InterpGroup.IsStronglyMinimal`, `P0010.InterpRing.IsStronglyMinimal` |
| locally modular structures, by families of plane curves | `P0010.IsLocallyModular`, with the rank `P0010.HasRank` |
| structures, groups and fields that are interpreted in a structure | `P0010.InducedReduct`, `FirstOrder.Language.InterpGroup`, `P0010.InterpRing` |
| the set $\Gamma$ in Theorem 1.2(iv) | `P0010.InterpRing.IsDefinableRel`, `P0010.IsFiniteCorrespondence` |
| the dimension | `P0010.HasDim`, for a definable set that contains exactly one representative of every element of $M$ |
| **Theorem 1.2** | **`P0010.interprets_field_on_interval`** |
| **Theorem 1.2, last sentence**, for expansions of ordered fields; it contains the first statement of **Corollary 1.3(i)** | **`P0010.interprets_field_adjoin_i`** |
| **Corollary 1.3(i)**, second statement | **`P0010.exists_definable_ringEquiv`** |
| **Corollary 1.3(ii)**, the dimension | **`P0010.dimension_eq_two`** |
| **Corollary 1.3(ii)**, the existence of the group, here for all o-minimal structures | **`P0010.interprets_stronglyMinimal_group`** |

The definition of local modularity is that of B. Castle, *Zilber's restricted trichotomy in characteristic zero*, [arXiv:2209.00730v1](https://arxiv.org/abs/2209.00730v1), Definition 2.28 and Remark 2.29: there is no definable family of plane curves $C_s$ with a set of parameters $s$ of rank $2$ such that for every $s$ the set $C_s \cap C_{s'}$ is infinite for only finitely many parameters $s'$. In Lean the rank of a definable set is defined by counting. For definable sets in a strongly minimal structure this is the Morley rank; see Section 2.1 of the paper. The dimension of a set $A$ of tuples is at least $d$ if for some choice of $d$ coordinates the projection of $A$ to these coordinates contains an open box. For definable sets this is the usual dimension (proved in [`Formalized/P0010/General/Dimension.lean`](../Formalized/P0010/General/Dimension.lean)).

## The proof in Lean

Steps 1 to 7 are about an o-minimal expansion $R$ of an ordered field, and step 8 reduces the general case to this one. The names below are files in `Formalized/P0010`, if nothing else is said. The main files are [`Formalized/P0010/General/FieldTheorem.lean`](../Formalized/P0010/General/FieldTheorem.lean), for expansions of ordered fields, and [`Formalized/P0010/General/Theorem.lean`](../Formalized/P0010/General/Theorem.lean), for the general case.

**1. A saturated extension** (`Setup/Basic`, `Setup/Extension`, `Setup/Coordinates`, `BigPair`). Let $K$ be a saturated elementary extension of $R$, and let $M_1$ be the corresponding extension of $M$. The elements of $M_1$ are represented by points of $K^d$, where $d$ is the dimension of $M$. The facts on dimension, on generic points and on derivatives of definable functions are in `Formalized/Common/Generic`.

**2. A family of curves** (`Formalized/Common/Trichotomy/Excellent`, `Curves`). Since $M$ is not locally modular, there is a definable family of plane curves $C_s \subseteq M_1^2$ whose parameters $s$ are points of $M_1^2$, too. Near a generic point $(p, q)$, the curves through this point are graphs of functions from $K^d$ to $K^d$. So each of them has a derivative at $p$, a linear map of $K^d$.

**3. Vectors as parameters of curves** (`VectorLemma`, `Theta`, `NearPoints`). Fix a generic vector $v \in K^d$. A curve through $(p, q)$ is determined, up to finitely many possibilities, by the image of $v$ under its derivative. So the vectors $w + \xi$, for a fixed vector $w$ and infinitesimal $\xi$, correspond to curves. One coordinate of the parameter of the curve is an element of $M_1$, the *label* of $\xi$.

**4. Sums are algebraic** (`CountLemma`, `Calculation`, `LabelGroup`). The label of a generic sum $\xi + \eta$ is algebraic in $M_1$ over the labels of $\xi$ and $\eta$ and finitely many fixed elements. This follows from a lemma on limits of algebraic relations. For its proof one counts the common points of a definable set and two curves of the family.

**5. The group** (`Frame`, `Formalized/Common/Trichotomy/FrameSort`, `FrameQuotient`, `GermAux`, `Germ`). By step 4, the label of the difference of $x$ and $y$ is known, up to finitely many possibilities, from the labels of $x$ and $y$. The definable maps that preserve this information for almost all pairs $(x, y)$, modulo equality at almost all points, form a group that is interpretable in $M_1$ (`Formalized/Common/GenericIsometry.lean`). It is infinite, because it contains the translations by infinitesimal vectors. It has a strongly minimal subgroup $V$ of finite index (`Formalized/Common/MinimalSubgroup.lean`), and $V$ contains these translations, too.

**6. The field** (`LabelField`, `Endomorphism`, `Slopes`, `Identification`). In the same way as in step 4, the multiplication of vectors by certain matrices, which are quotients of derivatives of curves, is algebraic for the labels. It gives definable endomorphisms of the group $V$, which contains an infinitesimal neighbourhood of $0$ in the additive group $K^d$. A strongly minimal group with sufficiently many definable endomorphisms is the additive group of a field (`Formalized/Common/ZilberField.lean`). The elements of this field act on $K^d$ as matrices, and it follows that the field is isomorphic to $K[i]$.

**7. The universe of the field, and the way back to $M$** (`General/FieldData`, `General/FieldTransfer`, `General/Minimal`). For every strongly minimal set that is interpretable in $M_1$ there is a definable relation between this set and $M_1$ whose projections have finite fibres and images with finite complements (`Formalized/Common/FiniteCorrespondence.lean`). The field, the isomorphism and such a relation are transferred from $K$ and $M_1$ to $R$ and $M$. By means of the relation one sees that the additive group of the field in $M$ has a strongly minimal subgroup of finite index. Since the field has characteristic zero, this subgroup is the whole group. So the universe of the field is a strongly minimal set, and its additive group is the group of the fifth theorem.

**8. Arbitrary o-minimal structures** (`General`). Let $U$ be an o-minimal structure. It is enough to find a definable ordered field on an interval $J$ of $U$ and finitely many definable maps from powers of $J$ to $M$ whose images cover $M$: then $M$ is interpreted in the structure that $U$ induces on $J$, and this is an o-minimal expansion of an ordered field (`FinalStep`, `Conclusion`).

* *Dense orders without end points* (`Curve`, `BoxChoice`, `MaxBox`, `NotCoherent`, `Cover`, `DenseCover`). Let $r$ be the largest number for which there is a definable map with finite fibres from an open box in $U^r$ to $M$. The points of such a box take the place of generic points. Suppose that every definable family of functions on an interval had the following property on a smaller box of parameters and a smaller interval: if two functions of the family have the same value at a point, then they agree to the right of this point. Then there would be too many pairs of curves in $M$ with an infinite intersection. So there is a definable family that nowhere has this property, and such a family gives a definable ordered field on an interval (`Formalized/P0109/General/Field`). By another argument with curves through two points, $M$ is covered by images of powers of this interval.
* *Sequences of consecutive elements* (`Discrete/Sequence`, `Separated`, `Shift`, `Trivial`, `Choice`, `Constant`). Let $e_0, e_1, \dots$ be elements of $U$ such that each is the immediate successor of the one before. A definable relation has a constant truth value for all tuples $(e_{x_1}, \dots, e_{x_m})$ for which $x_1$ and the differences $x_{j+1} - x_j$ are large. It follows that a definable function with values in $U$ depends on at most one of the indices. By means of a family of curves in $M$ we show that every definable map from $U$ to $M$ is eventually constant along such a sequence.
* *The reduction to dense orders* (`Discrete/Parts`, `Orthogonal`, `DenseCore`, `InducedLanguage`, `Theorem`). By the last statement, $M$ is covered by the images of finitely many definable maps from powers of the set of all elements without immediate successor and predecessor. Together with finitely many further points, almost all of these elements form a dense o-minimal structure without end points, and $M$ is interpreted in it.

**9. The corollary** (`General/DefinableField`, `General/Dimension`, `General/DimensionTwo`). Let $F$ be an algebraically closed field that is interpretable in $R$. In the saturated extension the elements of $F$ are represented by points of $K^d$. Let $a$ be a generic element. The map $z \mapsto a + t(z - a)$ on $F$ has the fixed point $a$ and is differentiable there, for every $t$ in $F$. The derivatives at $a$ give a homomorphism of rings from $F$ to the matrices over $K$, and it follows as in step 6 that $F$ is isomorphic to $K[i]$. That there is a definable isomorphism is expressed by a first-order condition on its parameters, and so there is one over $R$ as well. This is the proof in the paper. The dimension of $M$ is the dimension of $R[i]$, because of the relation between the field and $M$ with finite fibres in the second theorem.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Calculations with curves | sums and products of derivatives, which are matrices | sums of vectors, and products of matrices and vectors |
| The group | the additive group of the field | constructed first, as a group of definable maps (step 5) |
| The field | affine maps whose coefficients are derivatives of curves give a field configuration, and the field configuration theorem of E. Hrushovski is quoted | from definable endomorphisms of the group (step 6); nothing is quoted |
| The relation between the field and $M$ | comes from the field configuration theorem | exists for every strongly minimal set (step 7) |
| Arbitrary o-minimal structures (Appendix A) | in a saturated elementary extension of the given structure; the trichotomy theorem of Y. Peterzil and S. Starchenko is quoted and, for orders that are not dense, the theorem of A. Pillay and C. Steinhorn on elementary extensions of o-minimal structures | in the given structure, without saturation; nothing is quoted (step 8) |

Steps 1 to 3, the lemma on limits in step 4 and step 9 are the same as in the paper, up to details.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) (o-minimal structures, real closed fields, saturated models) and [PaperLib](https://github.com/google-deepmind/formal-papers) (definable functions of one variable in o-minimal structures, real closed fields, and the definitions of o-minimal and of strongly minimal structures). The files in `Formalized/Vendor` are copied from a later version of TauCeti; most of them are on the decomposition of definable sets into cells and on their dimension. All three projects are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
