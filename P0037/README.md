# Stable fields of finite generic weight

**Every infinite stable field whose generic type has finite weight is separably closed.** In characteristic zero it is algebraically closed. This answers Conjecture 0.3 of K. Krupiński and A. Pillay, [*On stable fields and weight*](https://arxiv.org/abs/0909.5623), J. Inst. Math. Jussieu 10 (2011).

The [Lean 4](https://lean-lang.org/) proof adapts the argument for Theorem 1 of

> [*Generic weight and cohomological dimension of stable fields in characteristic zero*](https://github.com/caroline-terry-math/Experimental-proofs-data-public/blob/7e103f03770450801a9776752eb603448bf2390c/entries/stable-fields-weight-and-norms/stable-fields-weight-and-norms-with-header.pdf), an AI-generated manuscript (2026) from the project of G. Conant, J. Freitag, C. Terry, J. Ye (listed as Vincent Ye), C.-M. Tran and E. Walsberg.

That theorem gives the **characteristic-zero** answer. In **positive characteristic**, G. Conant, J. Freitag, C. Terry and J. Ye prove separable closedness for every infinite stable field, without a weight hypothesis, in [*Progress on the stable fields conjecture*](https://arxiv.org/abs/2611.31356v2) (2026), Theorem 1.1. Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/). It uses one argument in all characteristics and retains the finite-weight hypothesis throughout.

## What is proved

The field may have extra functions and relations on its underlying set. Stability, definability and forking all refer to this full language. Work in a monster model, saturated and strongly homogeneous for a regular uncountable cardinal $\kappa$ larger than the language. A set is small if it has fewer than $\kappa$ elements.

* An element $a$ is **generic** over a small set $C$ if every $C$-definable subset containing $a$ covers the additive group by finitely many translates. The proof gives existence and uniqueness of the generic type over each such $C$. It also identifies the additive and multiplicative generics.
* To compute the **weight** of the type of $a$ over $C$, take a small $B \supseteq C$ such that $a$ is independent of $B$ over $C$. Take a small family of finite tuples of field elements, independent over $B$, each forking with $a$ over $B$. The weight is the supremum of the sizes of all such families, allowing $B$ to vary. Finiteness means that one natural number bounds the lengths of all the finite families. Only the generic type must have finite weight.
* Definition 0.1 of Krupiński and Pillay prints the final forking test over $C$. The manuscript uses $B$. The suprema agree by [`P0037.typeWeight_eq_original_base`](../Formalized/P0037/WeightTypes.lean). To move the test from $B$ to $C$, adjoin finitely many elements of $B$ to each tuple. This preserves independence over $B$. Transitivity gives the converse.

| Result | In `Challenge.lean` |
|---|---|
| Conjecture 0.3 in a monster model, with generic weight less than $\aleph_0$ | `P0037.Statement.answer_weight` |
| Conjecture 0.3 for a field of any size, with the weight computed in an elementary monster extension | `P0037.Statement.answer_small` |
| Theorem 1 for one-sorted expansions of fields of characteristic zero | `P0037.Statement.answer_small_charZero` |

[Challenge.lean](Challenge.lean) includes all the definitions beyond Mathlib. [Solution.lean](Solution.lean) applies the corresponding theorems of [the main file](../Formalized/P0037.lean). The [Lean comparator](../README.md#how-to-check-the-proofs) checks the statements and their definitions.

Krupiński and Pillay prove the case of weight one in Theorem 1.7. W. Johnson and J. Ye, [*Strongly stable fields*](https://arxiv.org/abs/2610.41430) (2026), Theorem 1.1, prove algebraic closedness for an infinite stable field when every complete type has finite weight. Conant, Freitag, Terry and Ye also prove algebraic closedness in characteristic zero for stable fields elementarily equivalent to an ultraproduct of fields of positive characteristic (Theorem 5.1).

## The proof in Lean

1. [Unique](../Formalized/P0037/Unique.lean), [Criterion](../Formalized/P0037/Criterion.lean) and [Multiplicative](../Formalized/P0037/Multiplicative.lean) establish the facts about generics used above. [WeightTypes](../Formalized/P0037/WeightTypes.lean) identifies the weight of the field with that of any generic over any small base.
2. After a nonforking extension, [Decomposition](../Formalized/P0037/Decomposition.lean) replaces a generic, up to mutual domination, by an independent family of tuples of weight one. [Exchange](../Formalized/P0037/Exchange.lean) makes its length a dimension. [Extension](../Formalized/P0037/Extension.lean) uses a basis and a multiplication table to treat a finite field extension in coordinates. The parameters also name enough elements to make the field of constants infinite.
3. On that extension consider $f(x)=x^n$ for a positive integer $n$ nonzero in the field, or $f(x)=x^p-x$ in characteristic $p>0$. If the image is proper, two independent generics cannot lie in the same coset of the image in the corresponding group. For powers we use the multiplicative group of nonzero elements. After enlarging the base, [Quotient](../Formalized/P0037/Quotient.lean) finds a tuple of weight one with which every generic in a given generic coset forks.
4. Let $r$ be the dimension of a generic of the extension. Choose independent generics $t_1,\ldots,t_r$. Over the constants, the values $f(t_i)$ and one extra value $f(u)$ recover all the $t_i$ by field operations. [Primitive](../Formalized/P0037/Primitive.lean) and [Recovery](../Formalized/P0037/Recovery.lean) choose $u=1+c\theta$ using a primitive element $\theta$ over the subfield generated by the constants and the images. Since $f'(1) \ne 0$, one can choose $c$ in that subfield so that the extra value separates the conjugates.
5. Translate the $r+1$ values by a fresh generic $z$, using multiplication for powers and addition for the Artin–Schreier map. They become generics in the coset of $z$. Because of the shared tuple, $z$ and these translates require at most $r+(r+1)(r-1)$ independent tuples of weight one to dominate them. But their field over the constants contains $z,t_1,\ldots,t_r$, requiring at least $(r+1)r$. [Subfield](../Formalized/P0037/Subfield.lean) and [Count](../Formalized/P0037/Count.lean) justify these bounds, which differ by one.
6. Thus [both kinds of maps are surjective](../Formalized/P0037/Surjectivity.lean) in every finite extension. [Galois](../Formalized/P0037/Galois.lean) and [Cyclic](../Formalized/P0037/Cyclic.lean) exclude a nontrivial finite separable extension using a subgroup of prime order, Kummer theory and Artin–Schreier theory. [Descent](../Formalized/P0037/Descent.lean) transfers separable closedness back to the original field.

### Scope of the adaptation

The proof uses the ideas of §§1–2 of the manuscript, especially Lemmas 4–6. It counts tuples of weight one directly and uses a primitive element for recovery. It treats the field itself with an arbitrary one-sorted expansion. The passage from fields definable in arbitrary ambient structures, general results about orthogonality and imaginaries, and Theorem 2 on cohomological dimension are outside this formalization. The proof neither assumes nor proves the unrestricted positive-characteristic theorem.

## Libraries and review

[Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) v4.37.0 and [PaperLib](https://github.com/google-deepmind/formal-papers) at `a83cc06f` use the Apache 2.0 license. The statement file repeats TauCeti's definition of saturation and PaperLib's definitions of the order property, stable formulas and stable theories.

AI agents wrote the formal proof, the statement file and this text. An independent AI agent compared the original Lean theorems and their definitions with Conjecture 0.3 and the manuscript. No human expert has checked the formalization. See [formalization.yaml](formalization.yaml) for details.
