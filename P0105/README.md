# Tarski's problem for the free group factors

Every sentence in the continuous language of tracial von Neumann algebras has the
same value in all the free group factors of ranks $2,3,\ldots,\infty$. This is a
consequence of the isomorphism theorem in

> OpenAI, [*An isomorphism of the free group factors*](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/An-isomorphism-of-the-free-group-factors-September-23-2026),
> 2026, Theorem 1.2 and Corollary 6.1.

**The isomorphism theorem is due to OpenAI, which also published Lean proofs.**
PaperLib contains a general theorem on invariance of sentence values under
trace-preserving isomorphisms. The contribution of
[Open problems in model theory](https://model-theory.github.io/) is the formal
deduction of elementary equivalence from these results, including the port of
the needed isomorphism proofs and the identification of the two libraries'
algebras and traces.

[Challenge.lean](Challenge.lean) states both results and gives all their
definitions beyond [Mathlib](https://github.com/leanprover-community/mathlib4).
[Solution.lean](Solution.lean) proves them.
[The comparison instructions](../README.md#how-to-check-the-proofs) explain how
to check that the two statements and their definitions agree.

## The question

For the free group $\mathbb F_n$ on $n$ generators, write $L(\mathbb F_n)$ for
its group von Neumann algebra with the canonical trace. Can a continuous
first-order sentence distinguish two such factors of different ranks?
**No.** This answers [Problem 36 of S. Kunnawalkam Elayavalli](https://arxiv.org/html/2511.20377v3).
The question occurs also in [I. Goldbring, B. Hart and T. Sinclair, Remark 2.3](https://arxiv.org/pdf/1207.0169v1#page=3)
and in [I. Goldbring and J. Pi, Question 1.2](https://arxiv.org/pdf/2305.08168v2#page=2).
Goldbring and Pi prove a trichotomy for the common first-order fundamental
group in Theorem 3.2.

The [first page of the problem list](https://arxiv.org/pdf/2511.20377v3#page=1) describes
elementary equivalence by the existence of isomorphic ultrapowers. The two
Lean statements use equality of sentence values. The underlying isomorphisms
also give the ultrapower formulation directly. Applying a trace-preserving
isomorphism coordinatewise preserves the operator norm and the 2-norm, so it
induces an isomorphism on ultrapowers for any common ultrafilter. The Lean
statements do not require a construction of ultrapowers.

| Statement | In `Challenge.lean` |
|---|---|
| Any two finite ranks at least two | `P0105.free_group_factors_elementarily_equivalent` |
| Any finite rank at least two and countably infinite rank | `P0105.free_group_factors_elementarily_equivalent_infinity` |

[D. Shlyakhtenko, *On the Isomorphism of Semicircular Algebras: Free Complementation in Free Group Factors*](https://arxiv.org/html/2610.19590v2),
Theorem 4.4 and Example 1.10(b), gives another proof of isomorphism. Section 9,
Proposition 9.1 and the ensuing application show that the canonical inclusions
from rank $n$ into rank $n+1$ and into countably infinite rank are elementary.
This stronger conclusion concerns formulas with parameters carried by specified
maps. Abstract isomorphism alone does not give it. The formalization here
concerns sentences.

## What a sentence says

For a group $G$, the operators $\lambda_g$ act on $\ell^2(G)$ by
$(\lambda_g\xi)(h)=\xi(g^{-1}h)$. Their double commutant is $L(G)$.
The trace is $\tau(T)=\langle\delta_1,T\delta_1\rangle$, where $\delta_1$
is the unit vector at the identity element of $G$.

Terms use the complex unital star-algebra operations. Atomic formulas give the
real and imaginary parts of the trace of a term and the distance between two
terms, measured by $\lVert x\rVert_2=\sqrt{\operatorname{Re}\tau(x^*x)}$ on
their difference. Any continuous real function of finitely many formula values
is a connective. The quantifiers take suprema and infima over closed
**operator-norm** balls. A sentence has no free variables.

This is the presentation by domains of quantification described in
[Goldbring and Hart, §2, Remarks 2.1(2)](https://arxiv.org/pdf/2210.15508#page=3).
The formal language allows every nonnegative real radius, including the usual
natural radii. PaperLib proves boundedness of formula values on products of
balls. For example the supremum of the real trace on the unit ball is one,
attained by the identity.

| Concept | In `Challenge.lean` |
|---|---|
| Left translations and their double commutant | `P0105.translations`, `P0105.groupAlgebra` |
| Vector state at the group identity | `P0105.vectorTrace` |
| Terms and formulas | `TracialTerm`, `TracialFormula` |
| Interpretation and sentence values | `P0105.eval`, `P0105.sentenceValue` |

## The proof in Lean

1. **Rank comparisons.** OpenAI's [rank_step_ge_two](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/FreeGroupFactor/FiniteRank.lean#L143-L145)
   gives a trace-preserving isomorphism from each finite rank at least two to
   the next. [rankThreeInfinite](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/FreeGroupFactor/Main.lean#L56-L58)
   gives one from rank three to countably infinite rank.
2. **Invariance.** [PaperLib's TracialElemEquiv.of_starAlgEquiv](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Analysis/VonNeumannAlgebra/ContinuousLogic.lean#L541-L550)
   proves elementary equivalence under a trace-preserving star-algebra
   isomorphism. The map preserves all the atomic predicates and takes each
   closed ball onto the corresponding ball. Hence taking either bound over a
   ball preserves equality of values, as required for induction on formulas.
3. **Connecting the two.** [Formalized/P0105.lean](../Formalized/P0105.lean)
   proves that the two definitions of the group algebra select exactly the same
   operators and that both traces are the same matrix coefficient. We can
   therefore apply the invariance theorem to each rank comparison. Induction
   relates all finite ranks to rank two. The rank-three comparison supplies
   the infinite case.
4. **Checking the language.** In [Solution.lean](Solution.lean), `P0105.eval_eq`
   identifies the formula interpretation in the statement with PaperLib's
   by induction. The lemma `P0105.sentenceValue_eq` applies this identification
   to the concrete operator algebra and its trace.

### Where the proof leaves the paper

Theorem 1.2 compares ranks two and three. Corollary 6.1 uses the dichotomy for
interpolated free group factors to cover all parameters greater than one.
The Lean proof here uses the ordinary ranks directly. The two compared theorems
state the consequence for continuous logic. They do not address nonintegral
parameters, amplifications, fundamental groups or free entropy dimension.

## Sources of the code

The 27 files in [FreeGroupFactor](../Formalized/Vendor/OAI/Analysis/FreeGroupFactor)
come from [openai/math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/FreeGroupFactor).
They were ported from Lean 4.34.1 to 4.37.0. See the
[licence](../Formalized/Vendor/OAI/LICENSE) and [notice](../Formalized/Vendor/OAI/NOTICE).
The description of the double commutant in the statement follows that library.

The statement repeats the inductive types and term evaluation from
[PaperLib](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Analysis/VonNeumannAlgebra/ContinuousLogic.lean)
and adapts its formula evaluation to a trace function. PaperLib uses
[TauCeti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8)
for the von Neumann algebra generated by a set of operators. These sources are
distributed under the Apache License 2.0.

AI agents ported the isomorphism proofs, wrote the proofs connecting the two
libraries and prepared the statement and solution files and the explanations.
Lean has checked the proof. No human expert has reviewed these statements or
this deduction.
