# Projective clone homomorphisms and countable binary tests

This is a [Lean 4](https://lean-lang.org/) proof of the opening sentence of Theorem C in

> M. Okuno, [*Projective clone homomorphisms and countable binary tests*](https://github.com/okn0/projective-clone-homomorphisms/blob/27505cf7d7cb4ff3be2684ce55bae5e0511b1870/projective-clone-homomorphisms.pdf), 2026, p. 8.

**The theorem is due to M. Okuno.** Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/). We use a different example.

## What is proved

A clone consists of operations of positive finite arity, contains the coordinate projections and is closed under substitution. A projective homomorphism sends each operation to a projection of the same arity on a two-element set. It fixes the indices of the projections and respects substitution. The topology on operations of a given arity is pointwise convergence with the underlying sets discrete. The clone is the topological sum of these spaces.

M. Bodirsky, M. Pinsker and A. Pongrácz ask in [Question 1.3](https://arxiv.org/abs/1409.4601v3) whether a closed clone admitting a projective homomorphism also admits a continuous one. The answer is **no**, even for the clone of all operations preserving the relations of a countably infinite ω-categorical structure. We construct one such structure on ℕ, prove that its polymorphism clone is closed, exhibit a projective homomorphism and rule out every continuous one.

| In the paper | In [Challenge.lean](Challenge.lean) |
|---|---|
| Theorem C, opening sentence | `P0154.projective_counterexample` |

The statement file includes the definitions beyond Mathlib. The Lean comparator checks that [Solution.lean](Solution.lean) proves the same statement. See [how to check the proofs](../README.md#how-to-check-the-proofs).

## The proof in Lean

1. [Color](../Formalized/P0154/Color.lean) colors each nonempty finite set of vertices with two bits, a control bit and a data bit. Given a finite set S of vertices, one can choose a vertex x outside S so that the sets {x} ∪ T for T ⊆ S have any prescribed colors.
2. [Tests](../Formalized/P0154/Tests.lean) uses relations on lists of blocks to constrain how operations read these bits. For a fixed tuple length there are only finitely many patterns of equalities and colors. Homogeneity gives finitely many orbits, hence ω-categoricity.
3. [Lift](../Formalized/P0154/Lift.lean) implements rules for changing the bits by actual polymorphisms. On injective blocks with all control bits zero, each operation reads the data from one input coordinate for each block size. [Ultrafilter](../Formalized/P0154/Ultrafilter.lean) chooses the coordinate that works on a set of sizes in a fixed ultrafilter. These choices respect substitution.
4. [Discontinuous](../Formalized/P0154/Discontinuous.lean) shows that continuity would force a binary injection and its transpose to select the same coordinate. Substitution forces opposite choices.
5. [The main file](../Formalized/P0154.lean) converts coordinate indices to actual Boolean projections, preserving continuity.

### Where the proof leaves the paper

The Lean construction uses unordered finite sets, a countably infinite language and operations that can clear every control bit. It proves the answer to Question 1.3 without the additional conclusions of Theorem C about the units, generation and a model-complete core. It does not cover the finite binary signature in Theorem 12.1 or the results about choice and the number of homomorphisms.

Karl and Pinsker prove a positive result for first-order reducts of countable homogeneous Ramsey structures in a finite relational language in [Theorem 1](https://arxiv.org/abs/2611.14490v2).

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [TauCeti](https://github.com/TauCetiProject/TauCeti) v4.37.0. The implication from finitely many orbits to countable categoricity is from [PaperLib](https://github.com/google-deepmind/formal-papers) at `a83cc06f`, in [RyllNardzewski.lean](../Formalized/Vendor/PaperLib/ModelTheory/RyllNardzewski.lean). All three libraries use the Apache 2.0 license.

## How it was made

AI agents wrote the proof, the statement file and this text. An independent AI agent compared the Lean theorem with Question 1.3 and the scope of Theorem C. No human expert has checked the formalization. See [formalization.yaml](formalization.yaml) for details.
