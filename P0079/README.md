# An unstable theory whose generic automorphisms are axiomatizable

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the first main theorem, 1.2, of the paper

> *Unstable theories whose generic automorphisms are axiomatizable*, version 9 of 1 January 2027, <https://model-theory.github.io/papers/P0079/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

**Also proved by others.** A. B. Palabıyık has also proved that the conjecture is false: *An unstable theory with an axiomatizable generic automorphism*, Theorem 1.1 (2026), together with a proof in Lean ([version 1.1.0](https://github.com/aliberhanpalabiyik/Axiomatizability-of-generic-automorphisms/tree/4a91e811897bfe8c7822f8f6d6c008d7519a88be)). The example there is a similar theory, that of two infinite vector spaces over the field with two elements with a nondegenerate bilinear pairing. The proof here was found independently and has a similar structure. Section 1.4 of the paper compares the two. Nothing here is taken from that project.

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the three theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $T$ be a complete and model complete theory, and let $`T_\sigma`$ be the theory of all models of $T$ with a distinguished automorphism $\sigma$. If $`T_\sigma`$ has a model companion, then the models of the companion are the existentially closed models of $`T_\sigma`$. For the theory of algebraically closed fields of a given characteristic there is a model companion, the theory ACFA. H. Kikyo and A. Pillay, *The definable multiplicity property and generic automorphisms*, [Ann. Pure Appl. Logic 106 (2000)](https://doi.org/10.1016/S0168-0072(00)00024-5), page 264, conjectured that there is none if $T$ is unstable. A second form of the conjecture, due to Pillay, says that there is none if $T$ has the finite cover property; see H. Kikyo and S. Shelah, *The strict order property and generic automorphisms*, [arXiv:math/0010306v1](https://arxiv.org/abs/math/0010306v1), Section 1.

The conjecture is true if $T$ does not have the independence property (H. Kikyo, *Model companions of theories with an automorphism*, [arXiv:math/9809191v1](https://arxiv.org/abs/math/9809191v1), Theorem 3.1; for stable $T$ the second form is a theorem of K. Zh. Kudaibergenov, see Fact 3.5 there) and if $T$ has the strict order property (Kikyo and Shelah, Theorem 1). In general it is false.

**Theorem 1.2.** Let $T$ be the theory of all infinite symplectic spaces over the field with two elements, that is, of all infinite vector spaces $V$ over this field with a bilinear form $B$ such that $B(v, v) = 0$ for all $v$, and such that for every $v \ne 0$ there is some $w$ with $B(v, w) \ne 0$.

* The theory $T$ is complete and has quantifier elimination. In particular, it is model complete.
* It has the independence property and the finite cover property. In particular, it is not stable.
* The theory $`T_\sigma`$ has a model companion, and this model companion is complete.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| **Theorem 1.2** | **`P0079.exists_unstable_modelCompanion_withAut`** |
| Conjecture 1.1 (Kikyo and Pillay) is false | `P0079.not_forall_modelCompanion_withAut_isStable` |
| The second form of the conjecture, after Conjecture 1.1, is false | `P0079.not_forall_fcp_not_modelCompanion_withAut` |
| the theory $`T_\sigma`$ | `Theory.withAut` |
| model complete theories, model companions | `Theory.IsModelComplete`, `Theory.IsModelCompanion` |
| stable theories, the independence property, the finite cover property | `Theory.IsStable`, `Theory.IsNIP`, `Theory.IsNFCP` |
| symplectic spaces over the field with two elements | `P0079.IsSymplecticSpace` |

The first theorem says that there is a theory $T$ whose models are exactly the infinite symplectic spaces, and that it has these properties. The paper names the formula $B(x, y) = 1$ that has the independence property and the finite cover property; the theorem in Lean says that some formula has them.

## The proof in Lean

The main file is [`Formalized/P0079.lean`](../Formalized/P0079.lean); the names below are files in `Formalized/P0079`. Everything is proved for the actions of an arbitrary group $G$ on symplectic spaces by isometries. An automorphism $\sigma$ is an action of the group of integers (`Presentation`, `PresentationStep`).

* **The theory $T$** (`Theory`). If two tuples in infinite symplectic spaces satisfy the same linear equations and have the same values of the form, then for every further element on one side there is one on the other side. This gives quantifier elimination and completeness. The values of the form at linearly independent vectors $`e_1, \dots, e_n`$ can be prescribed, which gives the independence property. The conditions $`B(x, e_i) = 1`$ for $1 \le i \le 2m$ and $`B(x, e_1 + \dots + e_{2m}) = 1`$ are inconsistent, but any $2m$ of them are consistent. This gives the finite cover property.
* **Two axiom schemes** (`Action`). The elements of the group algebra act on a space, and the adjoint of such an operator is obtained if one replaces every element of the group by its inverse. *Scheme (D)*: a finite system of linear equations with coefficients in the group algebra has a solution, or it is refuted by a solution of the adjoint homogeneous system. For example, the equation $\sigma x - x = a$ has a solution, or there is some $z$ with $\sigma z = z$ and $B(a, z) = 1$. *Scheme (O)*: if a finite system of homogeneous linear equations and of conditions on the values of the form at linear expressions has a solution in some space, then it has a solution that is orthogonal to any given finite set. Both schemes are first-order (`PresentationCompanion`).
* **Every space is contained in a space with (D) and (O)** (`ActionExtension`). The space $`V \times V^*`$, where $`V^*`$ is the dual space of $V$, satisfies (D), and so do orthogonal sums of such spaces. For (O) one adds, for every system that has a solution in some space, infinitely many copies of $`V \times V^*`$ for such a space $V$.
* **The theory with (D) and (O) is model complete** (`ActionSolve`, `PresentationCompanion`). Let $V \subseteq W$ be spaces, let $V$ satisfy (D) and (O), and let $x$ be a solution in $W$ of a finite system of linear equations and of conditions on the values of the form, with parameters in $V$. By (D) there are a tuple $`x_0`$ in $V$ that satisfies the linear equations, and a tuple $`y_1`$ in $V$ that satisfies the same homogeneous equations as $`y = x - x_0`$ and has the same values with finitely many given elements of $V$. By (O) one can add to $`x_0 + y_1`$ two further solutions of the homogeneous equations that are orthogonal to everything in sight. The entries of one of them have the same values with each other as those of $y$, and the entries of the other one have the same as those of $`y_1`$. Since $1 + 1 = 0$, the values that come from $`y_1`$ cancel, and the sum is a solution in $V$. Model completeness follows from Robinson's test.
* **It is complete** (`PresentationCompanion`), because two models are contained in their orthogonal sum.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Scheme (O) | prescribes all values of the form on the entries of a tuple | prescribes the values at finitely many pairs of linear expressions. The two forms are equivalent |
| The main step | uses (O) once, for the difference of two matrices of values. Palabıyık uses (O) once, too, in the proof of Theorem 5.1 | uses (O) twice, once for each of the two matrices |
| Models of the model companion | they are the existentially closed models of $`T_\sigma`$, and one gets them as unions of chains | the extension is written down in one step, as in Section 6.3 of the paper. Existentially closed models are not used |
| The axioms | the two schemes are sentences | the sentences are not written down. It is proved that there is a sentence for every instance |

### More in the library

The library also contains most of Theorem 1.3 and Corollary 1.4 of the paper. They are not among the compared statements, because they need many more definitions.

* `P0079.exists_companion_withAction`: for every group $\Gamma$, the theory of all models of $T$ with an action of $\Gamma$ by automorphisms has a model companion. It is complete, simple and not stable.
* `P0079.exists_iterated_model_companions`: one can add an automorphism to $T$, pass to the model companion, and repeat these two steps as often as one likes. All these theories are complete, simple and not stable. Only $T$ itself is supersimple.

The files `ActionCopies`, `PresentationSimple`, `PresentationSupersimple`, `PresentationNotSupersimple` and `PresentationFamily` belong to these theorems, and so do the files on types, on simple theories, on monster models and on families of automorphisms in `Formalized/Common`, and `Formalized/Vendor/TauCeti/ModelTheory/Saturation`. The three theorems above do not use them. Not formalized are the results that $T$ is countably categorical of SU-rank $1$, that for a finitely generated group $\Gamma$ the model companion is decidable if $\Gamma$ is free or has an abelian subgroup of finite index and undecidable if membership in finitely generated subgroups of $\Gamma$ is undecidable (Propositions 6.6 and 6.7), that $`T_\sigma`$ does not have the amalgamation property, and that the model companion is supersimple if and only if $\Gamma$ is finite with cyclic Sylow $2$-subgroups.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes, and parts of other files of TauCeti and PaperLib are copied to `Formalized/Vendor`. All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
