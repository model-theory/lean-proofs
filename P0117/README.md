# Every foliation on a surface without rational first integrals supports a strongly minimal vector field

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the two main theorems, 1.2 and 1.3, of the paper

> *Every foliation on a surface without rational first integrals supports a strongly minimal vector field*, version 2 of 28 December 2026, <https://model-theory.github.io/papers/P0117/>,

with the converse of the first one (Remark 4.3) and Theorem 7.1 of the paper for surfaces.

**The statements in Lean are those of the paper, here for surfaces that need not be projective or smooth. The proofs differ in part from those in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the nine theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $`X`$ be an irreducible algebraic surface over an algebraically closed field $`k`$ of characteristic zero. A nonzero rational vector field $`v`$ on $`X`$ defines a one-dimensional *foliation*, and $`v`$ and $`fv`$ define the same foliation for every rational function $`f \ne 0`$. The foliation is *algebraically integrable* if there is a nonconstant rational function $`g`$ with $`v(g) = 0`$, a *rational first integral*.

An algebraic vector field $`D`$ on an affine open set $`U`$ is *strongly minimal* if, in every differentially closed field $`\mathbb U`$ whose constants contain $`k`$, the set of the solutions of $`x' = D(x)`$ is infinite and each of its definable subsets is finite or has a finite complement in it. For a surface this means that, over every differential field, the coordinates of a solution have transcendence degree $`0`$ or $`2`$. This is a property of the vector field and not of the foliation. For example, the vector field $`x\partial_x + \sqrt{2} y\partial_y`$ on the affine plane is not strongly minimal, but its foliation satisfies the hypotheses of the first theorem.

R. Jaoui, *On the density of strongly minimal algebraic vector fields*, Ann. Sci. Éc. Norm. Supér. (4) 59 (2026), 753–809, [arXiv:2301.06362v2](https://arxiv.org/abs/2301.06362v2), Question 1.5.3, asks: *Is it true that every non algebraically-integrable foliation on a projective surface supports (on a Zariski-open set) a strongly minimal algebraic vector field?* In dimension two, rational first integrals were the only known obstruction. The answer was known to be yes for generic foliations in the sense of S. C. Coutinho and J. V. Pereira and for the foliations of the equation $`y'' y = y'`$ of B. Poizat and of related equations (Section 1.5 of Jaoui's article; J. Freitag, R. Jaoui, D. Marker and J. Nagloo, *On the equations of Poizat and Liénard*, [arXiv:2201.03838v1](https://arxiv.org/abs/2201.03838v1), Theorem 3.1), and it can be derived from Theorem C and Remark 4.4.2 of Jaoui's article for every foliation with a singular point that does not lie on an invariant algebraic curve. This covers the foliations of the Lotka–Volterra systems $`x' = axy + bx`$, $`y' = cxy + dy`$ with nonzero complex numbers $`a, b, c, d`$ and $`b \ne d`$. These systems are strongly minimal where $`x`$ and $`y`$ are not zero, by a theorem of Y. Duan, C. Eagles and L. Jimenez ([arXiv:2507.17090v3](https://arxiv.org/abs/2507.17090v3), Theorem 3.6) and, if $`b`$ and $`d`$ are linearly independent over $`\mathbb Q`$, also of Y. Duan and J. Nagloo ([arXiv:2502.17194v2](https://arxiv.org/abs/2502.17194v2), Theorem A).

The answer is yes.

* **Theorem 1.2, over the complex numbers.** Let $`\mathcal F`$ be a one-dimensional foliation on an irreducible complex algebraic surface $`X`$, projective or not, that is not algebraically integrable. Then there are a nonempty smooth affine open set $`U \subseteq X`$ and a strongly minimal vector field $`D`$ on $`U`$ without zeros that generates $`\mathcal F`$ on $`U`$: the vector fields on $`U`$ that are tangent to $`\mathcal F`$ are exactly the multiples $`hD`$ of $`D`$ by regular functions $`h`$ on $`U`$.
* **Theorem 1.2, over other fields.** The same holds for every algebraically closed field $`k`$ of characteristic zero in the place of $`\mathbb C`$.
* **Remark 4.3, the converse.** Let $`\mathcal F`$ be a one-dimensional foliation on an irreducible surface over $`k`$ that is algebraically integrable. Then no vector field on a nonempty affine open set that is tangent to $`\mathcal F`$ is strongly minimal.

The vector field $`D`$ in the first theorem vanishes along a curve outside of $`U`$. The other main theorem is about vector fields of this kind. Let $`D`$ be a rational vector field on $`X`$. A solution of $`x' = D(x)`$ is *generic* if it does not lie on any curve over $`k`$. All generic solutions have the same type over $`k`$, the *generic type* of $`D`$. It is *minimal* if it is not algebraic, but all its forking extensions are. Let $`\Gamma \subset X`$ be an irreducible curve. The local ring of $`X`$ at the generic point of $`\Gamma`$ consists of the rational functions that are regular at some point of $`\Gamma`$. The vector field $`D`$ *vanishes along* $`\Gamma`$ if it maps this ring into its maximal ideal. Let $`t`$ be a generator of the maximal ideal. Then the restriction of $`D(t)/t`$ to $`\Gamma`$ is the *transversal eigenvalue* of $`D`$ along $`\Gamma`$, a rational function on $`\Gamma`$.

* **Theorem 1.3.** Let $`D`$ be a rational vector field on an irreducible surface over $`k`$ that has no nonconstant rational first integrals. Suppose that $`D`$ vanishes along an irreducible curve, and that its transversal eigenvalue along this curve is not constant. Then the generic type of $`D`$ is minimal.
* **The criterion applies to every foliation without first integrals** (Section 4, Proposition 4.1 with the choices after it). Every one-dimensional foliation on an irreducible surface over $`k`$ that is not algebraically integrable is defined by a rational vector field $`D`$ that vanishes along an irreducible curve such that its transversal eigenvalue along this curve is not constant.
* **Theorem 7.1 for surfaces, with its converse.** A one-dimensional foliation on an irreducible surface over $`k`$ is defined by a rational vector field with a minimal generic type if and only if it is not algebraically integrable.

Three theorems are checks of the definitions: there is a one-dimensional foliation on a complex algebraic surface that is not algebraically integrable (in the proof, the foliation of the affine plane that is given by $`x\partial_x + \sqrt{2} y\partial_y`$); every field of characteristic zero is contained in the field of constants of some differentially closed field; and every rational vector field has a generic solution in some differentially closed field. So the definitions of strongly minimal vector fields and of minimal generic types are not empty.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| differentially closed fields, definable sets (Section 1) | `P0117.IsDifferentiallyClosedField`, `P0117.IsDefinableSet` |
| the solution set of a vector field, strongly minimal vector fields (Section 1) | `P0117.solutions`, `P0117.IsStronglyMinimalVectorField` |
| one-dimensional foliations (Section 1) | `P0117.FoliationByCurves` |
| algebraically integrable foliations (Section 1) | `P0117.FoliationByCurves.IsAlgebraicallyIntegrable` |
| a vector field generates a foliation on an open set (Section 1) | `P0117.FoliationByCurves.IsGeneratedBy` |
| vector fields that vanish along a curve, the transversal eigenvalue (Section 1.1) | `P0117.VanishesAlongCurve`, `P0117.IsTransversalEigenvalueAlong` |
| (forking, in the usual sense) | `P0117.Divides`, `P0117.Forks`, `P0117.TypeForks` |
| the generic type, minimal types (Section 2) | `P0117.GenericTypeIsMinimal`, `P0117.TypeIsAlgebraic` |
| **Question 1.1** and **Theorem 1.2** for the field of complex numbers | **`P0117.exists_isGeneratedBy_complex`** |
| **Theorem 1.2** | **`P0117.exists_isGeneratedBy`** |
| **Theorem 1.3** | **`P0117.genericTypeIsMinimal_of_vanishesAlongCurve`** |
| Proposition 4.1 and the choices after it in Section 4, without the formula for the vector field | `P0117.exists_vanishesAlongCurve` |
| Remark 4.3 | `P0117.not_isStronglyMinimalVectorField` |
| Theorem 7.1 and the paragraph after it, for surfaces | `P0117.exists_genericTypeIsMinimal_iff` |
| Section 5.2, without the strongly minimal vector field there | `P0117.exists_not_isAlgebraicallyIntegrable` |
| (used without comment) | `P0117.exists_isDifferentiallyClosedField` |
| generic solutions exist (Section 2) | `P0117.exists_genericSolution` |

The paper has projective surfaces in Theorem 1.2 and says that its proof does not use this; the theorem in Lean is about all irreducible surfaces. In Theorem 1.3 the surface is smooth in the paper. In Lean it is an arbitrary irreducible surface, and it is only assumed that the maximal ideal of the local ring at the generic point of the curve has one generator. If the surface is smooth, this is true for every irreducible curve, and the transversal eigenvalue does not depend on the generator. The library proves both facts (`P0117.VanishesAlong.exists_isTransversalEigenvalue` and `P0117.IsTransversalEigenvalue.unique` in `ZeroCurve/Scheme.lean`).

The surfaces are schemes over $`k`$. The rings of functions on open sets, the field of rational functions and the residue fields are algebras over $`k`$; the statement file defines this by the morphism from $`X`$ to the spectrum of $`k`$ (`P0117.functionsAlgebra`, `P0117.rationalFunctionsAlgebra`, `P0117.residueFieldAlgebra`). In the library, which uses TauCeti for this, the definitions have another form, and so has the language of differential rings. `Solution.lean` proves that they agree.

## The proof in Lean

The main file is [`Formalized/P0117.lean`](../Formalized/P0117.lean). It begins with a description of the proof. The names below are files in `Formalized/P0117`, if no other folder is named. Let $`F`$ be the field of rational functions on the surface, and let $`v`$ be a rational vector field that defines the foliation.

**Theorem 1.2.**

* **The vector field** (`Frame`). There are coordinates $`t`$ and $`s`$ and a multiple $`D`$ of $`v`$ with $`D(t) = t p(t,s)/s^M`$, where $`p`$ is a polynomial with $`p(0,0) \ne 0`$ and $`M`$ is greater than the degree of $`p`$ in $`s`$. So $`D`$ vanishes along the curve $`t = 0`$, and its transversal eigenvalue along this curve, $`p(0,s)/s^M`$, is not constant.
* **No new constants** (`Hahn`, `GenericConstants`, `SeriesConstants`, `Expansion`, `Constants`). Let $`a`$ be a solution of $`D`$ that is generic over a differential field $`K`$, that is, $`F`$ and $`K`$ are linearly disjoint over $`k`$. An expansion in Hahn series in $`t`$ and $`s`$ shows that all constants of $`K(a)`$ lie in $`K`$. It follows that $`a`$ stays generic if one adds to $`K`$ all constants or a solution of a linear differential equation of order one over $`K`$.
* **Algebraic or generic** (`HahnClosed`, `Minimal`). Let $`K`$ be an algebraically closed differential field, and let $`a`$ be a solution of $`D`$ whose coordinates do not all lie in $`K`$. The coordinates of $`a`$ are expanded in a Hahn series over $`K`$. The coefficients of the expansion lie in $`k`$, or each of them satisfies a linear differential equation of order one over the field of the earlier ones. By the previous step $`a`$ is generic over the field of the coefficients, and hence over $`K`$.
* **Strong minimality** (`Solutions`, `Criterion`, and the files in `Formalized/Common/DCF`). By quantifier elimination for differentially closed fields, two solutions that are generic over a differentially closed field $`\mathbb U`$ satisfy the same formulas with parameters from $`\mathbb U`$. So $`D`$ is strongly minimal on every affine open set on which it is regular and has no invariant curves and no zeros.
* **Invariant curves** (`Curves` and the files in the folder `Curves`). There are only finitely many invariant curves, because $`v`$ has no nonconstant rational first integral. This is proved first for uncountable fields $`k`$. The general case follows by an extension of the base field: different invariant curves remain different, and there are no new first integrals.
* **The open set** (`Chart`, `Affine`, `Scheme`). The invariant curves, the zeros and poles of $`D`$ and the singular points are removed from the surface.

**Theorem 1.3** (the files in the folder `ZeroCurve`; `ZeroCurve/Minimal` describes the proof). Let $`D`$ vanish along a curve with a transversal eigenvalue that is not constant.

* **Linearization** (`Linearize`, `NormalForm`). The field $`F`$ embeds in a field of iterated series in two variables $`t`$ and $`s`$ such that $`D`$ becomes $`s^{-1} t\,\partial/\partial t`$.
* **Orders and residues** (`Series`, `Valuation`, `Step`). Let $`a`$ be a solution that is generic over a differential field $`B`$, and let $`K`$ be a differential field that is algebraic over $`B(a)`$ and whose constants lie in $`B`$. The expansion over $`B`$ shows that $`a`$ is generic over $`K`$ or algebraic over the field that is generated by $`K`$ and $`B`$.
* **The general case** (`LinearDisjoint`, `Copies`, `Induction`). Let $`K`$ be any algebraically closed differential field. If a solution is neither algebraic nor generic over $`K`$, then there is a linear relation over $`K`$ between functions of it. An induction on the coefficients of this relation, with two independent copies of the solution, leads to the previous step. So every solution is algebraic or generic over $`K`$.
* **The generic type** (`Acl`, `GenericType`). If a solution is generic over a differential field, then its type over this field does not fork over $`k`$. So all forking extensions of the generic type are algebraic.
* **The construction** (`Construction`, `Existence`). This is Proposition 4.1 of the paper. Let $`x`$ and $`h`$ be functions on a smooth affine open set on which $`v`$ is regular, such that $`v(x)`$ has no zeros there. Then the multiple $`(x - c)/(h\,v(x)) \cdot v`$ vanishes along every component $`\Gamma`$ of the curve $`x = c`$ on which $`h`$ is not constant, and its transversal eigenvalue is the restriction of $`1/h`$ to $`\Gamma`$.

**The converse** (`FirstIntegral`, `Necessary`, in the same folder). Let $`g`$ be a nonconstant rational first integral. At a generic solution, $`g`$ has a constant value $`c`$ that does not lie in $`k`$, and the coordinates of the solution are not algebraic over $`k(c)`$. So $`g`$ has the value $`c`$ at infinitely many solutions. There are two such values, and the set of solutions has two disjoint infinite definable subsets. Moreover, the formula that says that $`g`$ has the value $`c`$ divides over $`k`$. So the generic type has a forking extension that is not algebraic.

### Where the proof leaves the paper

The paper has two proofs of Theorem 1.2. The proof in Lean is a variant of the second one, in Section 6. For Theorem 1.3 the proof in Lean is different from the one in the paper.

| | In the paper | In Lean |
|---|---|---|
| Theorem 1.3 (Section 3) | uses a theorem of R. Jaoui and R. Moosa on types without proper almost-fibrations (*Abelian reduction in differential-algebraic and bimeromorphic geometry*, Ann. Inst. Fourier 75 (2025), 1811–1853, Theorem 6.8). By this theorem, a type that is not minimal leads to a vector field on a curve or to an abelian variety, and both are excluded with a discrete valuation | direct, as described above. It uses neither this theorem nor abelian varieties |
| Theorem 1.2, the expansion of a solution (Section 6) | in Laurent series in a root of $`t`$ | in Hahn series |
| the coefficients | they are computed: they lie in $`k`$, or they are polynomials over the constants in two elements $`\tau`$ and $`\theta`$ with $`\tau' = 1`$ and $`\theta' = c\theta`$ | they are not computed. It is enough that they satisfy linear differential equations of order one |
| why the solution stays generic | it stays generic over the field that is generated by the constants, $`\tau`$ and $`\theta`$ (Lemma 6.2) | it stays generic if one adds a solution of an arbitrary linear differential equation of order one |
| from solutions to strong minimality | the generic type of the vector field is minimal, and strong minimality follows by general facts on types (Proposition 6.3, Lemma 2.4) | types do not occur. A solution whose coordinates do not all lie in a differentially closed field $`\mathbb U`$ is generic over it, and all these solutions satisfy the same formulas with parameters from $`\mathbb U`$ |
| finitely many invariant curves (Fact 2.2) | cited from J. Bell, R. Moosa and A. Topaz, *Invariant hypersurfaces*, [arXiv:1812.08346v2](https://arxiv.org/abs/1812.08346v2), Corollary 1.2 | proved for suitable affine open sets of surfaces, with traces and Laurent series |
| Theorem 7.1 (Section 7) | for varieties of every dimension at least two, again with the theorem of Jaoui and Moosa | for surfaces, with the vector field of the proof of Theorem 1.2 |
| Remark 4.3 | the constants $`c`$ and $`c + 1`$ have the same type over $`k`$, so that the first integral has both values infinitely often | the two values come from two independent generic solutions |

Proposition 4.1 with its formula is proved in the library (`P0117.hasMinimalGenericType_smul` in [`ZeroCurve/Construction.lean`](../Formalized/P0117/ZeroCurve/Construction.lean)); the statement file has only the theorem that follows from it. The library also proves that a strongly minimal vector field has a minimal generic type (`P0117.IsStronglyMinimal.hasMinimalGenericType` in [`ZeroCurve/StronglyMinimal.lean`](../Formalized/P0117/ZeroCurve/StronglyMinimal.lean)).

Not formalized: the strongly minimal vector fields in the examples of Section 5, and Section 7 on foliations on varieties of dimension greater than two. The file [`Example.lean`](../Formalized/P0117/Example.lean) also proves that the linear vector field of the example above is not strongly minimal (`P0117.not_isStronglyMinimal_linear`).

Three files are loaded with the proof of the nine theorems and not used by it: `ZeroCurve/StronglyMinimal.lean`, and `ModelCompleteness.lean` and `ModelCompleteness/Companion.lean` in `Formalized/Vendor/TauCeti/ModelTheory`. The last two belong to further results on differentially closed fields in `Formalized/Common/DCF`.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) (function fields, the dimension and the local rings of schemes, derivations, tensor products of domains, fields of Hahn series, quantifier elimination, saturated structures) and [PaperLib](https://github.com/google-deepmind/formal-papers) (fields of Hahn series). The files of PaperLib that it needs are in the folder [`PaperLib`](../PaperLib), without changes. The files in `Formalized/Vendor` are copied, those from TauCeti from a later version, and from PaperLib a part of a file on the definable and the algebraic closure. All three projects are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
