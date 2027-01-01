# VC-minimal theories have low VC-density

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the main theorem, 1.4, of the paper

> *VC-minimal theories have low VC-density*, version 3 of 1 January 2027, <https://model-theory.github.io/papers/P0052/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the three theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $T$ be a complete first-order theory. How many subsets of a finite set $A$ can be defined by the instances $\varphi(x; b)$ of a formula $\varphi(x; y)$? The formula has *VC-density at most* $d$ if there is a constant $K$ such that every finite nonempty set $A$ of $`x`$-tuples has at most $K \cdot |A|^d$ subsets of the form $`\{a \in A : \varphi(a; b)\}`$.

A theory is *VC-minimal* (H. Adler, [2008](https://web.archive.org/web/20091211055520/http://www.logic.univie.ac.at/~adler/docs/vcm.pdf)) if there is a set of formulas $\varphi(x; y)$ in a single variable $x$ with two properties. Any two sets that are defined by instances of these formulas are disjoint, or one of them contains the other, or their union is the whole model. All other definable sets of elements are Boolean combinations of such sets. Examples are the strongly minimal and the weakly o-minimal theories and the theories of algebraically closed valued fields.

V. Guingona, *On VC-density in VC-minimal theories*, [arXiv:1409.8060v1](https://arxiv.org/abs/1409.8060v1), Open Question 1.3, asks whether in a VC-minimal theory every formula $\varphi(x; y)$ has VC-density at most $|y|$, the number of its parameter variables. V. Guingona and M. C. Laskowski, *On VC-minimal theories and variants*, [arXiv:1110.4274v1](https://arxiv.org/abs/1110.4274v1), had asked the same in the form "If $T$ is VC-minimal, then does $T$ have low VC-density?", and they attribute the question to M. Aschenbrenner, A. Dolich, D. Haskell, D. Macpherson and S. Starchenko. With the VC-density defined as an infimum of exponents, the positive answer is stated as a conjecture in Guingona's Ph.D. thesis ([University of Maryland, 2011](https://hdl.handle.net/1903/11660), Conjecture 4.4.1) and in a report of Starchenko ([Oberwolfach Rep. 10 (2013)](https://doi.org/10.4171/OWR/2013/01), page 22). In this form it also follows from a theorem of A. Chernikov, [*Bounding VC density by dp-rank*](https://github.com/archernikov/vc-density-dp-rank/tree/104fdf8c45ddc68061bb06145d59516e007522cd), 2026, a proof in Lean (`VC.home`): in every complete dp-minimal theory all formulas $\varphi(x; y)$ have VC-density at most $|y|$ in this sense, and VC-minimal theories are dp-minimal (Aschenbrenner et al., [arXiv:1109.5438v1](https://arxiv.org/abs/1109.5438v1), page 41 and Corollary 5.13). Chernikov's theorem also answers Question 1.7(ii) of the paper, which is about all dp-minimal theories. Theorem 1.4 below has the bound $K \cdot |A|^{|y|}$ with the exponent $|y|$ itself. For dp-minimal theories in general this stronger bound is false; see the entry [P0050](../P0050/README.md). The bound $|y|$ is the best one that is possible for all formulas.

The answer was known to be yes for $|y| \le 2$ (Guingona, Theorem 1.4). For all $y$ it was known for weakly o-minimal theories ([arXiv:1109.5438v1](https://arxiv.org/abs/1109.5438v1), Theorem 1.1) and for strongly minimal theories ([arXiv:1109.5437v2](https://arxiv.org/abs/1109.5437v2), Section 3.4), both by Aschenbrenner, Dolich, Haskell, Macpherson and Starchenko, for fully VC-minimal theories (Guingona and Laskowski, Theorem 3.14), and for algebraically closed valued fields and variables of the field sort (S. Basu and D. Patel, [arXiv:1804.06429v3](https://arxiv.org/abs/1804.06429v3), Corollary 1).

**Theorem 1.4.** Let $T$ be a complete VC-minimal theory, and let $\varphi(x; y)$ be a formula. Then there is a constant $K$ such that, in every model of $T$, every finite nonempty set $A$ of $`x`$-tuples has at most $K \cdot |A|^{|y|}$ subsets of the form $`\{a \in A : \varphi(a; b)\}`$.

So the answer is yes. The same bound holds in every complete theory that is the reduct of a VC-minimal theory. The theory of dense cyclic orders is an example of such a theory that is not VC-minimal itself.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| Definition 1.2 and Section 1.2: VC-minimal theories, in the sense of Adler | `Set.Crosses`, `Formula.unarySet`, `Theory.IsVCMinimal` |
| Definition 1.1: VC-density, in the terms of Guingona and Laskowski | `Formula.typeOver`, `Theory.HasVCDensityLE`, `Theory.HasLowVCDensity` |
| **Theorem 1.4** | **`P0052.vcDensity_le_card_parameters`** |
| **Theorem 1.4**, in the terms of Guingona and Laskowski | **`P0052.hasLowVCDensity`** |
| Section 1.2: the result for reducts | `P0052.hasLowVCDensity_of_reduct` |

The paper works in a monster model of $T$. In Lean the conditions are required in all models of $T$. By the compactness theorem and the theorem of Löwenheim and Skolem this is the same; the proof is in [`Formalized/Common/VCMinimalMonster.lean`](../Formalized/Common/VCMinimalMonster.lean).

## The proof in Lean

The main file is [`Formalized/P0052.lean`](../Formalized/P0052.lean); the names below are files in `Formalized/P0052`. The proof takes place in a monster model $M$ and eliminates the parameter variables one after the other. The induction needs a more general statement, in which at most $p$ sets belong to every value of the parameters, and not only one (Theorem 1.5 of the paper).

1. **Balls.** The definable subsets of $M$ are Boolean combinations of sets from a *directed* family, in which any two members are disjoint or nested. (One fixes an element of $M$ and replaces every set that contains it by its complement.) The members of the family are called balls. Every definable set is the set of all points that lie in an odd number of members of a finite set of balls, and for the sets in a definable family boundedly many balls from one definable family are enough (`Splittings`, `Components`, `Balls`, `ReducedBound`, `UniformBalls`).
2. **An invariant choice.** Let many partial functions on the set of balls be given that agree with each other up to boundedly many exceptions, and whose domains have a simple shape with respect to inclusion. Then there is one function that agrees with each of them up to boundedly many exceptions and that is invariant under all symmetries of the data (`Regions`, `Energy`, `Choice`).
3. **The balls at which the sets change.** Let one parameter $u$ move and let the others, $v$, be fixed. For a small finite set $S$, count how many of the $p$ sets that belong to $(u, v)$ have a given trace on $S$. These numbers change only at finitely many balls. The main step of the proof shows that each of these balls is algebraic over $v$ and a *single* element of $S$ (`LimitLists`, `Boundary`, `FiniteOrbit`, `Control`). For this one compares the sets that belong to a point just outside of a ball with those that belong to a generic point of the ball, and uses the invariant choice for bijections between them.
4. **Elimination of a variable.** Let $J$ be a finite set. Take the smallest one of the balls around $u$ that belong to $v$ and elements of $J$. It belongs to a single element of $J$, and it determines the traces on $J$ up to boundedly many possibilities (`Reconstruct`, `Eliminate`, `Lists`). So $u$ can be replaced by an element of $J$, and the number of traces grows by a factor of at most a constant times $|J|$ (`Definable`, `Step`, `Covers`).

For a fixed constant, the bound for sets with a given number of elements is a first-order sentence. So it holds in all models, and also for reducts.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| Definition of VC-minimal theories | by a directed family; the definition of Adler is discussed in Section 1.2 | the definition of Adler, which is more general. The family is made directed at the beginning of the proof |
| Components of balls | connected components of the graph in which every ball that is a finite union of smaller balls is joined to the maximal balls inside it | two balls are in the same component if they lie in a ball $D$ such that there are only finitely many balls between them and $D$, and all of these, except possibly the two given ones, are finite unions of smaller balls |
| Points just outside of a component, and generic points | elements of an elementary extension | ultrafilters |
| Number of balls that describe a definable set | shortest representations; bounded by compactness | all reduced representations; an explicit bound |
| Invariant choice (Proposition 3.1) | centres of bounded sets in a Hilbert space | finitely supported weights that nearly maximize a certain function |
| Passage from finitely many balls to all of them in this proof | compactness theorem for propositional logic | a limit along an ultrafilter |
| Bijections (Section 4) | sets of families of bijections | sets of pairs that contain the graph of a bijection |
| Balls that belong to an element of $S$ (Corollary 5.1) | contain all balls at which the numbers of step 3 change | determine the traces on small sets; this is easier to express by a formula |
| Induction | with imaginary elements | with tuples of elements of $M$. This is enough, because only the number of different sets has to be bounded, and not the number of tuples |

The library also contains Theorem 1.5 of the paper and its Corollary 1.6 on parameters that are algebraic over $|y|$ elements (`Algebraic`), and a proof that in general the exponent $|y|$ cannot be replaced by a smaller real number (`Sharp`). These results are not compared, and the three theorems above do not use them. Theorem 5.5 of the paper, for a larger class of theories, is not formalized.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [TauCeti](https://github.com/TauCetiProject/TauCeti). The additional results in `Algebraic` also use [`Formalized/Vendor/PaperLib/ModelTheory/DefinableClosure.lean`](../Formalized/Vendor/PaperLib/ModelTheory/DefinableClosure.lean), a part of a file of [PaperLib](https://github.com/google-deepmind/formal-papers). All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
