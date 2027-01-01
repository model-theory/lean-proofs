# A C-minimal group that is not abelian-by-finite

This folder contains a proof in [Lean 4](https://lean-lang.org/) of the theorem of the paper

> P. Simonetta, *An example of a C-minimal group which is not abelian-by-finite*, Proc. Amer. Math. Soc. 131 (2003), 3913–3917, [doi:10.1090/s0002-9939-03-06969-7](https://doi.org/10.1090/s0002-9939-03-06969-7).

**The theorem is due to P. Simonetta.** Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The group is the example of Simonetta, cited after E. Hrushovski and S. Rideau-Kikuchi. The proof was made for this entry from this description of the group, independently of the one in the paper**: that the group is C-minimal is derived from A. Robinson's theorem on quantifier elimination for algebraically closed valued fields.

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the two theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

A *C-relation* is a ternary relation $`C(x; y, z)`$ that says, roughly, that $`y`$ and $`z`$ are closer to each other than to $`x`$. The main example is the relation $`v(x - y) < v(y - z)`$ in a field with a nontrivial valuation $`v`$. The axioms are due to S. A. Adeleke and P. M. Neumann. They are the following, for all $`x`$, $`y`$, $`z`$ and $`w`$.

* (C1) If $`C(x; y, z)`$, then $`C(x; z, y)`$.
* (C2) If $`C(x; y, z)`$, then not $`C(y; x, z)`$.
* (C3) If $`C(x; y, z)`$, then $`C(w; y, z)`$ or $`C(x; w, z)`$.
* (C4) If $`x \ne y`$, then there is a $`z \ne y`$ with $`C(x; y, z)`$.

A structure with a C-relation is *C-minimal* if, in every structure that satisfies the same first-order sentences, each definable set in one variable is a Boolean combination of sets that are given by the C-relation and by the equality. This is an analogue of o-minimality. D. Macpherson and C. Steinhorn introduced it in *On variants of o-minimality* (Ann. Pure Appl. Logic 79 (1996), 165–209, [doi:10.1016/0168-0072(95)00037-2](https://doi.org/10.1016/0168-0072%2895%2900037-2)). A *C-minimal group* is a group with a C-relation that is invariant under multiplication from the left and from the right, such that this structure is C-minimal. Macpherson and Steinhorn proved that every C-minimal group has an abelian normal subgroup with a quotient of finite exponent, and they asked whether there is a C-minimal group that is not abelian-by-finite, that is, one without an abelian subgroup of finite index. The answer is yes.

* **The answer.** There are a group $`G`$ and a C-relation on $`G`$ that is invariant under multiplication from both sides, such that $`G`$ with this relation is C-minimal and no subgroup of finite index in $`G`$ is abelian.
* **The example.** Let $`K`$ be an algebraically closed field of characteristic $`p > 0`$ with a valuation ring $`V`$, and let $`t \ne 0`$ be a non-unit of $`V`$. On the set $`V/t^2V`$ there is the group law $`a \star b = a + b + t a^p b`$, and $`C(x; y, z)`$ means that $`y - z`$ does not divide $`x - y`$ in the ring $`V/t^2V`$. This group with this relation is C-minimal. Its commutators lie in the centre, so it is nilpotent of class at most $`2`$, and it has no abelian subgroup of finite index.

| In the sources | In Lean, in `Challenge.lean` |
|---|---|
| C-relations, with the axioms (C1) to (C4) (D. Macpherson, *Notes on o-minimality and variations*, MSRI Publications 39 (2000), Section 4.2) | `IsCRelation` |
| C-minimal structures (Macpherson and Steinhorn) | `cInstances`, `FirstOrder.Language.IsCMinimal` |
| a group with a ternary relation as a structure | `P0071.cGroup`, `P0071.cGroupStructure`, `P0071.cFormula` |
| **the theorem of Simonetta** | **`P0071.exists_cMinimal_group`** |
| the example of Simonetta, as it is described in E. Hrushovski and S. Rideau-Kikuchi, *Valued fields, metastable groups*, [arXiv:1709.08801v4](https://arxiv.org/abs/1709.08801v4), Example 6.25 (2) | `P0071.simonetta_example` |

There is a fifth axiom, which says that there are at least two elements. It holds here because a group that is not abelian-by-finite is infinite. Hrushovski and Rideau-Kikuchi describe Simonetta's group with the law $`a + b + t\beta(a, b)`$ for a bi-additive map $`\beta`$, defined over the prime field, that is not symmetric; here $`\beta(a, b) = a^p b`$.

## The proof in Lean

The main file is [`Formalized/P0071.lean`](../Formalized/P0071.lean); the names below are files in `Formalized/P0071` and, where it is said, in `Formalized/Common`. We write the valuation multiplicatively, so that $`V`$ is the set of all $`x`$ with $`v(x) \le 1`$, and small values mean small distances. Let $`G`$ be the group on the set $`V/t^2V`$.

* **The group** (`Defs`). In the ring $`V/t^2V`$ we have $`t^2 = 0`$, and the map $`a \mapsto a^p`$ is additive. So the group law is associative, and the inverse of $`a`$ is $`-a + t a^{p+1}`$.
* **The C-relation** (`Relation`). For $`x, y, z`$ in $`V`$, the relation $`C(x; y, z)`$ holds for the classes of these elements if and only if $`v(x - y)`$ is larger than $`v(y - z)`$ and than $`v(t^2)`$. The axioms follow from this; for (C4) one uses that the value group is dense. The relation is invariant under multiplication because $`a \star x - a \star y = (x - y)(1 + t a^p)`$ and $`x \star a - y \star a = (x - y)(1 + t(x - y)^{p-1}a)`$, and the second factors are units.
* **No abelian subgroup of finite index** (`Abelian`). We have $`a \star b - b \star a = t(a^p b - b^p a)`$, and multiples of $`t`$ lie in the centre. The residue map is a homomorphism from $`G`$ onto the additive group of the residue field $`k`$. If two elements of $`G`$ commute, then their residues $`\alpha`$ and $`\beta`$ satisfy $`\alpha^p\beta = \beta^p\alpha`$. Suppose that $`A`$ is an abelian subgroup of finite index. The image of $`A`$ in $`k`$ has finite index, so it is infinite, since $`k`$ is algebraically closed and so infinite. Let $`\alpha \ne 0`$ be an element of this image. All its elements $`\beta`$ are roots of the polynomial $`\alpha^p X - \alpha X^p`$, which has only finitely many roots. This is a contradiction.
* **Definable sets in the valued field** (`Common/ValuedFieldBalls`). Let $`\theta(x; c)`$ be a formula about the valued field $`K`$ with parameters $`c`$, where $`x`$ is one variable. By the theorem of Robinson (`Common/ValuedFieldQE`) its truth depends only on finitely many conditions $`v(P(x)) \le v(Q(x))`$ with polynomials $`P`$ and $`Q`$ whose degrees do not depend on $`c`$. Let $`r`$ be the root of these polynomials that is closest to $`x`$. Then $`v(P(x))`$ is a monomial in $`v(x - r)`$, and this monomial depends only on the position of $`v(x - r)`$ with respect to the distances of $`r`$ from the other roots. So there are finitely many balls, whose number does not depend on $`c`$, such that the truth of $`\theta(x; c)`$ depends only on the question in which of them $`x`$ lies.
* **Definable sets in the group** (`Minimal`). The group with its C-relation is interpreted in $`K`$ with the parameter $`t`$. So for a formula $`\varphi(x; b)`$ about $`G`$ there are balls as above. A ball whose centre is outside of $`V`$ or whose radius is larger than $`1`$ contains all elements of $`V`$ or none. A ball in $`V`$ with a radius larger than $`v(t^2)`$ is given by an instance of the C-relation: the conditions $`C(x; r, r + s)`$ and $`C(r + s; x, r)`$ compare $`v(x - r)`$ with $`v(s)`$. The other balls are contained in one class modulo $`t^2V`$, and they can be replaced by this class. So the truth of $`\varphi(x; b)`$ depends only on finitely many instances of the C-relation, and their number does not depend on $`b`$.
* **Elementarily equivalent structures** (`Common/CMinimal`). For each formula $`\varphi(x; y)`$ the last statement can be written as one first-order sentence. So it holds in every structure that satisfies the same sentences as $`G`$, and there each definable set in one variable is a Boolean combination of finitely many instances of the C-relation.
* **The field** (in the main file). For every prime number $`p`$ there is such a field: the algebraic closure of the field of Laurent series over the field with $`p`$ elements. It has a valuation ring in which the variable is a non-unit.

### Where the proof leaves the paper

The proof was made for this entry, independently of the one in the paper, and uses only the description of the group by Hrushovski and Rideau-Kikuchi. So there is no list of single places. What is taken from the sources is the group and the theorem of Robinson on quantifier elimination. The C-relation is the one that the valuation gives.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [TauCeti](https://github.com/TauCetiProject/TauCeti), which are under the Apache License 2.0. From TauCeti come the language of valued fields, general facts about quantifier elimination, the fact that the residue field of an algebraically closed valued field is algebraically closed, and the definition of the language of groups, which `Challenge.lean` repeats. The proof of quantifier elimination for algebraically closed valued fields in `Formalized/Common/ValuedFieldQE.lean` had been written for other entries of this repository.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the sources say was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
