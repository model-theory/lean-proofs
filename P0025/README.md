# The theory ∀E₁(ℕ) has no nonstandard computable model

This folder contains a proof in [Lean 4](https://lean-lang.org/) of all theorems in the introduction, that is, Theorems 1.2, 1.3 and 1.7 and Corollaries 1.4 to 1.6, and of Proposition 2.3 of the paper

> *Tennenbaum phenomena in weak arithmetic: a dichotomy and a problem of Kaye*, version 6 of 1 January 2027, <https://model-theory.github.io/papers/P0025/>.

**The statements in Lean are those of the paper. The proof differs in part from the one in the paper**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the fifteen theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

S. Tennenbaum proved in 1959 that Peano arithmetic, PA, has no nonstandard computable model. For which other theories of arithmetic is this true, too? A formula of the language $`\{0, S, +, \cdot, <\}`$ is an *$`E_1`$ formula*, or a bounded existential formula, if it has the form $`\exists v_1 < t_1 \cdots \exists v_n < t_n\, \theta`$ with a quantifier-free formula $\theta$ and terms $`t_i`$ that contain none of the variables $`v_i, \dots, v_n`$. The theory $`\forall E_1(\mathbb N)`$ is the set of all sentences $`\forall \bar x\, \varphi(\bar x)`$ with an $`E_1`$ formula $\varphi$ that are true in $\mathbb N$. R. Kaye, *Diophantine induction*, [Ann. Pure Appl. Logic 46 (1990)](https://doi.org/10.1016/0168-0072(90)90076-E), Problem 6.6, asked whether this theory has a nonstandard computable model. By results of Kaye the same question for the theory $`IE_1^-`$ of parameter-free induction for $`E_1`$ formulas is equivalent; see P. D'Aquino, *Toward the limits of the Tennenbaum phenomenon*, [Notre Dame J. Formal Logic 38 (1997)](https://doi.org/10.1305/ndjfl/1039700698), Theorem 1.2.

For induction for $`E_1`$ formulas with parameters there is no such model (G. Wilmers and J. Paris), and for induction for quantifier-free formulas there is one (J. Shepherdson). Kaye reduced the question to the existence of a certain slowly growing function whose graph is defined by an $`E_1`$ formula (Proposition 6.7, with a sketch of the proof). An answer to the question can also be derived from Propositions 4.2 and 5.2 of OpenAI, *Single-fold Diophantine representations*, [preprint, 2026](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Single-fold-Diophantine-representations-September-24-2026/paper.pdf); Section 1.6 of the paper explains how.

The answer to the question is no, for both theories. The theorems are about the nonstandard models of the theory $`\mathrm{PA}^-`$, whose models are the nonnegative parts of discretely ordered rings. In such a model the values of the terms $S(\cdots S(0)\cdots)$ form a copy of $\mathbb N$, the *standard part*. We say that a model has a *PA-segment* if it has a nonstandard initial segment that is closed under the operations and satisfies PA.

* **Theorem 1.2, the dichotomy.** There is a $`\Delta_0`$ formula $\Phi(y)$ such that for every nonstandard model $M$ of $`\mathrm{PA}^-`$ exactly one of the following statements is true: $M$ has a PA-segment; $\Phi$ defines $\mathbb N$ in $M$.
* **Theorem 1.3.** There is a true $`\forall E_1`$ sentence $\tau$ such that every nonstandard model of $`\mathrm{PA}^-`$ in which $\tau$ is true has a PA-segment. In particular, every nonstandard model of $`\forall E_1(\mathbb N)`$ has one, and $`\forall E_1(\mathbb N)`$ has no nonstandard computable model.
* **Corollary 1.4.** Every nonstandard model of $`IE_1^-`$ has a PA-segment, and $`IE_1^-`$ has no nonstandard computable model.
* **Corollary 1.5.** Let $B$ be a set of natural numbers. There is a nonstandard model of $`\forall E_1(\mathbb N)`$ with the universe $\mathbb N$ whose addition is computable from $B$ if and only if $B$ is of PA degree over the halting problem. For $`IE_1^-`$ the condition is that $B$ is of PA degree. The same is true for the multiplication, and also for all operations and the order together. A consequence is stated separately: the halting problem is computable from the addition, and also from the multiplication, of every nonstandard model of $`\forall E_1(\mathbb N)`$ with the universe $\mathbb N$.
* **Corollary 1.6.** Let $M$ be a nonstandard model of $`\forall E_1(\mathbb N)`$ or of $`IE_1^-`$. Then the structure $(M, +)$ is recursively saturated.
* **Theorem 1.7.** There are a real number $\gamma > 0$ and a function $g$ on $\mathbb N$ such that the relation $u = g(x)$ is defined in $\mathbb N$ by an $`E_1`$ formula and $g(x) = \gamma \sqrt{\log x} + O(1)$ for $x \ge 1$.
* **Proposition 2.3** (Tennenbaum's argument). If a model of $`\mathrm{PA}^-`$ with the universe $\mathbb N$ has a PA-segment, then neither its addition nor its multiplication is computable.
* **Checks of the definitions.** A model of $`\mathrm{PA}^-`$ is nonstandard if and only if it is not isomorphic to $\mathbb N$. Every model of $`\forall E_1(\mathbb N)`$ is a model of $`IE_1^-`$. There are nonstandard models of $`\forall E_1(\mathbb N)`$ with the universe $\mathbb N$, so the theorems are not about an empty class.

We do not claim that the results of this entry are new.

| In the paper | In Lean, in `Challenge.lean` |
|---|---|
| the language, and $\mathbb N$ as a structure | `Question.lang`, `Question.instStructureNat` |
| standard elements, nonstandard models | `Question.IsStandard`, `Question.IsNonstandard` |
| $`E_1`$ formulas, $`\Delta_0`$ formulas | `Question.IsE₁`, `Question.IsDelta0` |
| the theory $`\forall E_1(\mathbb N)`$, called $T$ in the paper | `Question.trueForallE₁` |
| models of $`\mathrm{PA}^-`$, of PA and of $`IE_1^-`$ | `Question.IsModelPAMinus`, `Question.IsModelPA`, `Question.IsModelIE₁Minus` |
| a nonstandard initial segment that satisfies PA | `Question.HasPASegment` |
| a formula defines $\mathbb N$ in $M$ | `Question.DefinesStandard` |
| computable models | `P0025.IsComputable` |
| **Theorem 1.2** | **`P0025.exists_formula_dichotomy`** |
| **Theorem 1.3**, the sentence $\tau$ | **`P0025.exists_sentence_hasPASegment`** |
| **Theorem 1.3**, for the theory $`\forall E_1(\mathbb N)`$ | **`P0025.hasPASegment_of_models_trueForallE₁`** |
| **Theorem 1.3**, last statement, and **Question 1.1** | **`P0025.not_exists_nonstandard_computable_model`** |
| **Corollary 1.4** | **`P0025.hasPASegment_of_models_IE₁Minus`**, **`P0025.not_exists_nonstandard_computable_model_IE₁Minus`** |
| the halting problem | `P0025.haltingSet` |
| binary trees, paths, PA degrees | `Question.IsBinaryTree`, `Question.IsPath`, `Question.IsPADegree`, `Question.IsPADegreeOver` |
| the operations of a model with the universe $\mathbb N$ are computable from $B$ | `Question.AddComputableFrom`, `Question.MulComputableFrom`, `Question.ComputableFrom` |
| **Corollary 1.5**, for $`\forall E_1(\mathbb N)`$ and for $`IE_1^-`$ | **`P0025.tfae_oracle_trueForallE₁`**, **`P0025.tfae_oracle_IE₁Minus`** |
| a consequence of Corollary 1.5 | `P0025.haltingSet_turingReducible_add_and_mul` |
| the structure $(M, +)$, recursively saturated structures | `P0025.additiveStructure`, `Question.IsRecursivelySaturated` |
| **Corollary 1.6** | **`P0025.isRecursivelySaturated_add`** |
| **Theorem 1.7** | **`P0025.exists_E₁_function`** |
| **Proposition 2.3** | **`P0025.not_computable_add_and_mul`** |
| nonstandard means not isomorphic to $\mathbb N$ (Sections 1.1 and 1.2) | `P0025.isNonstandard_iff_isEmpty_equiv` |
| $`\forall E_1(\mathbb N)`$ proves $`IE_1^-`$ (Section 2.2) | `P0025.isModelIE₁Minus_of_models_trueForallE₁` |
| there are nonstandard models with the universe $\mathbb N$ (well known) | `P0025.exists_nonstandard_model_equiv_nat` |

In Lean the set $\mathbb N$ already is the standard model. So another model with the universe $\mathbb N$ is given as a model on any set together with a bijection between this set and $\mathbb N$.

## The proof in Lean

The main file is [`Formalized/P0025/MainTheorems.lean`](../Formalized/P0025/MainTheorems.lean). The names below are files in `Formalized/P0025`.

* **Tables of truth values** (`Dichotomy/Table`, `Dichotomy/Segment`, `Dichotomy/Truth`, `Dichotomy/Existence`). A *table* of length $l$ is a pair of numbers that codes a finite array, by Gödel's $\beta$-function. The entries say which formulas with small numbers are true for small arguments, they give least witnesses for the quantifiers, and they contain levels $`u_0 < u_1 < \dots < u_l`$ with $`u_0 \ge l`$ such that the witnesses for arguments up to $`u_i`$ are below $`u_{i+1}`$. The condition for tables is a formula $\mathrm{Tab}(l, a, b)$ whose quantifiers are bounded and universal. In $\mathbb N$ there are tables of every length. If a model of $`\mathrm{PA}^-`$ has a table of nonstandard length, then the elements below the levels with standard index form a PA-segment.
* **The dichotomy** (`Dichotomy/Main`). The formula $\Phi(d)$ says that among the tables with numbers up to $d$ there is one of greatest length. If it is true for a nonstandard $d$, then this table has nonstandard length. In a PA-segment all elements satisfy $\Phi$.
* **The sentence τ** (`Sentences/Overspill`, `Sentences/Main`, `Curve`, `Chain`, `Exp`, `Digits`, `Cert`). Let $Q(k, \bar y) = 0$ be an equation that has a solution in $\mathbb N$ for every $k \in \mathbb N$. Then finitely many true $`\forall E_1`$ sentences are enough to show that every nonstandard model has a solution for some nonstandard $k$. Take a nonstandard element $x$ and a number $m$ of the size of an iterated logarithm of $x$, and let $k$ be a number such that there is a solution up to $m$ for $k$, but not for $k + 1$. That there is no solution is expressed by a certificate: some numbers with simple properties, among them two whose binomial coefficient is odd. They exist below $x$ because $m$ is so small. The numbers $m$ come from the points of an elliptic curve and Pell equations. This is applied to the equation that says that there are a table of length $k$ and a certificate for $\mathrm{Tab}$.
* **Parameter-free induction** (`ParameterFree/Induction`, `ParameterFree/Main`). For $`IE_1^-`$ a short argument finds a table of nonstandard length. In one of its cases the sentence $\tau$ is true in the model, and then Theorem 1.3 is used. For the other cases let $C(l, a, b, z)$ be the $`E_1`$ formula which says that $z$ is a certificate for $\mathrm{Tab}(l, a, b)$. In $\mathbb N$ it implies $\mathrm{Tab}(l, a, b)$, and for every $l$ there are $a, b, z$ with $C(l, a, b, z)$. By a theorem of Kaye (Theorem 5.4 of *Diophantine induction*), a model of $`IE_1^-`$ satisfies induction on $x$ for an $`E_1`$ formula $\varphi(x, p)$ with a parameter $p$ if the implication from $x$ to $x + 1$ holds for all values of the parameter. This is applied to formulas which say that $x$ is a bound for a certificate that is wrong, or for a certificate for a table of length $l$.
* **Tennenbaum's argument** (`Tennenbaum/Code`, `Tennenbaum/Unique`, `Tennenbaum/Tree`, `Tennenbaum/Main`). For every infinite computable binary tree a PA-segment has an element whose binary digits with standard index form an infinite path. The digits can be computed from the addition of the model by division with remainder, and also from the multiplication. If all $`\forall E_1`$ sentences that are true in $\mathbb N$ are true in the model, then this holds for the trees that are computable from the halting problem (`Degrees/Forward`).
* **Oracles of PA degree** (`Degrees`). For $`\forall E_1(\mathbb N)`$ the model consists of the primitive recursive functions modulo an ultrafilter on $\mathbb N$. The truth values of the inequalities between these functions are an infinite path in a tree that is computable from the halting problem. For $`IE_1^-`$ the model consists of the elements that are definable from a nonstandard element $c$ in a model of a complete theory. This theory contains $`\mathrm{PA}^-`$ and says that every nonempty set that is definable from $c$ has a smallest element. It is given by an infinite path in a computable tree.
* **The addition** (`Addition`). The proof takes place in the ring of the differences of the elements of $M$. As in the paper, a tuple $\bar b$ in $M$ has a copy in the PA-segment that behaves in the same way for linear forms with small coefficients. In the segment a computable set of formulas is satisfied by overspill, with a solution that is a quotient of small linear forms, and the same quotient is a solution in $M$. Quantifier elimination for Presburger arithmetic and its decidability come from PaperLib.
* **The slowly growing function** (`SlowFunction`). The logarithms of the sizes of the points $nP$ on an elliptic curve grow like $n^2$. So the quotient of the sizes of $(n + k)P$ and $nP$, for a fixed number $k$, shows how large $n$ is. With this quotient as a parameter of a Pell equation one can count up to about $\sqrt{\log x}$.
* **The halting problem** (`Code`, `Decode`, and [`Formalized/P0025.lean`](../Formalized/P0025.lean)). The consequence of Corollary 1.5 has a separate proof, which does not use the dichotomy: every nonstandard model of $`\forall E_1(\mathbb N)`$ has an element whose binary digits with standard index are those of the halting problem.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The dichotomy (Section 3) | two proofs: one with sequences that grow fast, from a theorem of K. McAloon and P. D'Aquino on initial segments and from axioms for $`I\Delta_0 + \mathrm{exp}`$; and a version with truth values (Section 3.2) | the version with truth values. Assignments of values to variables are iterated pairs, and formulas are replaced by relations that are built with eight operations |
| Theorem 1.3 (Section 4) | $\Phi$ is true at the beginning of a long chain of elements that grows exponentially, and a slowly growing function gives such chains. Two compactness arguments | tables of nonstandard length are found directly, by overspill for equations and with certificates. No compactness |
| Corollary 1.4 (Section 6.1) | cites results of Kaye on initial segments of the models of $`IE_1^-`$ in which some sentence of $`\forall E_1(\mathbb N)`$ is false, and the theorem of McAloon and D'Aquino | the argument described above. Of the results of Kaye it uses only the theorem on induction, which is proved in the files |
| Proposition 2.3 and Lemma 6.1 | the path is coded by the prime numbers that divide an element | by the binary digits of an element |
| Models for oracles of PA degree (Section 6.2) | models that consist of terms, from complete extensions of PA with new constants for all existential sentences | the two models described above |
| Corollary 1.6 (Section 6.3) | Dirichlet's theorem on simultaneous approximation; a computable sequence of formulas without quantifiers | one approximation after the other, each by a simple induction; a computable set of clauses |
| Theorem 1.7 (Section 5) | the equation $(xy + 1)^2 = x + y$, that is, the curve $y^2 + y = x^3 - x$ | the curve $y^2 = x^3 - x + 1$, whose rational points and canonical height are treated in TauCeti |

Not formalized: the remarks in Sections 4 and 5, among them those on the theory $`IE_1`$, on an existential formula in place of $\Phi$ and on a function that satisfies the conditions of Kaye's Proposition 6.7; and the examples in Section 7, with the table in Section 1.4 that depends on them.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) (the elliptic curve, computability with oracles, the ring of differences) and [PaperLib](https://github.com/google-deepmind/formal-papers) (the theorem of Matiyasevich, Robinson, Davis and Putnam, the halting problem, codes of formulas and of proofs, Presburger arithmetic). All of them are under the Apache License 2.0.

## How it was made

The paper says of itself that AI agents found its results and proofs and wrote most of the text. The proof in Lean was written by AI agents as well, including the parts that are not in the paper, and so were the statement file and this text. Lean has checked the proof. That the statements say what the paper says was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
