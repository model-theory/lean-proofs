# Morley products of generically stable types are generically stable

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorem 5.4 of the paper

> G. Conant, K. Gannon and J. E. Hanson, *Generically stable Keisler measures*, 2026, [arXiv:2608.24605v2](https://arxiv.org/abs/2608.24605v2),

for classical first-order logic. **The theorem is due to these three authors**, who prove it for classical and for continuous logic. Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/). **The proof in Lean follows theirs, with some simplifications**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the theorem and all definitions that it needs beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly this statement ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $T$ be a complete theory with the monster model $\mathcal{U}$, and let $M$ be a small elementary submodel. A *global type* is a complete type over $\mathcal{U}$. A global type $p$ is *generically stable* over $M$ if it is invariant over $M$ and every Morley sequence $a_0, a_1, \dots$ of $p$ over $M$ converges to $p$: every formula in $p$ is true of all but finitely many of the $a_i$. Here every $a_i$ realizes the restriction of $p$ to $M$ and the $a_j$ with $j < i$. The authors of the theorem take the $a_j$ with $j > i$; both conventions give the same generically stable types. The notion is due to A. Pillay and P. Tanović. The *Morley product* $p(x) \otimes q(y)$ of two global types that are invariant over $M$ contains the formula $\varphi(x, y, c)$ if $\varphi(x, b, c)$ belongs to $p$, where $b$ realizes the restriction of $q$ to $M$ and $c$.

G. Conant, K. Gannon and J. E. Hanson ask in *Generic stability, randomizations, and NIP formulas* ([J. Math. Log. (2025)](https://doi.org/10.1142/S0219061325500163), [arXiv:2308.01801v3](https://arxiv.org/abs/2308.01801v3), Question 4.1): "Is the Morley product of two generically stable types generically stable?" For the powers of one type this is Question 3.3 of J. Dobrowolski and K. Krupiński, *On ω-categorical, generically stable groups* ([arXiv:1108.3481](https://arxiv.org/abs/1108.3481), J. Symb. Log. 77 (2012)). The answer was known to be yes in theories without the independence property, in NTP₂ theories (Corollary 4.13 of the article with the question) and in treeless theories (I. Kaplan, N. Ramsey and P. Simon, *Generic stability independence and treeless theories*, [arXiv:2305.01296v2](https://arxiv.org/abs/2305.01296v2), Corollary 4.7). The answer is yes in every theory.

* **The theorem of Conant, Gannon and Hanson.** Let $M$ be a small subset of the monster model $\mathcal{U}$, and let $p(x)$ and $q(y)$ be global types in finitely many variables that are generically stable over $M$. Then the global type $p \otimes q$ exists, it is unique, and it is generically stable over $M$.

If $p$ and $q$ are generically stable over two different small sets, then both are generically stable over the union of these sets. So the theorem covers this case, too.

| In the sources | In Lean, in `Challenge.lean` |
|---|---|
| monster models | `P0054.IsMonster` |
| global types, invariant types, Morley sequences | `GlobalType`, `GlobalType.IsInvariant`, `GlobalType.IsMorleySequence` |
| generically stable types (arXiv:2608.24605v2, Definition 3.1) | `GlobalType.IsGenericallyStable` |
| the Morley product (arXiv:2308.01801v3, Definition 1.7, for types) | `GlobalType.IsMorleyProduct` |
| **Theorem 5.4 of arXiv:2608.24605v2, for classical logic** | **`P0054.morleyProduct_isGenericallyStable`** |

The theorem is about a given monster model. That every structure has an elementary extension that is a monster model is proved in the library ([`Formalized/Common/Monster.lean`](../Formalized/Common/Monster.lean)).

## The proof in Lean

The main file is [`Formalized/P0054.lean`](../Formalized/P0054.lean); the names below are files in `Formalized/P0054`. Let $p$ be generically stable over $M$.

1. **A uniform bound** (`Commute`). Let $\psi(x; w)$ be a formula over $M$, and let $d$ be a tuple such that $\psi(x; d)$ does not belong to $p$. Then there are a formula $H(w)$ over $M$ that is true of $d$ and a number $N$ with the following property: if $H(w)$ is true, then $\psi(x; w)$ is false of some of the first $N$ members of every Morley sequence of $p$ over $M$. Otherwise there are, by compactness, a Morley sequence and a tuple $d'$ with the same type over $M$ as $d$ such that $\psi(x; d')$ is true of all members of the sequence. Then $\psi(x; d')$ belongs to $p$, and since $p$ is invariant, $\psi(x; d)$ belongs to $p$, too.
2. **Formulas that are false of almost all pairs** (`Pairs`). Let $b_0, b_1, \dots$ be tuples whose types over $\mathcal{U}$ converge to a global type $q$, and let $a_0, a_1, \dots$ be a Morley sequence of $p$ over $M$ and all $b_i$. Let $e_0, e_1, \dots$ be a Morley sequence of $p$ over $M$, and let $D(x, y, z)$ be a formula over $M$ such that no $x, y, z$ satisfy $D(x, y, z)$ and $D(e_0, y, z), \dots, D(e_{n-1}, y, z)$. Then, for every $c$, the formula $D(a_i, b_i, c)$ is true for only finitely many $i$. The proof is by induction on $n$.
   * Suppose that the formula $D$ satisfies the condition for $n + 1$ and that $D(a_i, b_i, c)$ is true for infinitely many $i$, without loss of generality for all $i$. Let $\psi(x; x_0, \dots, x_{n-1})$ say that there are $y$ and $z$ with $D(x, y, z)$ and $D(x_0, y, z), \dots, D(x_{n-1}, y, z)$. Step 1 for $\psi$ and $d = (a_0, \dots, a_{n-1})$ gives a formula $H$ and a number $N$. Let $k = N + 1$.
   * The sequence of the $a_i$ is indiscernible over the $b_i$. So for every $t < N$ there is a tuple $c_t$ such that $D(a_{ki}, b_i, c_t)$ is true for all even $i$, and $D(a_{ki+t}, b_i, c_t)$ is true for all odd $i$.
   * Let $\Xi(y, z_0, \dots, z_{N-1})$ say that there are $x_0, \dots, x_{n-1}$ for which $H(x_0, \dots, x_{n-1})$ and all $D(x_j, y, z_t)$ are true. The formula which says that all $D(x, y, z_t)$ are true, but not $\Xi(y, z_0, \dots, z_{N-1})$, satisfies the condition for $n$. By the induction hypothesis, $\Xi(b_i, c_0, \dots, c_{N-1})$ is true for almost all even $i$. Since the types of the $b_i$ converge, it is true for almost all $i$.
   * For an odd $i$ this gives $x_0, \dots, x_{n-1}$ such that $H(x_0, \dots, x_{n-1})$ is true and $\psi(a_{ki+t}; x_0, \dots, x_{n-1})$ is true for all $t < N$. This contradicts step 1 for the Morley sequence $a_{ki}, a_{ki+1}, \dots$.
3. **Pairs of sequences** (`Pairs`). In the situation of step 2 the types of the pairs $(a_i, b_i)$ converge to $p \otimes q$. Let $\varphi(x, y, c)$ be a formula in $p \otimes q$. Step 1 for $\neg\varphi$ gives a formula $F(y, z)$ over $M$ such that $F(y, c)$ belongs to $q$ and such that $F(y, z) \wedge \neg\varphi(x, y, z)$ satisfies the condition of step 2 for some $n$. So this formula is false of almost all pairs. Since $F(b_i, c)$ is true for almost all $i$, so is $\varphi(a_i, b_i, c)$.
4. **Morley sequences of the product** (`Commute`, `Product`). The type $p$ commutes with every type that is invariant over $M$. So if the pairs $(a_i, b_i)$ are a Morley sequence of $p \otimes q$ over $M$, then the $a_i$ are a Morley sequence of $p$ over $M$ and all $b_i$. The $b_i$ are a Morley sequence of $q$ over $M$, so their types converge to $q$ if $q$ is generically stable over $M$. Now step 3 applies.

That the Morley product of two invariant types exists and is unique is proved in `Product`.

### Where the proof leaves the paper

The steps and the induction are those of the paper: step 3 is Lemma 5.2 there, and step 2 is the claim in its proof.

| | In the paper | In Lean |
|---|---|---|
| The logic | continuous logic, which contains classical logic. The formulas have real values, and the estimates have errors $\varepsilon$ | classical logic |
| Step 1 | two facts are used: the type $p$ is definable over $M$, and for every formula there is a bound for the number of the members of a Morley sequence that differ from $p$ (Fact 3.4 (b) of [arXiv:2308.01801v3](https://arxiv.org/abs/2308.01801v3)). In the induction the definition of the formula $\psi$ for the type $p$ stands in the place of $\neg H$ | one compactness argument gives the formula $H$ and the number $N$. Definability is not used |
| The tuples $c_t$ in step 2 | are the images of $c$ under the powers of an automorphism that fixes all $b_i$ and all $a_i$ with even $i$, and maps $a_i$ to $a_{i+2}$ for odd $i$. It exists because the $a_i$ are an indiscernible set | come from increasing maps on the indices, so it is enough that the $a_i$ are an indiscernible sequence |
| The beginning of the induction | $n = 1$ | $n = 0$. For this, the formula $D(x, y, z)$ with a further tuple $x$ is a part of the condition on $D$ |
| Step 4 | uses that the sequences of the $a_i$ and of the $b_i$ are mutually indiscernible (Fact 5.1) | proves from commutation, one $b_j$ after the other, that the $a_i$ are a Morley sequence over $M$ and all $b_j$ |

The paper contains much more. Its Theorem 5.4 also holds for continuous logic; this part is not formalized here. Theorem 1.3, the same result for Keisler measures, and Theorem 1.1, on three equivalent definitions of generically stable measures, are not formalized either.

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), and from [TauCeti](https://github.com/TauCetiProject/TauCeti) saturated structures and the compactness theorem for formulas with free variables; some lemmas of a later version of TauCeti are copied to `Formalized/Vendor`. Both projects are under the Apache License 2.0.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statement says what the sources say was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
