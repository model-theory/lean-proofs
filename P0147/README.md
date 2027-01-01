# Proper sample compression schemes need exponential size

This folder contains a proof in [Lean 4](https://lean-lang.org/) of Theorem 1 of the paper

> S. Hanneke and A. Shaeiri, *Proper Sample Compression Requires Exponential Size*, 2026, [arXiv:2612.44200v1](https://arxiv.org/abs/2612.44200v1).

The theorem answers two questions of A. Chernikov, *Proper sample compression schemes for VC classes*, 2026, [arXiv:2611.40502v2](https://arxiv.org/abs/2611.40502v2), Problem 3.16. **It is due to Hanneke and Shaeiri.** Only the formal proof was made in the project [Open problems in model theory](https://model-theory.github.io/).

**The statements in Lean are those of the sources. The proof follows the one of the paper, with some simplifications**; the places are listed [below](#where-the-proof-leaves-the-paper).

To know what is proved it is enough to read one file, [`Challenge.lean`](Challenge.lean). It contains the six theorems and all definitions that they need beyond [Mathlib](https://github.com/leanprover-community/mathlib4), with explanations. The program `lake comparator`, which belongs to Lean, checks that [`Solution.lean`](Solution.lean) proves exactly these statements ([how to check it](../README.md#how-to-check-the-proofs)).

## What is proved

Let $`\mathcal C`$ be a nonempty class of functions from a set $`X`$ to $`\{0, 1\}`$. Its *VC-dimension* is the largest size of a finite set $`B \subseteq X`$ such that every function from $`B`$ to $`\{0, 1\}`$ is the restriction of a member of $`\mathcal C`$. A *labelled sample* is a finite set of points of $`X`$ with labels in $`\{0, 1\}`$. A *labelled sample compression scheme* for $`\mathcal C`$ replaces every sample that some member of $`\mathcal C`$ realizes by a small labelled subsample and a little extra information, from which a function on $`X`$ that agrees with the whole sample can be reconstructed. If the subsamples have at most $`k`$ points and the extra information ranges over a finite set $`I`$, then the *total size* of the scheme is $`k + \log_2 |I|`$. The scheme is *proper* if the reconstructed function always belongs to $`\mathcal C`$.

Chernikov proves that, for some constant $`K`$, every nonempty class of VC-dimension at most $`d`$ has a proper scheme of total size at most $`2^{Kd}`$ (Theorem 1.2), and asks whether the total size can be bounded by a polynomial in $`d`$, or even by $`O(d)`$ (Problem 3.16). If the scheme need not be proper, then the answer to the first question is yes, by Y. Cai and others, *Near-quadratic sample compression for all VC classes* ([arXiv:2611.25011](https://arxiv.org/abs/2611.25011), Theorem 1.1), with total size $`O(d^2 \log^2 d)`$; and S. Floyd and M. K. Warmuth, *Sample compression, learnability, and the Vapnik–Chervonenkis dimension* ([Machine Learning 21 (1995)](https://doi.org/10.1007/BF00993593)), conjecture that $`O(d)`$ is enough. For proper schemes, the answer to both questions of Chernikov is no.

* **There is no polynomial bound, and no bound $`O(d)`$.** There is no polynomial $`q`$ such that, for all $`d`$, every nonempty class of VC-dimension at most $`d`$ has a proper scheme of total size at most $`q(d)`$. The same is true for functions $`b`$ with $`b(d) = O(d)`$ in the place of $`q`$.
* **The total size has to be exponential.** There is a constant $`c > 0`$ such that, for every large $`d`$, a total size that is enough for all nonempty classes of VC-dimension at most $`d`$ is at least $`2^{cd}`$. This is the lower bound in Corollary 2 of Hanneke and Shaeiri.
* **The theorem of Hanneke and Shaeiri.** There is a constant $`c > 0`$ such that, for every large $`d`$, there is a countable class of VC-dimension $`d`$ for which every proper scheme has $`k \ge 2^{cd}`$, for every finite set $`I`$.
* **Theorem 1 as it stands in the paper.** It allows more schemes: the points that are kept form a sequence, in which points may be repeated. Moreover, the scheme needs to be correct only for the samples with all labels $`0`$ that agree with exactly one member of the class. In part (i) the class is countable and does not depend on $`I`$. In part (ii) the set $`X`$ is finite, and the class depends on a bound for the size of $`I`$.

| In the sources | In Lean, in `Challenge.lean` |
|---|---|
| Shattered sets and the VC-dimension (Chernikov, Definition 1.1 (i)) | `Shatters`, `vcDim` |
| Samples that are realizable (Definition 1.1 (ii)) | `Agrees`, `Realizable` |
| Labelled sample compression schemes, proper schemes, the total size (Definition 1.1 (iii) to (v)) | `Scheme`, `Scheme.IsProper`, `Scheme.totalSize` |
| The total size $`t`$ is enough for all nonempty classes of VC-dimension at most $`d`$ | `SizeSuffices` |
| **The two questions of Problem 3.16 of Chernikov** | **`P0147.no_polynomial_bound`**, **`P0147.no_linear_bound`** |
| Corollary 2 of Hanneke and Shaeiri, the lower bound | `P0147.two_pow_le_totalSize` |
| **Theorem 1 (i) of Hanneke and Shaeiri, for the schemes of Chernikov** | **`P0147.exists_class`** |
| Schemes that keep a sequence of points (Hanneke and Shaeiri, Section 1.1) | `CompressesProperly` |
| **Theorem 1 of Hanneke and Shaeiri, in the strong form** | **`P0147.theorem_one_i`**, **`P0147.theorem_one_ii`** |

In `Challenge.lean` a sample is a finite set of labelled points. Chernikov defines it as a pair of a finite set and a function on it, and the maps of a scheme only for realizable samples. The file [`Formalized/P0147/Literal.lean`](../Formalized/P0147/Literal.lean) contains this definition as well, and proves that the same nonempty classes have proper schemes, with the same $`k`$ and the same $`I`$.

Not formalized are the theorem of Chernikov, which is the upper bound in Corollary 2, and the remarks of Hanneke and Shaeiri on monotone compression schemes.

## The proof in Lean

The main file is [`Formalized/P0147.lean`](../Formalized/P0147.lean); the names below are files in `Formalized/P0147`.

Let $`k`$ and $`q`$ be positive integers. Finite classes are constructed in $`k`$ rounds. After every round there are a finite set of *concepts* and a finite set of *tests*, each of which rejects some of the concepts. There is also a random list of tests, whose places are called *slots*, together with a random concept, the *target*. In the end the concepts become functions on the set of tests, which have the value $`1`$ at the tests that reject them.

* **One round** (`Stage`). After every round the following is true for all random choices: the target passes all tests in the list, and every other concept is rejected by exactly one of them. In one round, every old test in the list gets a random *name*. The new concepts are the pairs $`(h, z)`$ of an old concept $`h`$ and a word $`z`$ over an alphabet with $`q`$ letters. The letters are indexed by the sets of at most $`k`$ names that can be assigned at the same time. A random word $`a`$ is added to the target. An old test is replaced by a test that shows its name and all letters of $`a`$ whose index does not contain this name; it rejects $`(h, z)`$ only if $`z`$ has the letters that are shown. So for $`z \ne a`$ at most one name, the *candidate*, can reject $`(h, z)`$. It need not be the name that was assigned to the test in its slot. Therefore new tests are added, which show the whole word $`a`$: three for every old slot, which compare the candidate with the assigned name, and one *default test* for the case that there is no candidate.
* **Names** (`Names`). The set of the old tests gets the structure of a group and a linear order. A random *path* consists of two sequences $`u`$ and $`v`$ of tests, indexed by the tests, and of a marked index $`r`$. The name of a test $`x`$ shows $`r`$, the values of $`v`$ up to $`r`$ and the values of $`u`$ from $`r`$ on, where $`v_r + u_r = x`$ and $`r`$ is the first index with this sum. A candidate that is different from the assigned name is a name with a smaller index on the same path, or one with a larger index, or it does not lie on the path. The three new tests show what is needed for one of these three conditions: $`v_r`$ is missing in the first one, $`u_r`$ in the second one, and $`r`$ in the third one. So each of them alone says little about $`x`$: every set of values is at most twice as likely as for a random path.
* **The target is hard to guess** (`Guess`). A rule that sees the tests in fewer than $`j`$ slots, which are chosen in advance, finds the target after $`j \le k`$ rounds with probability at most $`2^j / q`$. If it sees only tests in old slots, then one letter of the last word is missing. Otherwise, one of the new tests can be replaced by a random one, and the rule becomes a rule for the old target that sees fewer tests.
* **There are few patterns** (`Patterns`, `Round`). Let $`m = 12 \mu`$ tests be given, which may come from different lists. Every concept gives a subset of them, the tests that reject it. One round increases the largest possible number of these subsets, which is $`1`$ at the beginning, at most by $`p \cdot 2^{m - \mu} + 2 \cdot 3456^\mu`$, where $`p`$ is a polynomial in $`k`$ and $`m`$; note that $`3456 < 2^{12}`$. For the proof by induction on the rounds, every test is replaced by a set of at most $`k`$ tests from one list. All concepts with one suitable word $`w`$ together give no more subsets than the old concepts. For the other concepts, either one and the same candidate is responsible for at least $`\mu`$ of the tests, and there are few possibilities for what happens there, or few of the tests reject the concept.
* **The class** (`Class`, `Large`). Let $`k = 2^\nu`$ and $`m = 60 \nu`$. If $`\nu`$ is large, then there are fewer than $`2^m - 1`$ subsets, for every $`q`$. For $`d \ge m`$ take the disjoint union of the sets of tests for all numbers $`q`$ and of a set of $`d`$ further points. The class consists of the concepts for all $`q`$ and of all functions on the $`d`$ further points, where every function gets the value $`1`$ outside its own part. Some function has the value $`0`$ on a whole shattered set. So a shattered set lies in one part, and it follows that the VC-dimension is $`d`$. For a proper scheme, consider the sample of the tests in a list, with all labels $`0`$. Only the target agrees with it. If the scheme keeps fewer than $`k`$ points, then every sequence of fewer than $`k`$ slots and every element of $`I`$ give a rule for guessing the target, and for every list one of these rules is right. Their number does not depend on $`q`$, so this is impossible for large $`q`$.

### Where the proof leaves the paper

| | In the paper | In Lean |
|---|---|---|
| The tests and the names | For every slot, the tests that can occur there are identified with elements of $`\mathbb Z/n\mathbb Z`$, and the paths are sequences of length $`n`$ of such elements | All tests form one finite set, which itself gets a group structure and a linear order. The paths are functions from this set to itself |
| The random path of a test | It is chosen under the condition that the marked index is the first one that belongs to this test | A path is chosen under the condition that the marked index is the first one that belongs to the element $`0`$ of the group. The test is then added to the second sequence. So the same random choice serves all tests, all choices are uniform choices from finite sets, and all probabilities are written as numbers of elements |
| The indices of the letters | sets of names that can be assigned at the same time | triples of an outcome, a choice of paths and a set of at most $`k`$ slots, each of which gives such a set of names |
| The bound in Lemma 5 | $`2^{j-1}/q`$ | $`2^j/q`$ |
| The number of possibilities for the position of a name with respect to several paths (Claim 7) | is bounded by dividing every path into segments | is bounded with four sets of paths that grow or shrink with the index of the name. On a fixed path, the sizes of these sets determine the position of the name with respect to all paths |
| Subsets with few elements (Lemma 6) | Hoeffding's inequality | the identity $`\sum_{A \subseteq J} 2^{\lvert J \rvert - \lvert A \rvert} = 3^{\lvert J \rvert}`$ |
| The numbers | $`k = \lceil 2^{d/50} \rceil`$ rounds, patterns on $`d`$ tests | $`k = 2^\nu`$ rounds, patterns on $`60 \nu`$ tests, where $`\nu = \lfloor d/60 \rfloor`$. This gives $`c = 1/100`$; no attempt was made to find a good constant |

## Libraries

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), which is under the Apache License 2.0, and no other library.

## How it was made

The proof in Lean was written by AI agents, and so were the statement file and this text. Lean has checked the proof. That the statements say what the sources say was checked by AI agents only; no human expert has checked it. The details are in [`formalization.yaml`](formalization.yaml).
