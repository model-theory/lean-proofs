# Resilience is preserved under reducts

A. Chernikov, [*NTP₂ and resilience*](https://github.com/archernikov/ntp2-resilience/blob/7b32e4c2c37f3692162cf235b9260c688c733550/Challenge.lean#L21-L66) (Lean formalization, 2026), proves that a theory is resilient if and only if it is NTP₂. This is the theorem registered as [PALOMAR-2026-12-24-000151](https://data.palomar-registry.org/entries/PALOMAR-2026-12-24-000151-v1.json). The implication from resilience to NTP₂ is Proposition 4.11(iii) of I. Ben Yaacov and A. Chernikov, [*An independence theorem for NTP₂ theories*](https://arxiv.org/pdf/1207.0289v2#page=10), J. Symb. Log. 79 (2014).

**Their [Question 4.14(ii)](https://arxiv.org/pdf/1207.0289v2#page=11) has a positive answer.** Let $M$ be a model of a resilient theory in a language $L$. Its complete theory in any smaller language $L_0$ is resilient. This follows from the equivalence because NTP₂ passes to reducts. The formal proof here carries out this deduction in Lean.

[`Challenge.lean`](Challenge.lean) gives both statements and all their definitions beyond [Mathlib](https://github.com/leanprover-community/mathlib4). The command `lake comparator` compares these statements and definitions with the ones used in [`Solution.lean`](Solution.lean). See [how to check the proofs](../README.md#how-to-check-the-proofs).

## Statements

Let $(a_i)_{i\in\mathbb Z}$ and $(b_j)_{j\in\mathbb Z}$ be indiscernible sequences of tuples with $a_0=b_0$. Suppose that $(b_j)$ is indiscernible over all the entries of $a_i$ for $i\ne0$. A theory is **resilient** if, for every formula $\varphi(x,y)$ and every such pair of sequences in a model of the theory, consistency of the formulas $\varphi(x,a_i)$ implies consistency of the formulas $\varphi(x,b_j)$. Consistency means that each finite subset has a common solution.

| In the sources | In `Challenge.lean` |
|---|---|
| Indiscernibility over a set of parameters | `IsIndiscernibleSeq`, `entries` |
| Resilience, [Definition 4.8](https://arxiv.org/pdf/1207.0289v2#page=9) | `P0044.IsResilient` |
| The tree property of the second kind and its absence | `Formula.HasTreePropertyTwoIn`, `Theory.HasTreePropertyTwo`, `Theory.IsNTP2` |
| The equivalence in Chernikov's formalization, with both sequences indexed by $\mathbb Z$ | `P0044.resilient_iff_ntp2` |
| The answer to Question 4.14(ii) | `P0044.resilient_reduct` |

A map of languages sends symbols of $L_0$ to symbols of $L$ of the same kind and arity. The two structures on $M$ must interpret corresponding symbols alike. This includes the usual operation of forgetting symbols. When $T$ is complete, the $L_0$-theory of $M$ is determined by $T$. The Lean theorem allows an incomplete $T$ as well, and then the conclusion concerns the complete theory of each reduct separately. The theorem uses one sort. A preliminary expansion by symbols for definable relations is outside its scope.

## Proof

The two results are proved in [`Formalized/P0044.lean`](../Formalized/P0044.lean).

1. **Resilience implies NTP₂.** From a TP₂ array the proof takes arbitrarily long finite sequences of first entries of mutually indiscernible rows. The formulas at these entries have a common solution, but each divides over the other entries. A [limit of such sequences](../Formalized/P0046/RowPattern.lean) gives an indiscernible sequence indexed by $\mathbb Z$. The dividing at its zeroth term gives the second sequence, which extends to $\mathbb Z$. These sequences contradict resilience.
2. **NTP₂ implies resilience.** The proof uses the part of [Chernikov's Lean files](../Formalized/Vendor/NTP2Resilience) for this implication. [`Resilience.lean`](../Formalized/Common/Resilience.lean) relates the definitions. [`ResilienceTransfer.lean`](../Formalized/Common/ResilienceTransfer.lean) removes the size restriction by passing to a small language containing the formula and a small elementary submodel containing the tuples. Chernikov indexes the second sequence by $\mathbb N$. For a finite set of integer indices, a translation puts them all in $\mathbb N$, and indiscernibility transfers the existence of a common solution back.
3. **Passage to the reduct.** The complete $L$-theory of $M$ extends $T$ and is therefore NTP₂. If a model of the complete $L_0$-theory of $M$ had a TP₂ array, it would embed elementarily into the reduct of a sufficiently saturated elementary extension of $M$. Translating the formula along the language map would give TP₂ in the larger language. This is the [reduct lemma](../Formalized/Common/NTP2.lean). Applying the equivalence again gives resilience.

## Libraries and authorship

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers). [`Formalized/Vendor/NTP2Resilience`](../Formalized/Vendor/NTP2Resilience) contains 20 files adapted from [ntp2-resilience](https://github.com/archernikov/ntp2-resilience/tree/7b32e4c2c37f3692162cf235b9260c688c733550), with the [licence](../Formalized/Vendor/NTP2Resilience/LICENSE) and [notice](../Formalized/Vendor/NTP2Resilience/NOTICE). The headers record the changes. These projects use the Apache License 2.0.

AI agents wrote the Lean proof and these explanations for [Open problems in model theory](https://model-theory.github.io/). Chernikov's metadata also credit an AI agent for the Lean proofs in his project. No human expert has checked this entry. See [`formalization.yaml`](formalization.yaml) for the scope and the checks.
