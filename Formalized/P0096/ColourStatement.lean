module

public import Mathlib.SetTheory.Cardinal.Basic

/-!
# P0096: the combinatorial lemma, as a statement

Lemma 7.1 of the paper on P0096: some relations between `n` indices are not determined by data
that depend on fewer indices, if these data have at most `ν` values. It replaces the theorem of
Erdős and Rado in the proof that the field is `n`-dependent. The lemma is pure combinatorics and
does not depend on any other part of the proof.

**This file contains only the statement.**
-/

@[expose] public section

namespace P0096

open Cardinal

/-- Lemma 7.1 of the paper. For every infinite cardinal `ν` and every `n ≥ 1` there are sets
`I 0, …, I (n-1)` and a set `R` of `n`-tuples with the following property. If `h l` is a map
with at most `ν` values that depends on all entries of a tuple except the `l`-th, then there are
`i ∈ R` and `j ∉ R` with `h l i = h l j` for all `l`. -/
def ColourStatement : Prop :=
  ∀ (ν : Cardinal.{0}), ℵ₀ ≤ ν → ∀ n : ℕ, 1 ≤ n →
    ∃ (I : Fin n → Type) (R : Set (∀ l, I l)),
      ∀ (C : Fin n → Type), (∀ l, #(C l) ≤ ν) →
        ∀ h : ∀ l, (∀ r : {r : Fin n // r ≠ l}, I r) → C l,
          ∃ i ∈ R, ∃ j ∉ R, ∀ l, h l (fun r ↦ i r) = h l (fun r ↦ j r)

end P0096
