module

public import Formalized.P0093.Field
public import Formalized.P0093.Theory
public import Formalized.P0096.Geometry
public import Mathlib.Algebra.CharZero.Infinite

/-!
# P0093: a stable field that is not separably closed

The stable fields conjecture says that every infinite field whose theory in the language of rings is
stable is separably closed. It is false: there is a countable stable field of characteristic zero
with infinitely many quadratic extensions. See Theorems 1.1 and 2.7, Corollary 4.8 and
Remark 4.9 of

G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye, *A new stable field*,
arXiv:2612.31953v1 (2026), <https://arxiv.org/abs/2612.31953>.

The four geometric inputs are proved in Lean. `Formalized.P0096.Geometry` combines the
additivity theorem, geometric Lang, a uniform bound for pluricanonical maps and the fibered
power theorem in `P0096.geometricFacts`.

## The field

The field is the one of [CFT], the paper that is cited above. Call a variety over a field
admissible if it has no dominant rational map to a variety of general type of positive dimension.
One begins with the field of the algebraic numbers, and adds again and again generic points of all
admissible varieties over the field that has been reached. The field `K` is the union. In the proof
for P0096 there is a construction that begins with a larger field, which codes a hypergraph. The
field `K` is the special case without vertices and edges, and the proof uses the theorems of P0096
on ultrapowers and on admissible extensions.

## The proof

* `Model`: the field, and the properties of its ultrapowers.
* `Stable`, `Theory`: the theory of `K` is stable. This proof is different from the one of [CFT].
  A half-graph for a formula gives, in an ultrapower, two subfields that are linearly disjoint over
  `K`, and an automorphism that exchanges them and changes the truth value of the formula.
* `Field`, `Witness`: points and square roots in `K`, and what follows from them.

The same field answers the questions P0082 and P0094.

## Main statements

* `P0093.exists_field`: the field with all properties that are used.
* `P0093.exists_stable_field`: the countable version of [CFT, Theorem 1.1].
* `P0093.answer`: the answer to the question is no.
-/

@[expose] public section

namespace P0093

open P0096 FirstOrder

/-- There is a countable field of characteristic zero whose theory in the language of rings is
stable and that satisfies the conditions in `P0093.Witness`. -/
theorem exists_field : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsStable ∧ ∃ (k : Subfield K) (t : K), Witness k t := by
  obtain ⟨Ω, _, _, _, _, k₀, _, M, hE, h⟩ :=
    exists_model (generalTypeFacts geometricFacts)
  let _ := Ring.compatibleRingOfRing M.K
  obtain ⟨t, ht⟩ := exists_witness h hE
  exact ⟨M.K, inferInstance, inferInstance, inferInstance, isStable h hE, _, t, ht⟩

/-- **Theorems 1.1 and 2.7 of [CFT].** There is a countable field of characteristic zero whose
theory in the language of rings is stable and that has infinitely many quadratic extensions.
See also Corollary 4.8 and Remark 4.9. In particular, the field is not separably closed. -/
theorem exists_stable_field :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsStable ∧ ¬ IsSepClosed K ∧
        {E : IntermediateField K (AlgebraicClosure K) | Module.finrank K E = 2}.Infinite := by
  obtain ⟨K, _, _, _, hs, k, t, h⟩ := exists_field
  exact ⟨K, inferInstance, inferInstance, inferInstance, hs, h.not_isSepClosed,
    h.infinite_quadratic⟩

/-- **The answer to P0093 is no**: it is not true that every infinite field whose theory in the
language of rings is stable is separably closed. -/
theorem answer : ¬ ∀ (K : Type) [Field K] [Infinite K],
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsStable → IsSepClosed K := by
  intro hall
  obtain ⟨K, _, _, _, hs, hK, -⟩ := exists_stable_field
  exact hK (hall K hs)

end P0093
