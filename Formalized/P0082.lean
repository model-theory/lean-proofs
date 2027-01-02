module

public import Formalized.Common.DividingLines
public import Formalized.P0093

/-!
# P0082: a NIP field that is not separably closed, real closed or henselian

A conjecture that is attributed to S. Shelah says that every infinite field whose theory in the
language of rings is NIP is separably closed or real closed, or has a nontrivial henselian
valuation. It is false. The stable field of

G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye, *A new stable field*,
arXiv:2612.31953v1 (2026), <https://arxiv.org/abs/2612.31953>

is a counterexample, because stable theories are NIP. As in `Formalized.P0093`, the theorem is
derived from four theorems of algebraic geometry, which are its hypotheses.

Let `K` be this field. It contains the field `k` of the algebraic numbers, so `-1` is a square in
`K`, and `K` is not real closed. Every point of the curve `y² = x⁵ - 1` over `K` has coordinates
in `k`. By Hensel's lemma, a nontrivial henselian valuation of `K` would give points of this curve
with other coordinates.

## The notions in Lean

* `FirstOrder.Language.Theory.IsNIP`: no formula has the independence property.
* A valuation of `K` is given by its valuation ring `O`, an element of `ValuationSubring K`. It is
  trivial if `O = ⊤`, that is, `O = K`, and henselian if `HenselianLocalRing O`, that is, if
  Hensel's lemma holds in `O`. The valuation ring need not be definable.

## Main statements

* `P0082.exists_nip_field`, `P0082.answer`.
-/

@[expose] public section

namespace P0082

open P0096 FirstOrder

/-- There is a countable field of characteristic zero whose theory in the language of rings is NIP,
even stable, and that is neither separably closed nor real closed and has no nontrivial henselian
valuation ring. -/
theorem exists_nip_field (h₁ : Additivity) (h₂ : GeometricLang)
    (h₃ : UniformPluricanonicalMaps) (h₄ : FiberedPowers) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsStable ∧ (Language.ring.completeTheory K).IsNIP ∧
        ¬ IsSepClosed K ∧ ¬ IsRealClosed K ∧
        ∀ O : ValuationSubring K, HenselianLocalRing O → O = ⊤ := by
  obtain ⟨K, _, _, _, hs, k, t, h⟩ := P0093.exists_field h₁ h₂ h₃ h₄
  exact ⟨K, inferInstance, inferInstance, inferInstance, hs, hs.isNIP, h.not_isSepClosed,
    h.not_isRealClosed, fun O _ ↦ h.eq_top_of_henselian O⟩

/-- **The answer to P0082 is no**: it is not true that every infinite field whose theory in the
language of rings is NIP is separably closed or real closed or has a nontrivial henselian valuation
ring. -/
theorem answer (h₁ : Additivity) (h₂ : GeometricLang) (h₃ : UniformPluricanonicalMaps)
    (h₄ : FiberedPowers) : ¬ ∀ (K : Type) [Field K] [Infinite K],
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsNIP → IsSepClosed K ∨ IsRealClosed K ∨
        ∃ O : ValuationSubring K, O ≠ ⊤ ∧ HenselianLocalRing O := by
  intro hall
  obtain ⟨K, _, _, _, -, hs, h1, h2, h3⟩ := exists_nip_field h₁ h₂ h₃ h₄
  rcases hall K hs with h | h | ⟨O, hO, h⟩
  · exact h1 h
  · exact h2 h
  · exact hO (h3 O h)

end P0082
