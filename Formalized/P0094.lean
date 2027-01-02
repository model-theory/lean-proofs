module

public import Formalized.Common.StableSimple
public import Formalized.P0089.PACSchemes
public import Formalized.P0093

/-!
# P0094: a simple field that is not pseudo-algebraically closed

The simple fields conjecture says that every infinite field whose theory in the language of rings is
simple is pseudo-algebraically closed: every geometrically integral variety over the field has a
rational point. It is false. The stable field of

G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye, *A new stable field*,
arXiv:2612.31953v1 (2026), <https://arxiv.org/abs/2612.31953>

is a counterexample, because stable theories are simple. As in `Formalized.P0093`, the theorem is
derived from four theorems of algebraic geometry, which are its hypotheses.

That the field is not pseudo-algebraically closed follows from a theorem of J.-L. Duret: a stable
pseudo-algebraically closed field is separably closed. This theorem is not used here. Instead there
is a curve without rational points. The field `K` contains the field `k` of the algebraic numbers
and an element `t` such that `t - c` is not a square in `K` for any `c` in `k`, and all points of
the curve `y² = x⁵ - 1` over `K` have coordinates in `k`. So the curve `y² = (x² + t)⁵ - 1` has no
point over `K`.

## The notions in Lean

* `FirstOrder.Language.Theory.IsSimple`: no formula has the tree property.
* `P0089.IsPAC K`: every ideal of a polynomial ring over `K` that generates a prime ideal over the
  algebraic closure has a zero in `K`. By `P0089.isPAC_iff_forall_scheme` this is the same as the
  definition with geometrically integral, separated schemes of finite type over `K`.

## Main statements

* `P0094.exists_simple_field`, `P0094.answer`.
-/

@[expose] public section

namespace P0094

open P0096 FirstOrder

/-- There is a countable field of characteristic zero whose theory in the language of rings is
simple, even stable, and that is not pseudo-algebraically closed. -/
theorem exists_simple_field (h₁ : Additivity) (h₂ : GeometricLang)
    (h₃ : UniformPluricanonicalMaps) (h₄ : FiberedPowers) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsStable ∧ (Language.ring.completeTheory K).IsSimple ∧
        ¬ P0089.IsPAC K := by
  obtain ⟨K, _, _, _, hs, k, t, h⟩ := P0093.exists_field h₁ h₂ h₃ h₄
  exact ⟨K, inferInstance, inferInstance, inferInstance, hs, hs.isSimple, h.not_isPAC⟩

/-- **The answer to P0094 is no**: it is not true that every infinite field whose theory in the
language of rings is simple is pseudo-algebraically closed. -/
theorem answer (h₁ : Additivity) (h₂ : GeometricLang) (h₃ : UniformPluricanonicalMaps)
    (h₄ : FiberedPowers) : ¬ ∀ (K : Type) [Field K] [Infinite K],
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsSimple → P0089.IsPAC K := by
  intro hall
  obtain ⟨K, _, _, _, -, hs, hK⟩ := exists_simple_field h₁ h₂ h₃ h₄
  exact hK (hall K hs)

end P0094
