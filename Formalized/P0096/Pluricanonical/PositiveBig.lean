module

public import Formalized.P0096.Pluricanonical.AbcRatio
public import Formalized.P0096.Bridge

@[expose] public section

/-!
# Positive-degree criterion for general type

This comparison uses the ratio field and the positive-degree hypothesis
directly. No tensor comparison or degree-zero argument is required.
-/

namespace P0096.AbcBridge

open FunctionField

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {m : ℕ}

/-- A big pluricanonical system in positive degree gives general type. -/
theorem generalType_of_pos_big (hm : 0 < m) (h : HasBigPluricanonicalSystem k K m) :
    GeneralType k K := by
  have : CharZero K := Algebra.charZero_of_charZero k K
  obtain ⟨d, t, ht⟩ := exists_isTranscendenceBasis_fin h.fg
  let c : Coordinates k K d := ⟨t, ht, partials k t, ht.1.partials_apply⟩
  exact generalType_iff_algebraic.mpr ⟨IntermediateField.fg_top_iff.mpr h.fg, d, c, m, hm,
    (big_iff_isAlgebraic h.fg c m).mp h⟩

/-- The positive-degree version can be used in either direction. -/
theorem generalType_iff_exists_pos_big :
    GeneralType k K ↔ ∃ m, 0 < m ∧ HasBigPluricanonicalSystem k K m := by
  have : CharZero K := Algebra.charZero_of_charZero k K
  constructor
  · intro h
    obtain ⟨fg, _, c, m, hm, ha⟩ := generalType_iff_algebraic.mp h
    exact ⟨m, hm, (big_iff_isAlgebraic (IntermediateField.fg_top_iff.mp fg) c m).mpr ha⟩
  · rintro ⟨_, hm, h⟩
    exact generalType_of_pos_big hm h

end P0096.AbcBridge
