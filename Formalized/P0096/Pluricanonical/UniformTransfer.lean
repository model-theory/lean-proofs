module

public import Formalized.P0096.Pluricanonical.UniformLog
public import Formalized.P0096.FunctionField

@[expose] public section

/-!
# Transfer of a dimension-dependent bound

The two input statements are a comparison of the fields of ratios and
effective bigness for logarithmic forms with empty boundary. In particular
no comparison of tensor presentations is needed in this step.
-/

namespace P0096.AbcBridge

open FunctionField

/-- It is enough to identify the fields of ratios in every degree. -/
theorem uniform_of_ratios (B : ℕ → ℕ)
    (ratio : ∀ {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
      {d : ℕ}, Algebra.EssFiniteType k K → ∀ (c : Coordinates k K d) (m : ℕ),
        c.formField m = fieldOfRatios k (pluriforms k c.x m : Set K))
    (bound : ∀ {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
      {d : ℕ}, IsOfLogGeneralType k K → Algebra.trdeg k K ≤ d →
        ∃ m ≤ B d, HasBigPluricanonicalSystem k K m) :
    P0096.UniformPluricanonicalMaps := by
  intro d
  refine ⟨Nat.factorial (B d), Nat.factorial_pos _, ?_⟩
  intro k K _ _ _ _ _ c hG
  obtain ⟨hfg, n, z, l, _, htop⟩ := hG
  have fg := IntermediateField.fg_top_iff.mp hfg
  have hlog : IsOfLogGeneralType k K := by
    refine ⟨l, HasBigPluricanonicalSystem.of_isAlgebraic fg z.isTranscendenceBasis ?_⟩
    rw [← ratio fg z l, htop]
    exact ⟨fun x ↦ isAlgebraic_algebraMap (⟨x, IntermediateField.mem_top⟩ :
      (⊤ : IntermediateField k K))⟩
  have hdim : Algebra.trdeg k K ≤ d := by
    simpa using c.isTranscendenceBasis.lift_cardinalMk_eq_trdeg.symm.le
  obtain ⟨m, hm, hbig⟩ := bound hlog hdim
  rw [ratio fg c]
  exact (big_factorial hm hbig).isAlgebraic c.isTranscendenceBasis

end P0096.AbcBridge
