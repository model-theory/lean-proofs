module

public import Formalized.P0096.FunctionField
public import Formalized.Vendor.ABC.Lib.Birational.Canonical

@[expose] public section

/-!
# Fixed-degree comparison of pluricanonical systems

Only the statement module of P0096 is needed. The argument uses the local
coordinates and change-of-basis formulas of `Lib.Birational.Canonical`.
-/

namespace P0096.AbcBridge

open FunctionField

variable {k K : Type} [Field k] [Field K] [Algebra k K] {d m : ℕ}

theorem isPrimeDivisor_iff (c : Coordinates k K d) {O : ValuationSubring K} :
    IsPrimeDivisor k d O ↔ FunctionField.IsDivisorial k O := by
  have hd : Algebra.trdeg k K = d := by
    simpa using c.isTranscendenceBasis.trdeg_eq_fintypeCard
  rw [FunctionField.isDivisorial_iff hd]
  constructor
  · intro h
    obtain ⟨n, w, rfl, hw⟩ := h.exists_residues
    have hO : O.IsOver k := h.algebraMap_mem
    exact ⟨hO, h.ne_top, w, hO.isGaussFamily_iff.mpr hw⟩
  · rintro ⟨hO, hne, w, hw⟩
    cases d with
    | zero =>
      have h := trdeg_eq_zero_iff.mp (show Algebra.trdeg k K = 0 by simpa using hd)
      exact (hne (top_le_iff.mp fun x _ ↦ hO.mem_of_isIntegral
        (h.isAlgebraic x).isIntegral)).elim
    | succ d => exact ⟨hO, hne, d, w, rfl, hO.isGaussFamily_iff.mp hw⟩

variable [CharZero k]

theorem jacobian_eq (c : Coordinates k K d) (u : Fin d → K) :
    c.jacobian u = jacobian (partials k c.x) u := by
  have ht : c.jacobian u = jacobian c.partialDeriv u :=
    (Matrix.det_transpose (Matrix.of fun i j ↦ c.partialDeriv i (u j))).symm
  rw [ht, c.isTranscendenceBasis.jacobian_chain_rule, jacobian_eq_one c.partialDeriv_apply, one_mul]

/-- Regularity can be read equivalently on the coefficients of the pluriforms. -/
theorem mem_pluriforms_iff (hfg : Algebra.EssFiniteType k K) (c : Coordinates k K d) {g : K} :
    g ∈ pluriforms k c.x m ↔ c.IsRegular m g := by
  constructor
  · intro hg O hO
    have hv := (isPrimeDivisor_iff c).mp hO
    obtain ⟨w, _, hw, _⟩ := hv.exists_isLocalCoordinates
      c.isTranscendenceBasis.trdeg_eq_fintypeCard
    refine ⟨_, hw.mem_formsAt_iff.mp (hg O hv), w, hw.mem, ?_⟩
    rw [jacobian_eq, mul_assoc, ← mul_pow,
      c.isTranscendenceBasis.jacobian_mul_jacobian_eq_one hw.basis, one_pow, mul_one]
  · intro hg O hO
    obtain ⟨a, ha, u, hu, rfl⟩ := hg O ((isPrimeDivisor_iff c).mpr hO)
    rw [jacobian_eq, c.isTranscendenceBasis.mul_jacobian_pow_mem_formsAt_iff]
    exact mem_formsAt_of_mem ha hu

/-- Both projects obtain exactly the same field of ratios in every degree. -/
theorem formField_eq (hfg : Algebra.EssFiniteType k K) (c : Coordinates k K d) (m : ℕ) :
    c.formField m = fieldOfRatios k (pluriforms k c.x m : Set K) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) (fieldOfRatios_le ?_)
  · rintro _ ⟨a, b, ha, hb, _, rfl⟩
    exact div_mem_fieldOfRatios ((mem_pluriforms_iff hfg c).mpr ha)
      ((mem_pluriforms_iff hfg c).mpr hb)
  · intro a ha b hb
    by_cases h : b = 0
    · simp [h]
    exact IntermediateField.subset_adjoin k _ ⟨a, b, (mem_pluriforms_iff hfg c).mp ha,
      (mem_pluriforms_iff hfg c).mp hb, h, rfl⟩

theorem big_iff_isAlgebraic (hfg : Algebra.EssFiniteType k K) (c : Coordinates k K d) (m : ℕ) :
    HasBigPluricanonicalSystem k K m ↔ Algebra.IsAlgebraic (c.formField m) K := by
  rw [formField_eq hfg]
  exact ⟨(·.isAlgebraic c.isTranscendenceBasis),
    HasBigPluricanonicalSystem.of_isAlgebraic hfg c.isTranscendenceBasis⟩

end P0096.AbcBridge
