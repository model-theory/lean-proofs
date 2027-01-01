module

public import Formalized.P0086.Tame.Splitting
public import PaperLib.RingTheory.Henselization.Valuation
public import TauCeti.RingTheory.Henselization.ValuedField

/-!
# P0086: tame valued fields are the defectless ones

We show that a valued field `(K, V)` is tame if and only if it is henselian and defectless, and, in
residue characteristic `p > 0`, the value group is `p`-divisible and the residue field is perfect
(`ValuationSubring.isTame_iff`). In this form tameness can be used, and it can be transferred to
other fields.

We also show that the henselization of a valued field is an immediate extension
(`ValuationSubring.isImmediate_henselization`), so algebraically maximal fields are henselian.
-/

@[expose] public section

open IsLocalRing Module

universe u

namespace ValuationSubring

section Tower

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M] {V : ValuationSubring K} {W : ValuationSubring L}
  {X : ValuationSubring M}

/-- A field between `K` and an immediate extension of `K` is an immediate extension of `K`. -/
theorem IsImmediate.of_tower (h : V.IsImmediate X) (hW : X.comap (algebraMap L M) = W) :
    V.IsImmediate W where
  comap_eq := by rw [← hW, comap_comap, ← IsScalarTower.algebraMap_eq, h.comap_eq]
  exists_valuation_eq y := by
    obtain ⟨x, hx⟩ := h.exists_valuation_eq (algebraMap L M y)
    refine ⟨x, ?_⟩
    rwa [IsScalarTower.algebraMap_apply K L M, valuation_algebraMap_eq_iff hW] at hx
  exists_valuation_sub_lt_one y hy := by
    rw [← hW, mem_comap] at hy
    obtain ⟨x, hx⟩ := h.exists_valuation_sub_lt_one _ hy
    refine ⟨x, ?_⟩
    rwa [IsScalarTower.algebraMap_apply K L M, ← map_sub, ← map_one X.valuation,
      ← map_one (algebraMap L M), valuation_algebraMap_lt_iff hW, map_one] at hx

/-- An immediate extension of an immediate extension is immediate. -/
theorem IsImmediate.trans (h : V.IsImmediate W) (h' : W.IsImmediate X) : V.IsImmediate X where
  comap_eq := by
    rw [IsScalarTower.algebraMap_eq K L M, ← comap_comap, h'.comap_eq, h.comap_eq]
  exists_valuation_eq z := by
    obtain ⟨y, hy⟩ := h'.exists_valuation_eq z
    obtain ⟨x, hx⟩ := h.exists_valuation_eq y
    refine ⟨x, ?_⟩
    rw [IsScalarTower.algebraMap_apply K L M, ← hy, valuation_algebraMap_eq_iff h'.comap_eq, hx]
  exists_valuation_sub_lt_one z hz := by
    obtain ⟨y, hy⟩ := h'.exists_valuation_sub_lt_one z hz
    have hyW : y ∈ W := by
      rw [← h'.comap_eq, mem_comap]
      have h1 := X.toSubring.sub_mem hz ((X.valuation_le_one_iff _).1 hy.le)
      rwa [sub_sub_cancel] at h1
    obtain ⟨x, hx⟩ := h.exists_valuation_sub_lt_one y hyW
    refine ⟨x, ?_⟩
    have h2 : z - algebraMap K M x =
        (z - algebraMap L M y) + algebraMap L M (y - algebraMap K L x) := by
      rw [map_sub, ← IsScalarTower.algebraMap_apply]
      ring
    rw [h2]
    refine Valuation.map_add_lt _ hy ?_
    rwa [← map_one X.valuation, ← map_one (algebraMap L M), valuation_algebraMap_lt_iff h'.comap_eq,
      map_one]

end Tower

/-- Every nonzero element of an immediate extension has the leading term of an element of the
ground field. -/
theorem IsImmediate.exists_valuation_sub_lt {K L : Type*} [Field K] [Field L] [Algebra K L]
    {V : ValuationSubring K} {W : ValuationSubring L} (h : V.IsImmediate W) {y : L} (hy : y ≠ 0) :
    ∃ x : K, W.valuation (y - algebraMap K L x) < W.valuation y := by
  obtain ⟨a, ha⟩ := h.exists_valuation_eq y
  have hvy : W.valuation y ≠ 0 := W.valuation.ne_zero_iff.2 hy
  have ha0 : algebraMap K L a ≠ 0 := by
    rw [← W.valuation.ne_zero_iff, ha]
    exact hvy
  obtain ⟨b, hb⟩ := h.exists_valuation_sub_lt_one (y / algebraMap K L a) (by
    rw [← W.valuation_le_one_iff, map_div₀, ha, div_self hvy])
  refine ⟨a * b, ?_⟩
  rw [show y - algebraMap K L (a * b) =
    algebraMap K L a * (y / algebraMap K L a - algebraMap K L b) by
      rw [map_mul]
      field_simp, map_mul, ha]
  exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hvy) hb

/-- The henselization inside the separable closure is an immediate extension. -/
theorem isImmediate_henselizationSubring {K : Type u} [Field K] (V : ValuationSubring K) :
    V.IsImmediate V.henselizationSubring where
  comap_eq := V.comap_henselizationSubring
  exists_valuation_eq := V.exists_valuation_algebraMap_eq_henselizationSubring
  exists_valuation_sub_lt_one y hy := by
    obtain ⟨r, hr⟩ := V.residueField_henselizationSubring_bijective.2 (residue _ ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := residue_surjective r
    refine ⟨x, ?_⟩
    exact (residue_eq_residue_iff _ _).1 hr.symm

/-- **The henselization is an immediate extension.** -/
theorem isImmediate_henselization {K : Type u} [Field K] (V : ValuationSubring K) :
    V.IsImmediate V.henselization := by
  let f := henselizationLift (algebraMap K V.henselizationField) V.comap_henselizationSubring
  let _ : Algebra V.HenselizationField V.henselizationField := f.toAlgebra
  have : IsScalarTower K V.HenselizationField V.henselizationField :=
    IsScalarTower.of_algebraMap_eq fun x => (henselizationLift_algebraMap _ _ x).symm
  exact (isImmediate_henselizationSubring V).of_tower (comap_henselizationLift _ _)

/-- Algebraically maximal valued fields are henselian. -/
theorem IsAlgebraicallyMaximal.henselianLocalRing {K : Type u} [Field K] {V : ValuationSubring K}
    (h : V.IsAlgebraicallyMaximal) : HenselianLocalRing V := by
  rw [← henselizationField_eq_bot_iff, eq_bot_iff]
  intro x hx
  have h1 : Function.Surjective (algebraMap K V.henselizationField) :=
    h _ V.henselizationSubring (isImmediate_henselizationSubring V)
  obtain ⟨a, ha⟩ := h1 ⟨x, hx⟩
  exact IntermediateField.mem_bot.2 ⟨a, congrArg Subtype.val ha⟩

/-- A henselian and defectless field has no proper immediate algebraic extension. -/
theorem IsDefectless.isAlgebraicallyMaximal {K : Type u} [Field K] {V : ValuationSubring K}
    [HenselianLocalRing V] (h : V.IsDefectless) : V.IsAlgebraicallyMaximal := by
  intro L _ _ _ W hW y
  let E := IntermediateField.adjoin K {y}
  have : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  have h1 := (V.isDefectless_iff_henselianDefect_eq_one.1 h) E
  have h2 : V.IsImmediate (V.algebraicExtension E) := by
    have h3 : W.comap (algebraMap E L) = V.algebraicExtension E :=
      (V.eq_algebraicExtension_iff).2
        (by rw [comap_comap, ← IsScalarTower.algebraMap_eq K E L]; exact hW.comap_eq)
    rw [← h3]
    exact hW.of_tower (L := E) rfl
  have h3 := finrank_eq_henselianDefect_mul (V.comap_algebraicExtension (L := E))
  obtain ⟨he, hf⟩ := (isImmediate_iff V.comap_algebraicExtension).1 h2
  rw [h1, he, hf, mul_one, mul_one] at h3
  have h4 : E = ⊥ := IntermediateField.finrank_eq_one_iff.1 h3
  have h5 : y ∈ E := IntermediateField.mem_adjoin_simple_self K y
  rw [h4] at h5
  exact IntermediateField.mem_bot.1 h5

/-- **Tame valued fields.** A valued field is tame if and only if it is henselian and defectless,
and, in residue characteristic `p > 0`, its value group is `p`-divisible and its residue field is
perfect. -/
theorem isTame_iff {K : Type u} [Field K] {V : ValuationSubring K} :
    V.IsTame ↔ HenselianLocalRing V ∧ V.IsDefectless ∧ V.IsPerfectDivisible := by
  constructor
  · intro h
    have h1 : V.IsPerfectDivisible := fun p hp hc =>
      ⟨h.exists_pow_eq p hp hc, h.perfectField p hp hc⟩
    obtain ⟨p, hp⟩ := CharP.exists (ResidueField V)
    rcases CharP.char_is_prime_or_zero (ResidueField V) p with hp' | rfl
    · have h2 := h.isAlgebraicallyMaximal p hp' hp
      have h3 := h2.henselianLocalRing
      exact ⟨h3, h2.isDefectless h1, h1⟩
    · have := CharP.charP_to_charZero (ResidueField V)
      have h3 := h.henselianLocalRing this
      refine ⟨h3, V.isDefectless_iff_henselianDefect_eq_one.2 fun L _ _ _ => ?_, h1⟩
      exact henselianDefect_eq_one_of_charZero _
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun _ => h1, fun _ _ _ => h2.isAlgebraicallyMaximal, fun p hp hc => (h3 p hp hc).1,
      fun p hp hc => (h3 p hp hc).2⟩

end ValuationSubring
