module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.LaurentSeries.IntegrallyClosed
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# The field of Laurent series as a henselian valued field

Let `k` be a field. The valuation ring of the `t`-adic valuation on `k((t))` is the ring of power
series `k[[t]]`. Here it is given as a valuation subring of Mathlib's `k⸨X⸩`
(`LaurentSeries.powerSeriesRing`). It is a henselian local ring, and its residue field is `k`
(`LaurentSeries.residueFieldEquiv`).
-/

@[expose] public section

open IsLocalRing
open scoped LaurentSeries PowerSeries

namespace LaurentSeries

variable (k : Type*) [Field k]

/-- The valuation ring `k[[t]]` of the `t`-adic valuation on the field `k((t))`. -/
noncomputable def powerSeriesRing : ValuationSubring k⸨X⸩ :=
  (Valued.v : Valuation k⸨X⸩ (WithZero (Multiplicative ℤ))).valuationSubring

variable {k}

/-- The elements of the valuation ring are the power series. -/
theorem mem_powerSeriesRing {f : k⸨X⸩} :
    f ∈ powerSeriesRing k ↔ ∃ p : k⟦X⟧, HahnSeries.ofPowerSeries ℤ k p = f :=
  LaurentSeries.val_le_one_iff_eq_coe k f

/-- The constants lie in the valuation ring. Here `F` is a subfield of `k`, or `k` itself. -/
theorem algebraMap_mem_powerSeriesRing {F : Type*} [Field F] [Algebra F k] (a : F) :
    algebraMap F k⸨X⸩ a ∈ powerSeriesRing k :=
  mem_powerSeriesRing.2
    ⟨algebraMap F k⟦X⟧ a, (IsScalarTower.algebraMap_apply F k⟦X⟧ k⸨X⸩ a).symm⟩

/-- The element `t⁻¹` does not lie in the valuation ring. -/
theorem single_neg_one_notMem_powerSeriesRing :
    HahnSeries.single (-1 : ℤ) (1 : k) ∉ powerSeriesRing k := by
  rw [mem_powerSeriesRing]
  rintro ⟨p, hp⟩
  have h := congrArg (fun f => HahnSeries.coeff f (-1)) hp
  simp [PowerSeries.coeff_coe] at h

variable (k)

/-- The isomorphism between the ring of power series and the valuation ring. -/
noncomputable def equivPowerSeriesRing : k⟦X⟧ ≃+* powerSeriesRing k :=
  RingEquiv.ofBijective
    ((HahnSeries.ofPowerSeries ℤ k).codRestrict (powerSeriesRing k)
      fun p => mem_powerSeriesRing.2 ⟨p, rfl⟩)
    ⟨fun _ _ h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h), fun f =>
      (mem_powerSeriesRing.1 f.2).imp fun _ h => Subtype.ext h⟩

/-- The field `k((t))` with the `t`-adic valuation is henselian. -/
instance henselianLocalRing_powerSeriesRing : HenselianLocalRing (powerSeriesRing k) :=
  (equivPowerSeriesRing k).henselianLocalRing

/-- The residue field of `k((t))` is `k`. -/
noncomputable def residueFieldEquiv : ResidueField (powerSeriesRing k) ≃+* k :=
  (ResidueField.mapEquiv (equivPowerSeriesRing k)).symm.trans PowerSeries.residueFieldOfPowerSeries

variable {k}

/-- If every element of `k` that is algebraic over the subfield `F` belongs to `F`, then the same
holds for `k((t))` in place of `k`. -/
theorem mem_range_algebraMap_of_isAlgebraic {F : Type*} [Field F] [Algebra F k]
    (h : ∀ x : k, IsAlgebraic F x → x ∈ Set.range (algebraMap F k)) (b : k⸨X⸩)
    (hb : IsAlgebraic F b) : b ∈ Set.range (algebraMap F k⸨X⸩) := by
  obtain ⟨a, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 (hb.tower_top k).isIntegral
  obtain ⟨c, rfl⟩ := h a ((isAlgebraic_algebraMap_iff (algebraMap k k⸨X⸩).injective).1 hb)
  exact ⟨c, IsScalarTower.algebraMap_apply F k k⸨X⸩ c⟩

/-- The element `t⁻¹` of `k((t))` is transcendental over every subfield of `k`. -/
theorem transcendental_single_neg_one (F : Type*) [Field F] [Algebra F k] :
    Transcendental F (HahnSeries.single (-1 : ℤ) (1 : k)) := fun h => by
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 (h.tower_top k).isIntegral
  exact single_neg_one_notMem_powerSeriesRing (ha ▸ algebraMap_mem_powerSeriesRing a)

end LaurentSeries
