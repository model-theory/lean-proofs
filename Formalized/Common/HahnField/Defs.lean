module

public import Formalized.Common.Forking
public import Mathlib.RingTheory.HahnSeries.Summable
public import TauCeti.ModelTheory.Algebra.ValuedField.Language
public import TauCeti.RingTheory.HahnSeries.Valuation
import Formalized.Common.NTP2
import Formalized.Common.ValuedFieldEmbedding

/-!
# The valued field of Hahn series and its theory

Let `Γ` be an ordered abelian group, and let `F` be a field. The field `F⟦Γ⟧` of Hahn series
consists of the formal sums `∑ a γ * t ^ γ` with coefficients `a γ` in `F` and exponents `γ` in `Γ`
whose support `{γ | a γ ≠ 0}` is a well-ordered subset of `Γ`. The least element of the support of a
series is its value.

* `HahnField.hahnSeriesRing Γ F`: the valuation ring of `F⟦Γ⟧`. It consists of the series without
  negative exponents (`HahnField.mem_hahnSeriesRing_iff`).
* `HahnField.hahnSeriesTheory Γ F`: the theory of the valued field `F⟦Γ⟧`. The relation of the
  language of valued fields compares the values (`HahnField.relMap_valDvd_hahnSeries_iff`).
* `HahnField.isNTP2_hahnSeries_of_hahnSeriesTheory`: if the theory of the valued field `F⟦Γ⟧` is
  NTP₂, then the theory of the field `F⟦Γ⟧`, in the language of rings, is NTP₂.
* `HahnField.hahnRing F` and `HahnField.hahnTheory F`: the valuation ring and the theory for
  `Γ = ℚ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language TauCeti
open scoped HahnSeries

universe u v

namespace HahnField

/-! ### Exponents in an arbitrary ordered abelian group -/

section HahnSeries

variable (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (F : Type u) [Field F]

/-- The valuation ring of the field `F⟦Γ⟧` of Hahn series: the series without negative
exponents. -/
noncomputable abbrev hahnSeriesRing : ValuationSubring F⟦Γ⟧ :=
  (HahnSeries.valuation Γ F).valuationSubring

/-- The theory of the valued field `F⟦Γ⟧` of Hahn series, in the language of valued fields. For the
meaning of the relation of this language see `HahnField.relMap_valDvd_hahnSeries_iff`. -/
noncomputable def hahnSeriesTheory : valLang.Theory :=
  letI := (hahnSeriesRing Γ F).valStructure
  valLang.completeTheory F⟦Γ⟧

variable {Γ F}

/-- The valuation ring of `F⟦Γ⟧` consists of the series without negative exponents. -/
theorem mem_hahnSeriesRing_iff {x : F⟦Γ⟧} : x ∈ hahnSeriesRing Γ F ↔ ∀ g ∈ x.support, 0 ≤ g := by
  have h := HahnSeries.valuation_le_exp_neg_iff (x := x) 0
  rw [neg_zero, WithZero.exp_zero, HahnSeries.le_orderTop_iff_forall] at h
  rw [Valuation.mem_valuationSubring_iff, h]
  refine forall_congr' fun g => ?_
  rw [HahnSeries.mem_support, WithTop.coe_lt_coe, ← not_lt]
  exact not_imp_not.symm.trans (by rw [Ne])

/-- In the valued field `F⟦Γ⟧` the relation of the language of valued fields compares the values: it
holds for `x` and `y` if and only if the least exponent of `x` is at most the least exponent of `y`.
The least exponent of the series `0` is `⊤`. -/
theorem relMap_valDvd_hahnSeries_iff {x y : F⟦Γ⟧} :
    letI := (hahnSeriesRing Γ F).valStructure
    Structure.RelMap (L := valLang) valDvd ![x, y] ↔ x.orderTop ≤ y.orderTop := by
  rw [ValuationSubring.valStructure_relMap_valDvd_iff_exists,
    ← HahnSeries.valuation_le_valuation_iff (Γ := Γ) (R := F),
    ← (Valuation.isEquiv_valuation_valuationSubring (HahnSeries.valuation Γ F)).symm y x,
    ValuationSubring.valuation_le_iff]
  simp

/-- **From the valued field to the field.** If the theory of the valued field `F⟦Γ⟧` is NTP₂, then
the theory of the field `F⟦Γ⟧`, in the language of rings, is NTP₂. -/
theorem isNTP2_hahnSeries_of_hahnSeriesTheory [Ring.CompatibleRing F⟦Γ⟧]
    (h : (hahnSeriesTheory Γ F).IsNTP2) : (Language.ring.completeTheory F⟦Γ⟧).IsNTP2 := by
  let := (hahnSeriesRing Γ F).valStructure
  have := (hahnSeriesRing Γ F).isExpansionOn_valStructure
  exact Theory.IsNTP2.completeTheory_of_isExpansionOn (LHom.sumInl : Language.ring →ᴸ valLang) h

variable (Γ F)

/-- If `Γ` is not zero, then the valuation ring of `F⟦Γ⟧` is not the whole field. -/
theorem exists_notMem_hahnSeriesRing [Nontrivial Γ] : ∃ x, x ∉ hahnSeriesRing Γ F := by
  obtain ⟨g, hg⟩ := exists_lt (0 : Γ)
  refine ⟨HahnSeries.single g 1, ?_⟩
  rw [Valuation.mem_valuationSubring_iff, HahnSeries.valuation_single _ one_ne_zero]
  simpa using hg

end HahnSeries

/-! ### Rational exponents -/

/-- The valuation ring of the Hahn field `F⟦ℚ⟧`: the series without negative exponents. -/
noncomputable abbrev hahnRing (F : Type u) [Field F] : ValuationSubring F⟦ℚ⟧ :=
  hahnSeriesRing ℚ F

/-- The theory of the valued field `F⟦ℚ⟧`, in the language of valued fields. For the meaning of the
relation of this language see `HahnField.relMap_valDvd_iff`. -/
noncomputable abbrev hahnTheory (F : Type u) [Field F] : valLang.Theory :=
  hahnSeriesTheory ℚ F

/-- The valuation ring of `F⟦ℚ⟧` consists of the series without negative exponents. -/
theorem mem_hahnRing_iff {F : Type u} [Field F] {x : F⟦ℚ⟧} :
    x ∈ hahnRing F ↔ ∀ g ∈ x.support, 0 ≤ g :=
  mem_hahnSeriesRing_iff

/-- In the valued field `F⟦ℚ⟧` the relation of the language of valued fields compares the values: it
holds for `x` and `y` if and only if the least exponent of `x` is at most the least exponent of `y`.
The least exponent of the series `0` is `⊤`. -/
theorem relMap_valDvd_iff {F : Type u} [Field F] {x y : F⟦ℚ⟧} :
    letI := (hahnRing F).valStructure
    Structure.RelMap (L := valLang) valDvd ![x, y] ↔ x.orderTop ≤ y.orderTop :=
  relMap_valDvd_hahnSeries_iff

/-- The valuation ring of `F⟦ℚ⟧` is not the whole field. -/
theorem exists_notMem_hahnRing (F : Type*) [Field F] : ∃ x, x ∉ hahnRing F :=
  exists_notMem_hahnSeriesRing ℚ F

end HahnField
