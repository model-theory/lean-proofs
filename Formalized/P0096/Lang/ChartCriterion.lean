module

public import Formalized.P0096.Lang.HeightOne

/-!
# The criterion using normal affine charts

An atlas consists of normal affine charts in the function field, with
coordinates on each chart and with centers for the prime divisors. No
assumption relating regularity of sections to valuation rings is needed.
-/

@[expose] public section

namespace P0096.RatioCriterion

variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ}

structure Chart (k K : Type) [Field k] [Field K] [Algebra k K] (d : ℕ) where
  ring : Subring K
  [algebra : Algebra k ring]
  [tower : IsScalarTower k ring K]
  [fraction : IsFractionRing ring K]
  [finiteType : Algebra.FiniteType k ring]
  [normal : IsIntegrallyClosed ring]
  frame : Frame k ring d


variable {I : Type} (C : I → Chart k K d)

/-- Valuative covering condition. For a proper model, apply the valuative
criterion to the generic point and choose a chart containing the center. -/
def HasCenters : Prop :=
  ∀ V : ValuationSubring K, IsPrimeDivisor k d V → ∃ i, (C i).ring ≤ V.toSubring

variable [CharZero K] (c : Coordinates k K d)

theorem regular_iff_charts (hC : HasCenters C) (m : ℕ) (g : K) :
    c.IsRegular m g ↔ ∀ i, g / c.jacobian (C i).frame.x ^ m ∈ (C i).ring := by
  constructor
  · intro hg i
    let A := C i
    let := A.algebra
    let := A.tower
    let := A.fraction
    let := A.finiteType
    let := A.normal
    exact A.frame.regular_on_chart c hg
  · intro h V hV
    obtain ⟨i, hi⟩ := hC V hV
    exact (C i).frame.at_center c hi (h i)

omit [CharZero K] in
/-- Changing a local trivialization by a unit preserves regularity. -/
theorem mul_unit_pow_mem_iff (A : Subring K) {u : K}
    (hu : u ∈ A) (hu0 : u ≠ 0) (hi : u⁻¹ ∈ A) (m : ℕ) (z : K) :
    u ^ m * z ∈ A ↔ z ∈ A := by
  refine ⟨fun h ↦ ?_, A.mul_mem (A.pow_mem hu _)⟩
  have hm := A.mul_mem (A.pow_mem hi m) h
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, one_mul] at hm

/-- The coefficient of a rational frame of the canonical line in a chart
is determined up to a unit by the Jacobian of the chart coordinates. -/
def FrameCoeffs (C : I → Chart k K d) (c : Coordinates k K d) (b : K)
    (coeff : I → K) : Prop :=
  ∀ i, ∃ u ∈ (C i).ring, u ≠ (0 : K) ∧ u⁻¹ ∈ (C i).ring ∧
    coeff i = u * (b / c.jacobian (C i).frame.x)

theorem regular_iff_coeff (hC : HasCenters C) {b : K} {coeff : I → K}
    (hc : FrameCoeffs C c b coeff) (m : ℕ) (f : K) :
    (∀ i, coeff i ^ m * f ∈ (C i).ring) ↔ c.IsRegular m (f * b ^ m) := by
  rw [regular_iff_charts C c hC]
  apply forall_congr'
  intro i
  obtain ⟨u, hu, hu0, hi, heq⟩ := hc i
  rw [heq, mul_pow, mul_assoc, mul_unit_pow_mem_iff _ hu hu0 hi, div_pow, mul_comm _ f,
    ← mul_div_assoc]

/-- Local normal affine chart version of the exact criterion for general
type used by the three field problems. The data of raw sections and of the
ratio field can be instantiated independently of their Lean implementation. -/
theorem generalType_iff_chart_ratios (hC : HasCenters C)
    {Raw : Type} (atGen : Raw → K) (reg : ℕ → Raw → Prop)
    (R : Subfield K)
    (hratio : ∀ x, x ∈ R ↔ ∃ (m : ℕ) (s t : Raw), reg m s ∧ reg m t ∧
      atGen s ≠ 0 ∧ atGen t = x * atGen s)
    (b : K) (hb : b ≠ 0) (coeff : I → K)
    (hc : FrameCoeffs C c b coeff)
    (hreg : ∀ m f, (∃ s, reg m s ∧ atGen s = f) ↔
      ∀ i, coeff i ^ m * f ∈ (C i).ring)
    (hfg : (⊤ : IntermediateField k K).FG) :
    GeneralType k K ↔ (∃ m, 0 < m ∧ ∃ s, reg m s ∧ atGen s ≠ 0) ∧
      Algebra.IsAlgebraic R K :=
  generalType_iff_raw c atGen reg R hratio b hb
    (fun m f ↦ (hreg m f).trans (regular_iff_coeff C c hC hc m f)) hfg

end P0096.RatioCriterion
