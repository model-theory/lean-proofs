module

public import Formalized.P0096.Lang.ModelCriterion

/-!
# A point-wise test in the actual stalks

The local rings are taken inside the function field, matching the type
of the coefficient of a line bundle in `openai/math`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace P0096.RatioCriterion

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  [X.Over (Spec (.of k))] {d : ℕ}

/-- The image of the local ring at a point in the function field. -/
abbrev stalkRing (X : Scheme.{0}) [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

theorem PointChart.le_stalk {x : X} (A : PointChart k X d x) :
    A.chart.ring ≤ stalkRing X x := by
  have : Nonempty A.U := A.nonempty
  rw [A.ring_eq]
  rintro _ ⟨s, rfl⟩
  exact ⟨_, X.algebraMap_germ_eq_germToFunctionField A.contains s⟩

theorem exists_stalk_le [UniversallyClosed (X ↘ Spec (.of k))]
    (V : ValuationSubring X.functionField)
    (hk : ∀ a : k, algebraMap k X.functionField a ∈ V) :
    ∃ x : X, stalkRing X x ≤ V.toSubring := by
  obtain ⟨x, hx⟩ := exists_center V hk
  refine ⟨x, ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨U, hu, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨x, hu⟩⟩
  rw [X.algebraMap_germ_eq_germToFunctionField hu]
  exact hx U hu s

variable [CharZero k] [IsProper (X ↘ Spec (.of k))]
  (c : Coordinates k X.functionField d) (A : Atlas k X d)

theorem regular_iff_stalk (m : ℕ) (g : X.functionField) :
    c.IsRegular m g ↔ ∀ x : X,
      g / c.jacobian (A x).chart.frame.x ^ m ∈ stalkRing X x := by
  have : CharZero X.functionField := charZero_of_injective_algebraMap
    (algebraMap k X.functionField).injective
  constructor
  · intro h x
    exact (A x).le_stalk ((regular_iff_on_model c A m g).mp h x)
  · intro h V hV
    obtain ⟨x, hx⟩ := exists_stalk_le V hV.algebraMap_mem
    let u := (A x).chart.frame
    exact ⟨_, hx (h x), u.x, fun i ↦ hx ((A x).le_stalk (u.regular i)),
      (div_mul_cancel₀ _ (pow_ne_zero _ (u.jac_ne_zero c))).symm⟩

/-- The unit factor may vary from stalk to stalk. Only the generic
trivialization `b` needs to be the same at all points. -/
def StalkCoeffs (c : Coordinates k X.functionField d) (A : Atlas k X d)
    (b : X.functionField) (coeff : X → X.functionField) : Prop :=
  ∀ x, ∃ u ∈ stalkRing X x, u ≠ (0 : X.functionField) ∧ u⁻¹ ∈ stalkRing X x ∧
    coeff x = u * (b / c.jacobian (A x).chart.frame.x)

theorem regular_iff_stalk_coeff {b : X.functionField} {coeff : X → X.functionField}
    (hc : StalkCoeffs c A b coeff) (m : ℕ) (f : X.functionField) :
    (∀ x, coeff x ^ m * f ∈ stalkRing X x) ↔ c.IsRegular m (f * b ^ m) := by
  rw [regular_iff_stalk c A]
  apply forall_congr'
  intro x
  obtain ⟨u, hu, hu0, hi, heq⟩ := hc x
  rw [heq, mul_pow, mul_assoc, mul_unit_pow_mem_iff _ hu hu0 hi, div_pow, mul_comm _ f,
    ← mul_div_assoc]

theorem generalType_iff_stalk_ratios
    {Raw : Type} (atGen : Raw → X.functionField) (reg : ℕ → Raw → Prop)
    (R : Subfield X.functionField)
    (hratio : ∀ x, x ∈ R ↔ ∃ (m : ℕ) (s t : Raw), reg m s ∧ reg m t ∧
      atGen s ≠ 0 ∧ atGen t = x * atGen s)
    (b : X.functionField) (hb : b ≠ 0) (coeff : X → X.functionField)
    (hc : StalkCoeffs c A b coeff)
    (hreg : ∀ m f, (∃ s, reg m s ∧ atGen s = f) ↔
      ∀ x, coeff x ^ m * f ∈ stalkRing X x) :
    GeneralType k X.functionField ↔
      (∃ m, 0 < m ∧ ∃ s, reg m s ∧ atGen s ≠ 0) ∧
      Algebra.IsAlgebraic R X.functionField := by
  have : CharZero X.functionField := charZero_of_injective_algebraMap
    (algebraMap k X.functionField).injective
  exact generalType_iff_raw c atGen reg R hratio b hb
    (fun m f ↦ (hreg m f).trans (regular_iff_stalk_coeff c A hc m f))
    (IntermediateField.fg_top_iff.mpr inferInstance)

end P0096.RatioCriterion
