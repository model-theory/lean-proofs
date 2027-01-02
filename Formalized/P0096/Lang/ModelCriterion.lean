module

public import Formalized.P0096.Lang.SmoothAtlas
public import Formalized.P0096.GeneralType.Descend
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# The regularity and general type tests on a smooth proper integral model
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace P0096.RatioCriterion

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
  [X.Over (Spec (.of k))] {d : ℕ}

/-- A framed nonempty affine neighbourhood of a given point. -/
structure PointChart (k : Type) [Field k] (X : Scheme.{0}) [IsIntegral X]
    [X.Over (Spec (.of k))] (d : ℕ) (x : X) where
  U : X.Opens
  contains : x ∈ U
  affine : IsAffineOpen U
  [nonempty : Nonempty U]
  chart : Chart k X.functionField d
  ring_eq : chart.ring = (X.germToFunctionField U).hom.range
  basis : chart.ExactDifferentials

abbrev Atlas (k : Type) [Field k] (X : Scheme.{0}) [IsIntegral X]
    [X.Over (Spec (.of k))] (d : ℕ) := ∀ x : X, PointChart k X d x

variable [Smooth (X ↘ Spec (.of k))]

theorem exists_coordinates_model (k : Type) [Field k] [CharZero k]
    (X : Scheme.{0}) [IsIntegral X] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    ∃ d, Nonempty (Coordinates k X.functionField d) := by
  have : CharZero X.functionField := charZero_of_injective_algebraMap
    (algebraMap k X.functionField).injective
  have hfg : (⊤ : IntermediateField k X.functionField).FG :=
    IntermediateField.fg_top_iff.mpr inferInstance
  obtain ⟨d, _, _, h⟩ := exists_coord_of_fg le_top (fg_iff.mp hfg)
  obtain ⟨c, _, _⟩ := exists_coordinates h
  exact ⟨d, ⟨c⟩⟩

/-- No dimension, normality or chart-cover hypothesis is required. -/
theorem exists_atlas (c : Coordinates k X.functionField d) : Nonempty (Atlas k X d) := by
  classical
  have : CharZero X.functionField := charZero_of_injective_algebraMap
    (algebraMap k X.functionField).injective
  have : TauCeti.AlgebraicGeometry.IsRegular X :=
    TauCeti.AlgebraicGeometry.IsRegular.of_smooth (X ↘ Spec (.of k))
  have : SmoothOfRelativeDimension d (X ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq _ (by
      rw [topologicalKrullDim_eq_toNat_trdeg_functionField k,
        ← c.isTranscendenceBasis.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.toNat_natCast])
  suffices h : ∀ x : X, Nonempty (PointChart k X d x) from
    ⟨fun x ↦ Classical.choice (h x)⟩
  intro x
  obtain ⟨U, hx, hu, _, C, hC, hb⟩ := exists_chart_at c x
  exact ⟨⟨U, hx, hu, C, hC, hb⟩⟩

omit [Smooth (X ↘ Spec (.of k))] in
omit [CharZero k] in
theorem Atlas.hasCenters [UniversallyClosed (X ↘ Spec (.of k))] (A : Atlas k X d) :
    HasCenters (fun x ↦ (A x).chart) := by
  have : ∀ x : X, Nonempty (A x).U := fun x ↦ (A x).nonempty
  exact hasCenters_of_proper _ (fun x ↦ (A x).U)
    (fun x ↦ ⟨x, (A x).contains⟩) (fun x ↦ (A x).ring_eq)

omit [Smooth (X ↘ Spec (.of k))] in
/-- For any framed atlas on a proper model, one chart through each point
suffices to test the valuative regularity condition of P0096. -/
theorem regular_iff_on_model [IsProper (X ↘ Spec (.of k))]
    (c : Coordinates k X.functionField d) (A : Atlas k X d) (m : ℕ) (g : X.functionField) :
    c.IsRegular m g ↔ ∀ x : X,
      g / c.jacobian (A x).chart.frame.x ^ m ∈ (A x).chart.ring := by
  have : CharZero X.functionField := charZero_of_injective_algebraMap
    (algebraMap k X.functionField).injective
  exact regular_iff_charts _ c (Atlas.hasCenters A) m g

omit [Smooth (X ↘ Spec (.of k))] in
theorem generalType_iff_on_model [IsProper (X ↘ Spec (.of k))]
    (c : Coordinates k X.functionField d) (A : Atlas k X d)
    {Raw : Type} (atGen : Raw → X.functionField) (reg : ℕ → Raw → Prop)
    (R : Subfield X.functionField)
    (hratio : ∀ x, x ∈ R ↔ ∃ (m : ℕ) (s t : Raw), reg m s ∧ reg m t ∧
      atGen s ≠ 0 ∧ atGen t = x * atGen s)
    (b : X.functionField) (hb : b ≠ 0) (coeff : X → X.functionField)
    (hc : FrameCoeffs (fun x ↦ (A x).chart) c b coeff)
    (hreg : ∀ m f, (∃ s, reg m s ∧ atGen s = f) ↔
      ∀ x : X, coeff x ^ m * f ∈ (A x).chart.ring) :
    GeneralType k X.functionField ↔
      (∃ m, 0 < m ∧ ∃ s, reg m s ∧ atGen s ≠ 0) ∧
      Algebra.IsAlgebraic R X.functionField := by
  have : CharZero X.functionField := charZero_of_injective_algebraMap
    (algebraMap k X.functionField).injective
  exact generalType_iff_chart_ratios _ c (Atlas.hasCenters A) atGen reg R hratio b hb coeff
    hc hreg (IntermediateField.fg_top_iff.mpr inferInstance)

end P0096.RatioCriterion
