module

public import Formalized.P0096.Lang.LangResolution
public import Formalized.P0096.Lang.InternalProjective
public import Formalized.P0096.Lang.ProjectiveLang
public import Formalized.Vendor.OAI.NumberTheory.Vojta.KrullDimension

/-! # The empty-boundary geometric exceptional set -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry

namespace P0096.RatioCriterion

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  [X.Over (Spec (.of k))]

/-- The single point at which the conclusion of geometric Lang is used. -/
theorem generalType_of_notMem_badUnion
    {Y : Scheme.{0}} [IsIntegral Y] [Y.Over (Spec (.of k))]
    (i : Y ⟶ X) [hi : i.IsOver (Spec (.of k))] [IsClosedImmersion i]
    (hdim : 0 < topologicalKrullDim Y)
    {x : X} (hx : x ∈ Set.range i)
    (hnot : x ∉ badUnion (X ↘ Spec (.of k)) ∅) :
    GeneralType k Y.functionField := by
  have h : LogGeneral (i ≫ X ↘ Spec (.of k)) (i ⁻¹' ∅) := by
    by_contra he
    have := (OAI.NumberTheory.Vojta.nontrivial_iff_topologicalKrullDim_pos Y).mpr hdim
    exact hnot (.inr ⟨Y, inferInstance, inferInstance, i, inferInstance,
      by rw [Set.preimage_empty]; exact Set.empty_ne_univ, he, hx⟩)
  rw [hi.comp_over, Set.preimage_empty] at h
  obtain ⟨V, f, hr, hb⟩ := h
  exact (generalType_iff_resolution hr).mpr hb

end P0096.RatioCriterion
