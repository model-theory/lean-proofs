/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Transcendence/Geo/Log/VB.lean.
Changed: added this attribution, adjusted local import paths.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
public import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.QC.Defs
import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.QC.Finite
import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-! # The bundle of relative differentials for a strict smooth morphism -/

public section

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry CategoryTheory Topology Filter

variable {S : LogSch} (A : LogFam S)

lemma freeAt_of_strict {x : A.X}
    (h : ∀ᶠ y in 𝓝 x, (A.π.log.stalk y).IsStrict)
    (sm : A.π.hom.SmoothAt x) :
    A.diff.omega.FreeAt x (Fin (A.π.hom.rdim x)) := by
  obtain ⟨z,r,c⟩ := sm.exists_chart_raw
  refine ModSh.freeAt_iff_basis.mpr
    ⟨fun i y => (A.diff.stalk y).dx (z i y), ?_, ?_⟩
  · intro i
    exact A.diff.map_dx.regAt (A.X.regAt_𝒪.mpr (r i))
  · filter_upwards [c.eventually z r, h] with y c h
    exact ⟨A.strictBasis h c, A.strictBasis_apply h c⟩

lemma vb_of_strict (h : A.π.IsStrict) (sm : Smooth A.π.hom) : A.diff.omega.VB :=
  fun _ => (A.freeAt_of_strict (Eventually.of_forall h) (A.π.hom.smoothAt _)).vbAt

end OAI.NumberTheory.Transcendence.LogFam
