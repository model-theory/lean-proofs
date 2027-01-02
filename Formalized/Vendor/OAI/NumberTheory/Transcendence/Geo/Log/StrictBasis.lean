/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Transcendence/Geo/Log/StrictBasis.lean.
Changed: added this attribution, adjusted local import paths.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.Log.Kaehler
public import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.Smooth.RingDefs
import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion

/-! # Bases of relative differentials from coordinates -/

public section
noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Diff Module

namespace RingHom.FormalChart

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
variable {f : A →+* B} {ι : Type*} {z : ι → B}

/-- Basis for ordinary relative differentials. -/
def ordBasis (h : f.FormalChart z) (φ : P.Hom Q f) : Basis ι B (rel φ).ordinary.Omega :=
  letI := f.toAlgebra
  ((show (algebraMap A B).FormalChart z from h).basis).map (ordEquiv (A := A) φ)

lemma ordBasis_apply (h : f.FormalChart z) (φ : P.Hom Q f) (i) :
    h.ordBasis φ i = (rel φ).ordinary.dx (z i) := by
  let := f.toAlgebra
  unfold ordBasis
  rw [Basis.map_apply, basis_apply, ordEquiv_D]

/-- Basis for strict relative differentials. -/
def relBasis (h : f.FormalChart z) {φ : P.Hom Q f} (s : φ.IsStrict) :
    Basis ι B (rel φ).Omega :=
  letI := f.toAlgebra
  ((show (algebraMap A B).FormalChart z from h).basis).map (relEquiv (A := A) s)

lemma relBasis_apply (h : f.FormalChart z) {φ : P.Hom Q f} (s : φ.IsStrict) (i) :
    h.relBasis s i = (rel φ).dx (z i) := by
  let := f.toAlgebra
  unfold relBasis
  rw [Basis.map_apply, basis_apply, relEquiv_D]

end RingHom.FormalChart
