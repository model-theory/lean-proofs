/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Transcendence/Geo/Smooth/Defs.lean.
Changed: added this attribution, adjusted local import paths.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.Scheme.Stalk
public import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.Smooth.RingDefs

/-! # Local coordinate systems and smoothness

AG foundation; predicates at a point. Based on fp + formal smoothness
and fp + formal étaleness; globally prefer `AlgebraicGeometry.Smooth`
and `AlgebraicGeometry.Etale`.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {ι : Type*}

/-- Locally of finite presentation at a point. -/
def FPAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ LocallyOfFinitePresentation (U.ι ≫ f)

/-- Smooth at a point. -/
structure SmoothAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallySmooth

/-- Étale at a point. -/
structure EtaleAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallyEtale

/-- Smoothness with a (possibly partial) relative coordinate system. -/
structure Coord (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalCoord z

/-- Smoothness with a full relative coordinate system. -/
structure Chart (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalChart z

/-- Relative dimension (used at smooth points). -/
def rdim (f : X ⟶ S) (x : X) : ℕ :=
  (f.mapOs x).rdim

end AlgebraicGeometry.Scheme.Hom
