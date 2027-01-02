/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Vojta/Geometry/Logarithmic/DeterminantLine.lean.
Changed: added this attribution, adjusted local import paths.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.ModSh.Exterior
public import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-! # Determinant line -/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}}

/-- A line bundle representing the top exterior power, for a vector bundle
of constant rank. (Arbitrary if the hypothesis isn't met.) -/
def detLine (M : ModSh X.𝒪) : X.Line :=
  Classical.epsilon fun L => ∀ n, M.VBOfRank n →
    Nonempty ((M.exterior n).Equiv L.toMod)

end OAI.NumberTheory.Transcendence.ModSh
