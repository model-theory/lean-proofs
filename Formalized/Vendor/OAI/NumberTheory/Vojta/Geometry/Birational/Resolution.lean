/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Vojta/Geometry/Birational/Resolution.lean.
Changed: added this attribution, adjusted local import paths.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Birational.Morphism
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Logarithmic.NormalCrossings

/-!
# Log resolutions
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X Y : Scheme.{0}}

/-- A projective birational resolution with simple normal crossings
(reduced) inverse image of the boundary. Here X is intended proper integral
and D a proper closed subset. `SNC` includes smoothness. -/
structure Resolves (π : X ⟶ Sp k) (D : Set X) (f : Y ⟶ X) : Prop where
  integral : IsIntegral Y
  projective : IsProjective (f ≫ π)
  birat : Birat f
  snc : SNC (f ≫ π) (f ⁻¹' D)

end OAI.NumberTheory.Vojta.Geometry
