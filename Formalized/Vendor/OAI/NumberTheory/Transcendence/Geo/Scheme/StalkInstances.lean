/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Transcendence/Geo/Scheme/StalkInstances.lean.
Changed: added this attribution, adjusted local import paths.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.Scheme.Stalk
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.FunctionField

/-! # Stalk instances -/

public section

namespace AlgebraicGeometry.Scheme

universe u
variable {X : Scheme.{u}}

instance (x : X) [IsLocallyNoetherian X] : IsNoetherianRing (X.Os x) :=
  inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))

instance (x : X) [IsReduced X] : _root_.IsReduced (X.Os x) :=
  inferInstanceAs (_root_.IsReduced (X.presheaf.stalk x))

instance (x : X) [IsIntegral X] : IsDomain (X.Os x) :=
  inferInstanceAs (IsDomain (X.presheaf.stalk x))

end AlgebraicGeometry.Scheme
