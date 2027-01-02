/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Vojta/Geometry/JetCounting/LongJets.lean.
Changed: added this attribution, adjusted local import paths.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.JetCounting.UniformConcentration
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.JetCounting.SimplexConcentration
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.JetCounting.DimensionEstimate

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

public theorem long_jets' : LongJets' := of_concentration concentration

public theorem long_jets : LongJets := long_jets'.weaken

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
