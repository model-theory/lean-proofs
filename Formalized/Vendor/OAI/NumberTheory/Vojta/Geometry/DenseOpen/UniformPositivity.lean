/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Vojta/Geometry/DenseOpen/UniformPositivity.lean.
Changed: added this attribution, adjusted local import paths.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.DenseOpen.Positivity
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.DenseOpen.GeometricTransfer
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Translation
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.IndependentReductions
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.SymbolExtraction
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcCriterion
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Arc.EffectivityTheorem
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Arc.DeterminantBound
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.JetCounting.LongJets
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.WittTransition.ImplicitCoordinates
import Formalized.Vendor.OAI.NumberTheory.ABC.Zero.Main

/-!
# Uniform positivity on a dense open

Combines Witt transfer, the arc criterion, and the tensor certificate.
-/

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen

public theorem denseOpen : DenseOpenTheorem :=
  denseOpen_step chartGeneratorThm
    (WittTransfer.transfer WittTransfer.reductionPrinciple WittTransfer.Jets.claim
      (WittTransfer.certTheorem Jacobian.Count.long_jets' Jacobian.implicitWittTransition OAI.NumberTheory.ABC.Zero.projection))
    (arc (Arc.arc InvariantTheory.tensorPrinciple Arc.HeightFiltration.cheapDeterminant))

end OAI.NumberTheory.Vojta.Geometry.DenseOpen
