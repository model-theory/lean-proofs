module

public import Formalized.P0096.Additivity.ArcAdditivity
public import Formalized.P0096.Bridge
public import Formalized.P0096.Lang.GeometricLang
public import Formalized.P0096.Pluricanonical.AbcFibered
public import Formalized.P0096.Pluricanonical.AbcUniform

/-!
# The geometric results used to construct the fields in P0082, P0093, P0094 and P0096

The four inputs of `deepFacts` are theorems in the function-field formulation of
`Formalized.P0096.FunctionField`. The proofs of additivity and geometric Lang use the geometry
library of `openai/math`. For the uniform pluricanonical bound and fibered powers, the files in
`Pluricanonical` use the birational geometry library of `lsernau/abc-lean`.
See `Formalized/Vendor/OAI/NOTICE` and `Formalized/Vendor/ABC/NOTICE` for attribution.
-/

@[expose] public section

namespace P0096

/-- All four geometric facts for the model-theoretic constructions. -/
theorem geometricFacts : DeepFacts :=
  deepFacts ArcCover.additivity RatioCriterion.geometricLang
    AbcBridge.uniformPluricanonicalMaps AbcBridge.fiberedPowers

end P0096
