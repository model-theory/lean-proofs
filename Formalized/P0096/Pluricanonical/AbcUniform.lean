module

public import Formalized.P0096.Pluricanonical.UniformTransfer
public import Formalized.P0096.Pluricanonical.AbcRatio
public import Formalized.Vendor.ABC.Lib.Birational.Effective.Theorem

@[expose] public section

/-! # Uniform pluricanonical maps from effective bigness -/

namespace P0096.AbcBridge

/-- The factorial of the Ackermann bound is a common positive degree. -/
theorem uniformPluricanonicalMaps : P0096.UniformPluricanonicalMaps :=
  uniform_of_ratios (fun d ↦ ack 6 (d + 3))
    (fun hfg c m ↦ formField_eq hfg c m)
    (fun hlog hdim ↦ FunctionField.IsOfLogGeneralType.exists_hasBigPluricanonicalSystem hlog hdim)

end P0096.AbcBridge
