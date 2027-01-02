/-
Copyright 2026 Anthropic, PBC
Distributed under the Apache License, Version 2.0. See Formalized/Vendor/ABC/LICENSE.

Source: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Definable/Correspond/Attr.lean
Changed for Lean and mathlib 4.37.0. Added module declarations, updated imports and
recorded the setup from the original project. See Formalized/Vendor/ABC/NOTICE.
-/
module

public import Mathlib

@[expose] public section

set_option maxSynthPendingDepth 3

/-!
# The attribute of the tactic `corresponds`

This file registers the attribute that labels the rules of the tactic `corresponds` of
`Lib.Definable.Correspond.Basic`. Given two families of numbers that satisfy the same integer
polynomial equations of bounded size, that tactic proves by recursion on an expression that its
values in the two families are the same fraction (`SameFraction`), or by recursion on a formula that
it holds in one family if and only if it holds in the other (`Agree`). The attribute has a file of
its own because an attribute cannot be used in the file that registers it.
-/

meta section

/-- A rule that derives a correspondence or an agreement from those of the parts. -/
register_label_attr corresponds
