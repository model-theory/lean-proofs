/-
Copyright 2026 Anthropic, PBC
Distributed under the Apache License, Version 2.0. See Formalized/Vendor/ABC/LICENSE.

Source: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Definitions/Size/Tower.lean
Changed for Lean and mathlib 4.37.0. Added module declarations, updated imports and
recorded the setup from the original project. See Formalized/Vendor/ABC/NOTICE.
-/
module

public import Mathlib

@[expose] public section

set_option maxSynthPendingDepth 3

/-!
# Towers of twos

Some explicit constants are iterated exponentials. `Growth.tower k x` is a tower of `k` twos with
`x` on top. Faster growth is measured by Mathlib's Ackermann function `ack`.
-/

namespace Growth

/-- The tower `2 ^ 2 ^ ⋯ ^ 2 ^ x` with `k` twos: `tower 0 x = x` and
`tower (k + 1) x = 2 ^ tower k x`. For example, `tower 2 x = 2 ^ 2 ^ x`. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ tower k x

end Growth
