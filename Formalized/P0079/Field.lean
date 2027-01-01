module

public import Mathlib.Data.ZMod.Basic

/-!
# P0079: the field with two elements

All vector spaces in this problem are spaces over the field `k` with two elements.
-/

@[expose] public section

namespace P0079

/-- The field with two elements. -/
abbrev k : Type := ZMod 2

end P0079
