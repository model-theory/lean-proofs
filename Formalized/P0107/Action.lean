module

public import Formalized.P0107.Flip
public import Formalized.Vendor.VaughtTransfer.DiagramTypes

/-! Binary relations for a torsor of finite flips and its marked edges. -/

@[expose] public section

set_option maxHeartbeats 2000000

open Transfer Transfer.Normal Transfer.Relational
open scoped symmDiff
namespace P0107

/-- Binary symbols for each displacement and one further symbol for the marking. -/
inductive Rel : ℕ → Type
  | edge (g : Flip) : Rel 2
  | mark : Rel 2

/-- An interpretation of these symbols on ℕ. -/
abbrev Board := Table Rel ℕ

/-- The ordered pair has displacement `g`. -/
def move (M : Board) (g : Flip) (x y : ℕ) : Prop := M 2 (.edge g) ![x,y]

/-- The marking predicate holds on an ordered pair. -/
def bit (M : Board) (x y : ℕ) : Prop := M 2 .mark ![x,y]

/-- Torsor axioms and the rule for translating the marks by a finite displacement. -/
structure Valid (M : Board) : Prop where
  total : ∀ (g : Flip) (x : ℕ), ∃ y, move M g x y
  reach : ∀ x y, ∃ g, move M g x y
  zero : ∀ g x y, move M g x y → (g = ∅ ↔ x = y)
  triangle : ∀ g h x y z, move M g x y → move M h x z → move M (g ∆ h) y z
  shift : ∀ g h x y z w, move M g x y → move M h x z → move M g z w →
    (bit M z w ↔ if idx.symm g ∈ h then ¬ bit M x y else bit M x y)

end P0107
