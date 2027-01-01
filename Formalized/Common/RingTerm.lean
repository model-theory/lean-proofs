module

public import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# Powers of terms in the language of rings

Mathlib has sums, products and negatives of terms in the language of rings. Here are the powers.
-/

@[expose] public section

namespace FirstOrder.Ring

open Language

/-- The term `t ^ n` in the language of rings. -/
def termPow {α : Type*} (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | n + 1 => termPow t n * t

@[simp]
theorem realize_termPow {α R : Type*} [CommRing R] [CompatibleRing R] (t : Language.ring.Term α)
    (n : ℕ) (v : α → R) : (termPow t n).realize v = t.realize v ^ n := by
  induction n with
  | zero => simp [termPow]
  | succ n ih => simp [termPow, ih, pow_succ]

end FirstOrder.Ring
