module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Data.Matrix.Mul

/-!
# Evaluations of bimodules in rings

Let `P` and `Q` be division rings and `N` a `(P, Q)`-bimodule; the right action of `Q` is written as
a left action of `Qᵐᵒᵖ`. An evaluation of `N` in a ring `R` consists of ring homomorphisms from `P`
and `Q` to `R` and an additive map from `N` to `R` that respects both actions. The image of a matrix
over `N` is a matrix over `R`. A square matrix over `N` is *hollow* if it factors through a smaller
size, `d = A * B + C * D` with `A` over `P`, `B` and `C` over `N` and `D` over `Q`. A hollow matrix
is singular under every evaluation in a division ring.
-/

@[expose] public section

namespace P0038

open MulOpposite

/-- An evaluation of the `(P, Q)`-bimodule `N` in the ring `R`. -/
structure Evaluation (P Q N R : Type*) [DivisionRing P] [DivisionRing Q] [AddCommGroup N]
    [Module P N] [Module Qᵐᵒᵖ N] [Ring R] where
  /-- the homomorphism on the ring that acts from the left -/
  left : P →+* R
  /-- the homomorphism on the ring that acts from the right -/
  right : Q →+* R
  /-- the symbol map -/
  symb : N →+ R
  symb_smul : ∀ (p : P) (n : N), symb (p • n) = left p * symb n
  symb_op_smul : ∀ (q : Q) (n : N), symb (op q • n) = symb n * right q

/-- A square matrix `d` over the `(P, Q)`-bimodule `N` is hollow if it is of the form
`A * B + C * D` with `A` over `P`, `B` and `C` over `N`, and `D` over `Q`, where the sum of the two
inner sizes is smaller than the size of `d`. -/
def IsHollow (P Q : Type*) {N : Type*} [DivisionRing P] [DivisionRing Q] [AddCommGroup N]
    [Module P N] [Module Qᵐᵒᵖ N] {n : ℕ} (d : Matrix (Fin n) (Fin n) N) : Prop :=
  ∃ (r s : ℕ) (A : Matrix (Fin n) (Fin r) P) (B : Matrix (Fin r) (Fin n) N)
    (C : Matrix (Fin n) (Fin s) N) (D : Matrix (Fin s) (Fin n) Q),
    r + s < n ∧ ∀ i j, d i j = ∑ k, A i k • B k j + ∑ l, op (D l j) • C i l

end P0038
