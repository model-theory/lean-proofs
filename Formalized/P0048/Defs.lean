module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# P0048: pseudo real closed fields and bounded fields, definitions

* `P0048.IsNonsingularZero I x`: the point `x` is a nonsingular point of the affine variety of the
  ideal `I`.
* `P0048.IsPRC K`: the field `K` is *pseudo real closed* (PRC): every absolutely irreducible variety
  over `K` that has a nonsingular rational point in every real closure of `K` has a `K`-rational
  point.
* `P0048.IsBounded K`: the field `K` has only finitely many Galois extensions of degree `m`, for
  every `m`.

This is the characterization of PRC fields in Theorem 1.2 of A. Prestel, *Pseudo real closed
fields*, in: Set theory and model theory, Lecture Notes in Mathematics 872, 1981. Prestel defines
them as the fields that are existentially closed in every regular extension to which all their
orders extend. A field without orders is PRC if and only if it is pseudo-algebraically closed.
-/

@[expose] public section

open MvPolynomial

universe u

namespace P0048

/-- Let `I` be an ideal of `K[X₁, …, Xₙ]`, and let `R` be an extension of `K`. The point `x ∈ Rⁿ` is
a *nonsingular zero* of `I` if it is a zero and if the rank of the Jacobian matrix of `I` at `x` is
`n - d`, where `d` is the dimension of the variety of `I`. The rows of the Jacobian matrix are the
vectors `(∂f/∂X₁ (x), …, ∂f/∂Xₙ (x))`, for `f ∈ I`, and `d` is the Krull dimension of
`K[X₁, …, Xₙ] / I`. -/
def IsNonsingularZero {K R : Type*} [Field K] [Field R] [Algebra K R] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (x : Fin n → R) : Prop :=
  (∀ f ∈ I, aeval x f = 0) ∧
    (Module.finrank R (Submodule.span R
      {v : Fin n → R | ∃ f ∈ I, v = fun i => aeval x (pderiv i f)}) : WithBot ℕ∞) +
        ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = n

/-- A field `K` is *pseudo real closed* if every absolutely irreducible variety over `K` that has a
nonsingular rational point in every real closure of `K` has a `K`-rational point.

It is enough to consider affine varieties. They are given by the ideals `I` of a polynomial ring
over `K` that generate a prime ideal over the algebraic closure of `K`. The real closures of `K`
with respect to its orders are the real closed fields that are algebraic over `K`. If `K` has no
order, then the condition on the real closures is empty, and the definition says that `K` is
pseudo-algebraically closed. -/
def IsPRC (K : Type u) [Field K] : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
    (I.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).IsPrime →
      (∀ (R : Type u) [Field R] [Algebra K R], IsRealClosed R → Algebra.IsAlgebraic K R →
        ∃ x : Fin n → R, IsNonsingularZero I x) →
      ∃ x : Fin n → K, ∀ f ∈ I, eval x f = 0

/-- A field `K` is *bounded* if it has only finitely many Galois extensions of degree `m` (inside a
fixed algebraic closure), for every natural number `m`. -/
def IsBounded (K : Type u) [Field K] : Prop :=
  ∀ m : ℕ, {E : IntermediateField K (AlgebraicClosure K) |
    FiniteDimensional K E ∧ IsGalois K E ∧ Module.finrank K E = m}.Finite

end P0048
