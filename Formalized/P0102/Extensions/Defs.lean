module

public import Formalized.P0102.V4.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Lifting in rank 2

The statement `P0102.HasPlaneLift` connects two parts of the proof that every globally valued field
has an algebraically closed extension with small defects. It says that a plane over a countable
algebraically closed globally valued field contains a vector over the field of rational functions
whose height is as small as possible, for a suitable height on this field.

* It is a theorem (`P0102.hasPlaneLift` in `Formalized.P0102.PlaneLift.Main`). The proof uses the
  representation of heights as integrals over absolute values, which is a theorem as well
  (`P0102.hasRepr` in `Formalized.P0102.Places.Main`).
* It implies the statement on extensions with small defects (`Formalized.P0102.Extensions.Chain`).
  The files of this folder up to `Chain` have it as a hypothesis, so that they do not depend on its
  proof.
-/

@[expose] public section

universe w

namespace P0102

open scoped Matrix

/-- Let `P` be the plane that is spanned by the linearly independent vectors `u` and `w` over the
countable algebraically closed globally valued field `K`, and let `lam` be a lower bound for the
heights of the nonzero vectors in `P`. Then the height of `K` extends to the field `K(X)` of
rational functions in such a way that the height of the vector `w + X u` is at most
`h(u ∧ w) - lam + (1 / 2 + log 2) ρ`. -/
def HasPlaneLift : Prop :=
  ∀ {e : ℝ} {K : Type w} [Field K] [Countable K] [IsAlgClosed K] (H : GVFHeight e K) {m : ℕ}
    (u w : Fin m → K), LinearIndependent K ![u, w] →
    ∀ lam : ℝ, (∀ a b : K, (a, b) ≠ 0 → lam ≤ H.height (a • u + b • w)) →
      ∃ H' : GVFHeight e (RatFunc K),
        (∀ {n : ℕ} (x : Fin n → K), H'.toFun (algebraMap K (RatFunc K) ∘ x) = H.toFun x) ∧
        H'.height (fun i => algebraMap K (RatFunc K) (w i) +
            RatFunc.X * algebraMap K (RatFunc K) (u i)) ≤
          H.plucker (Matrix.of ![u, w])ᵀ - lam + (1 / 2 + Real.log 2) * H.rho

end P0102
