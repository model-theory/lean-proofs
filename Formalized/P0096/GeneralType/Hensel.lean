module

public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# P0096: roots of polynomials over power series

Let `P` be a polynomial over the ring `k⟦X⟧` of power series over a field, and let `a` be an
approximate root: `P'(a)` has the order `n` and `P(a)` is divisible by `X ^ (2 * n + 1 + N)`. Then
`P` has a root `b` such that `b - a` is divisible by `X ^ (n + 1 + N)`. This is Hensel's lemma in
the form of Newton's method.

## Main statements

* `P0096.exists_fixedPoint`: the equation `y = A + X * S(y)` has a solution.
* `P0096.exists_root_near`: Hensel's lemma.
-/

@[expose] public section

namespace P0096

open PowerSeries

theorem eq_zero_of_forall_X_pow_dvd {k : Type*} [CommRing k] {f : k⟦X⟧} (h : ∀ m : ℕ, X ^ m ∣ f) :
    f = 0 := by
  ext m
  exact (X_pow_dvd_iff.1 (h (m + 1))) m (Nat.lt_succ_self m)

/-- The equation `y = A + X * S(y)` has a solution in the ring of power series. -/
theorem exists_fixedPoint {k : Type*} [CommRing k] (A : k⟦X⟧) (S : Polynomial k⟦X⟧) :
    ∃ y : k⟦X⟧, y = A + X * S.eval y := by
  let y : ℕ → k⟦X⟧ := fun m ↦ Nat.rec 0 (fun _ z ↦ A + X * S.eval z) m
  have hy : ∀ m, y (m + 1) = A + X * S.eval (y m) := fun _ ↦ rfl
  have h1 : ∀ m, X ^ m ∣ y (m + 1) - y m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h2 : y (m + 2) - y (m + 1) = X * (S.eval (y (m + 1)) - S.eval (y m)) := by
        rw [hy (m + 1), hy m]
        ring
      rw [h2, pow_succ']
      exact mul_dvd_mul_left X (ih.trans (Polynomial.sub_dvd_eval_sub _ _ S))
  have h2 : ∀ m j, X ^ m ∣ y (m + j) - y m := by
    intro m j
    induction j with
    | zero => simp
    | succ j ih =>
      have h3 : y (m + (j + 1)) - y m = (y (m + j + 1) - y (m + j)) + (y (m + j) - y m) := by
        rw [← add_assoc]
        ring
      rw [h3]
      exact dvd_add ((pow_dvd_pow X (Nat.le_add_right m j)).trans (h1 (m + j))) ih
  let z : k⟦X⟧ := PowerSeries.mk fun n ↦ coeff n (y (n + 1))
  have h3 : ∀ m, X ^ m ∣ z - y m := by
    intro m
    refine X_pow_dvd_iff.2 fun n hn ↦ ?_
    have h4 := X_pow_dvd_iff.1 (h2 (n + 1) (m - (n + 1))) n (Nat.lt_succ_self n)
    have h5 : n + 1 + (m - (n + 1)) = m := by omega
    rw [h5, map_sub] at h4
    rw [map_sub, coeff_mk, ← neg_sub, h4, neg_zero]
  refine ⟨z, sub_eq_zero.1 (eq_zero_of_forall_X_pow_dvd fun m ↦ ?_)⟩
  have h4 : z - (A + X * S.eval z) = (z - y (m + 1)) - X * (S.eval z - S.eval (y m)) := by
    rw [hy m]
    ring
  rw [h4]
  exact dvd_sub ((pow_dvd_pow X (Nat.le_succ m)).trans (h3 (m + 1)))
    (((h3 m).trans (Polynomial.sub_dvd_eval_sub _ _ S)).mul_left X)

/-- Hensel's lemma: an approximate root of a polynomial over the ring of power series can be
improved to a root. -/
theorem exists_root_near {k : Type*} [Field k] (P : Polynomial k⟦X⟧) (a ε : k⟦X⟧) (hε : IsUnit ε)
    (n N : ℕ) (h1 : P.derivative.eval a = X ^ n * ε) (h0 : X ^ (2 * n + 1 + N) ∣ P.eval a) :
    ∃ b : k⟦X⟧, P.eval b = 0 ∧ X ^ (n + 1 + N) ∣ b - a := by
  obtain ⟨p₀, hp₀⟩ := h0
  obtain ⟨ν, hν⟩ := hε.exists_right_inv
  -- the expansion of `P` at `a`
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial k⟦X⟧, ∀ z, P.eval (a + z) =
      P.eval a + P.derivative.eval a * z + z ^ 2 * Q.eval z := by
    let T := Polynomial.taylor a P
    have hT : ∀ z, P.eval (a + z) = T.eval z := fun z ↦ by
      rw [Polynomial.taylor_eval, add_comm]
    refine ⟨T.divX.divX, fun z ↦ ?_⟩
    have h2 : T.eval z = T.coeff 0 + z * (T.divX.coeff 0 + z * T.divX.divX.eval z) := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add T, ← Polynomial.divX_mul_X_add T.divX]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [hT, h2, Polynomial.coeff_divX, Polynomial.taylor_coeff_zero, zero_add,
      Polynomial.taylor_coeff_one]
    ring
  obtain ⟨y, hy⟩ := exists_fixedPoint (-(ν * p₀)) (-(Polynomial.C (ν * X ^ N) * Polynomial.X ^ 2 *
    Q.comp (Polynomial.C (X ^ (n + 1 + N)) * Polynomial.X)))
  refine ⟨a + X ^ (n + 1 + N) * y, ?_, by simp⟩
  have h2 : y = -(ν * p₀) - ν * X ^ (N + 1) * y ^ 2 * Q.eval (X ^ (n + 1 + N) * y) := by
    conv_lhs => rw [hy]
    simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_comp]
    ring
  have h3 : p₀ + ε * y + X ^ (N + 1) * y ^ 2 * Q.eval (X ^ (n + 1 + N) * y) = 0 := by
    have h4 : ε * y = ε * (-(ν * p₀) - ν * X ^ (N + 1) * y ^ 2 *
        Q.eval (X ^ (n + 1 + N) * y)) := congrArg _ h2
    rw [h4]
    linear_combination (-p₀ - X ^ (N + 1) * y ^ 2 * Q.eval (X ^ (n + 1 + N) * y)) * hν
  rw [hQ, hp₀, h1]
  have h4 : X ^ (2 * n + 1 + N) * p₀ + X ^ n * ε * (X ^ (n + 1 + N) * y) +
      (X ^ (n + 1 + N) * y) ^ 2 * Q.eval (X ^ (n + 1 + N) * y) =
      X ^ (2 * n + 1 + N) * (p₀ + ε * y + X ^ (N + 1) * y ^ 2 *
        Q.eval (X ^ (n + 1 + N) * y)) := by
    ring
  rw [h4, h3, mul_zero]

end P0096
