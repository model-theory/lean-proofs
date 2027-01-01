module

public import Formalized.P0089.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.Algebra.Polynomial.Bivariate.Basic

/-!
# P0089: a plane curve over a pseudo-algebraically closed field

Let `k` be a pseudo-algebraically closed field, let `g ∈ k[Z]` be a separable polynomial of degree
`d > 0` that has no zero in `k`, and let `c ∈ k`. We show that there are `a, b ∈ k` with
`c g(a) g(b) = b` and `c g(a) g'(b) ≠ 1` (`P0089.exists_simple_zero`). The second condition says
that `b` is a simple zero of the polynomial `c g(a) g(Z) - Z`.

For `c = 0` we take `a = b = 0`. Let `c ≠ 0`, and let `q = g - Z g'` (`P0089.slope`). If
`c g(a) g(b) = b`, then `c g(a) g'(b) ≠ 1` is equivalent to `q(b) ≠ 0`. So we look for `a` in the
form `a = 1 / (q(b) u)`. Then the pair `(b, u)` has to be a zero of the polynomial

`h(Z, U) = Z (q(Z) U) ^ d - c g(Z) g*(q(Z) U)`

(`P0089.curve`), where `g*(W) = W ^ d g(1 / W)` is the reversed polynomial of `g`.

* The polynomial `h` is irreducible over every field that contains a zero `α` of `g`
  (`P0089.irreducible_curve`). This is Eisenstein's criterion for the prime `Z - α`, where `h` is
  regarded as a polynomial in `U` whose coefficients are polynomials in `Z`. So `h` generates a
  prime ideal over the algebraic closure of `k`, and hence it has a zero `(b, u)` in `k`.
* Every zero `(b, u)` of `h` in `k` satisfies `q(b) u ≠ 0`, because `c`, `g(b)` and the leading
  coefficient `g*(0)` of `g` are not zero. So `a = 1 / (q(b) u)` and `b` are as required.

The paper on P0089 uses the curve `c g(Y) g(Z) = Z` and a third variable, which excludes the points
with `g'(Y) = 0`. The curve here is birational to that one, with the coordinates `Z` and
`U = 1 / (Y q(Z))`.
-/

@[expose] public section

open Polynomial
open scoped Polynomial.Bivariate

namespace P0089

section Curve

variable {k : Type*} [Field k] (g : k[X]) (c : k)

/-- The polynomial `q = g - Z g'`. It is the numerator of the derivative `q / g ^ 2` of the rational
function `Z / g(Z)`. -/
noncomputable def slope : k[X] := g - X * derivative g

/-- The polynomial `h(Z, U) = Z (q(Z) U) ^ d - c g(Z) g*(q(Z) U)`, where `d` is the degree of `g`,
`g*` is the reversed polynomial of `g`, and `q = g - Z g'`. The inner variable is `Z`, and the outer
variable is `U`. -/
noncomputable def curve : k[X][Y] :=
  C X * (C (slope g) * Y) ^ g.natDegree - C (C c * g) * (g.reverse.map C).comp (C (slope g) * Y)

/-- The coefficient of `U ^ j` in `h(Z, U)`. -/
theorem coeff_curve (j : ℕ) : (curve g c).coeff j =
    (if j = g.natDegree then X * slope g ^ g.natDegree else 0)
      - C c * g * (C (g.reverse.coeff j) * slope g ^ j) := by
  rw [curve, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul,
    comp_C_mul_X_coeff, coeff_map]

/-- The value of `h(Z, U)` at the point `(b, u)`. -/
theorem evalEval_curve (b u : k) : (curve g c).evalEval b u =
    b * ((slope g).eval b * u) ^ g.natDegree
      - c * g.eval b * g.reverse.eval ((slope g).eval b * u) := by
  have hC : (evalRingHom b).comp C = RingHom.id k := RingHom.ext fun x => by simp
  have h : ((g.reverse.map C).comp (C (slope g) * Y)).evalEval b u
      = g.reverse.eval ((slope g).eval b * u) := by
    rw [evalEval, eval_comp, eval_map, ← coe_evalRingHom, hom_eval₂, hC]
    simp [eval₂_id]
  rw [curve, evalEval_sub, evalEval_mul, evalEval_mul, h]
  simp [evalEval_C]

/-- Over a larger field, `h` is the polynomial that belongs to the images of `g` and `c`. -/
theorem map_curve {L : Type*} [Field L] (i : k →+* L) :
    (curve g c).map (mapRingHom i) = curve (g.map i) (i c) := by
  have hs : (slope g).map i = slope (g.map i) := by simp [slope, derivative_map]
  have hr (j : ℕ) : i (g.reverse.coeff j) = (g.map i).reverse.coeff j := by
    simp [coeff_reverse]
  ext j : 2
  rw [coeff_map, coeff_curve, coeff_curve, ← hs, ← hr, natDegree_map]
  split_ifs <;> simp

variable {g c}

/-- If `g` is separable and `g(0) ≠ 0`, then `g` and `Z q ^ d` are coprime. -/
theorem isCoprime_X_mul_slope_pow (hg : g.Separable) (h0 : g.coeff 0 ≠ 0) :
    IsCoprime g (X * slope g ^ g.natDegree) := by
  have hX : IsCoprime g X := (irreducible_X.coprime_iff_not_dvd.2 (mt X_dvd_iff.1 h0)).symm
  have hq : IsCoprime g (slope g) := by
    have h : IsCoprime g (-(X * derivative g) + g * 1) :=
      (hX.mul_right hg).neg_right.add_mul_left_right 1
    rwa [mul_one, neg_add_eq_sub] at h
  exact hX.mul_right hq.pow_right

/-- Let `g` be separable with `g(0) ≠ 0`, and let `c ≠ 0`. If the field contains a zero `α` of `g`,
then the polynomial `h` is irreducible. -/
theorem irreducible_curve (hg : g.Separable) (h0 : g.coeff 0 ≠ 0) (hc : c ≠ 0) {α : k}
    (hα : g.eval α = 0) : Irreducible (curve g c) := by
  have hd : 0 < g.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hg.ne_zero hα)
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact h0 (by rwa [coeff_zero_eq_eval_zero])
  have hq : (slope g).eval α ≠ 0 := by
    have := hg.eval₂_derivative_ne_zero (RingHom.id k) (x := α) (by rwa [eval₂_id])
    simpa [slope, hα, hα0, eval₂_id] using this
  -- The prime ideal that is generated by `Z - α`.
  have hP : (Ideal.span {X - C α}).IsPrime :=
    (Ideal.span_singleton_prime (X_sub_C_ne_zero α)).2 (prime_X_sub_C α)
  have hmem (p : k[X]) : p ∈ Ideal.span {X - C α} ↔ p.eval α = 0 := by
    rw [Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot.def]
  -- The leading coefficient of `h`, and its coefficient of degree `0`.
  have hlc : ((curve g c).coeff g.natDegree).eval α ≠ 0 := by simp [coeff_curve, hα, hα0, hq]
  have hdeg : (curve g c).natDegree = g.natDegree := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_)
      fun h => hlc (by rw [h, eval_zero])
    rw [coeff_curve, ite_eq_right hN.ne',
      coeff_eq_zero_of_natDegree_lt (g.reverse_natDegree_le.trans_lt hN)]
    simp
  have hcoeff0 : (curve g c).coeff 0 = C (-(c * g.leadingCoeff)) * g := by
    rw [coeff_curve, ite_eq_right hd.ne, coeff_zero_reverse, pow_zero, C_neg, C_mul]
    ring
  have hu : IsUnit (C (-(c * g.leadingCoeff))) :=
    isUnit_C.2 (neg_ne_zero.2 (mul_ne_zero hc (leadingCoeff_ne_zero.2 hg.ne_zero))).isUnit
  refine irreducible_of_eisenstein_criterion hP ?_ (fun n hn => ?_) ?_ ?_ fun r hr => ?_
  · -- The leading coefficient is not divisible by `Z - α`.
    rwa [hmem, leadingCoeff, hdeg]
  · -- The other coefficients are divisible by `g`, and hence by `Z - α`.
    rw [coe_lt_degree, hdeg] at hn
    rw [hmem, coeff_curve, ite_eq_right hn.ne]
    simp [hα]
  · rwa [← natDegree_pos_iff_degree_pos, hdeg]
  · -- The coefficient of degree `0` is not divisible by `(Z - α) ^ 2`, because `g` is separable.
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hcoeff0, hu.dvd_mul_left, sq]
    exact fun h => not_isUnit_X_sub_C α (hg.squarefree _ h)
  · -- A common divisor of the coefficients divides `g` and `Z q ^ d`, and so it is a unit.
    rw [C_dvd_iff_dvd_coeff] at hr
    have h1 : r ∣ g := by simpa only [hcoeff0, hu.dvd_mul_left] using hr 0
    have h2 := hr g.natDegree
    rw [coeff_curve, ite_eq_left rfl, dvd_sub_left ((h1.mul_left _).mul_right _)] at h2
    exact (isCoprime_X_mul_slope_pow hg h0).isUnit_of_dvd' h1 h2

/-- The polynomial `h`, regarded as a polynomial in the two variables of `MvPolynomial (Fin 2) k`,
generates a prime ideal over every algebraically closed field that contains `k`. -/
theorem isPrime_map_span_curve (hg : g.Separable) (hd : 0 < g.natDegree) (h0 : g.coeff 0 ≠ 0)
    (hc : c ≠ 0) {L : Type*} [Field L] [IsAlgClosed L] (i : k →+* L) :
    ((Ideal.span {Bivariate.equivMvPolynomial k (curve g c)}).map
      (MvPolynomial.map i)).IsPrime := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (g.map i) (by
    rw [degree_map]
    exact (natDegree_pos_iff_degree_pos.1 hd).ne')
  have hirr : Irreducible (curve (g.map i) (i c)) :=
    irreducible_curve hg.map (by simpa using h0) (by simpa using hc) hα
  have hmap : MvPolynomial.map i (Bivariate.equivMvPolynomial k (curve g c)) =
      Bivariate.equivMvPolynomial L (curve (g.map i) (i c)) := by
    rw [← AlgEquiv.symm_apply_eq, Bivariate.equivMvPolynomial_symm_map, AlgEquiv.symm_apply_apply,
      map_curve]
  have hprime := (MulEquiv.prime_iff (Bivariate.equivMvPolynomial L)).2 hirr.prime
  rwa [Ideal.map_span, Set.image_singleton, hmap, Ideal.span_singleton_prime hprime.ne_zero]

end Curve

/-- Let `k` be a pseudo-algebraically closed field, and let `g` be a separable polynomial of
positive degree that has no zero in `k`. For every `c ∈ k` there are `a, b ∈ k` such that `b` is a
simple zero of the polynomial `c g(a) g(Z) - Z`. -/
theorem exists_simple_zero {k : Type*} [Field k] (hk : IsPAC k) {g : k[X]} (hg : g.Separable)
    (hd : 0 < g.natDegree) (hz : ∀ x : k, g.eval x ≠ 0) (c : k) :
    ∃ a b : k, c * g.eval a * g.eval b = b ∧ c * g.eval a * (derivative g).eval b ≠ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, 0, by simp, by simp⟩
  have h0 : g.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact hz 0
  -- A zero `(b, u)` of the polynomial `h`, and `w = q(b) u`.
  obtain ⟨x, hx⟩ := hk 2 _ (isPrime_map_span_curve hg hd h0 hc _)
  replace hx := hx _ (Ideal.mem_span_singleton_self _)
  rw [Bivariate.eval_equivMvPolynomial, evalEval_curve, sub_eq_zero] at hx
  set b := x 0
  set w := (slope g).eval b * x 1 with hw
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_pow hd.ne', mul_zero, ← coeff_zero_eq_eval_zero, coeff_zero_reverse] at hx
    exact mul_ne_zero (mul_ne_zero hc (hz b)) (leadingCoeff_ne_zero.2 hg.ne_zero) hx.symm
  have hrev : g.reverse.eval w * w⁻¹ ^ g.natDegree = g.eval w⁻¹ := by
    let := invertibleOfNonzero (inv_ne_zero hw0)
    simpa [eval₂_id] using eval₂_reverse_mul_pow (RingHom.id k) w⁻¹ g
  have hb : c * g.eval w⁻¹ * g.eval b = b := by
    calc c * g.eval w⁻¹ * g.eval b
        = c * g.eval b * g.reverse.eval w * w⁻¹ ^ g.natDegree := by rw [← hrev]; ring
      _ = b * (w * w⁻¹) ^ g.natDegree := by rw [← hx, mul_assoc, ← mul_pow]
      _ = b := by rw [mul_inv_cancel₀ hw0, one_pow, mul_one]
  refine ⟨w⁻¹, b, hb, fun h => hw0 ?_⟩
  -- If the zero `b` were not simple, then `q(b) = 0`, and hence `w = 0`.
  have hq : b * (derivative g).eval b = g.eval b := by
    linear_combination g.eval b * h - (derivative g).eval b * hb
  rw [hw, slope, eval_sub, eval_mul, eval_X, hq, sub_self, zero_mul]

end P0089
