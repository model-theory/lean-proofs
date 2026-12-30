module

public import Formalized.P0102.PlaneLift.Family
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Polynomial.GaussNorm

/-!
# The Gauss norm of a disc on the field of rational functions

Let `v` be a non-Archimedean absolute value on a field `K`, let `a ∈ K` and `r > 0`. The Gauss norm
of the disc with centre `-a` and radius `r` sends a polynomial `∑ cᵢ (X + a) ^ i` to the largest of
the numbers `v cᵢ * r ^ i`. It is multiplicative, so it extends to an absolute value on `K(X)`.
The value of `X - c` is `max (v (c + a)) r`.
-/

@[expose] public section

namespace P0102.PlaneLift

open Polynomial

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (a : K) (r : ℝ)

/-- The Gauss norm of the disc with centre `-a` and radius `r`, on rational functions. -/
noncomputable def discNorm (f : RatFunc K) : ℝ :=
  (f.num.comp (X - C a)).gaussNorm v r / (f.denom.comp (X - C a)).gaussNorm v r

/-- The Gauss norm of the disc with centre `-a` and radius `r`, on polynomials. -/
noncomputable def discNormPoly (p : K[X]) : ℝ := (p.comp (X - C a)).gaussNorm v r

variable {v} {r}

theorem discNormPoly_mul (hv : IsNonarchimedean v) (hr : 0 < r) (p q : K[X]) :
    discNormPoly v a r (p * q) = discNormPoly v a r p * discNormPoly v a r q := by
  rw [discNormPoly, mul_comp, gaussNorm_mul hv hr]
  rfl

theorem discNormPoly_add_le (hv : IsNonarchimedean v) (hr : 0 < r) (p q : K[X]) :
    discNormPoly v a r (p + q) ≤ max (discNormPoly v a r p) (discNormPoly v a r q) := by
  rw [discNormPoly, add_comp]
  exact isNonarchimedean_gaussNorm v hv hr.le _ _

theorem discNormPoly_pos (hr : 0 < r) {p : K[X]} (hp : p ≠ 0) : 0 < discNormPoly v a r p := by
  refine lt_of_le_of_ne (gaussNorm_nonneg v _ hr.le) fun h => hp ?_
  have h1 := (gaussNorm_eq_zero_iff v _ (fun _ hx => (AbsoluteValue.eq_zero v).mp hx) hr).1 h.symm
  have h2 : p = (p.comp (X - C a)).comp (X + C a) := by
    rw [comp_assoc]
    simp
  rw [h2, h1, zero_comp]

theorem discNormPoly_one : discNormPoly v a r (1 : K[X]) = 1 := by
  rw [discNormPoly, one_comp, ← C_1, gaussNorm_C, map_one]

/-- The Gauss norm of a polynomial of degree at most `1`. -/
theorem discNormPoly_linear_le (c d : K) :
    discNormPoly v a r (C c + X * C d) ≤ max (v (c - a * d)) (v d * r) := by
  have h1 : (C c + X * C d).comp (X - C a) = C (c - a * d) + X * C d := by
    simp only [add_comp, mul_comp, C_comp, X_comp, map_sub, map_mul]
    ring
  rw [discNormPoly, h1]
  obtain ⟨i, hi⟩ := exists_eq_gaussNorm v r (C (c - a * d) + X * C d)
  rw [hi]
  match i with
  | 0 => simp
  | 1 => simp
  | (n + 2) =>
    simp only [coeff_add, coeff_C_succ, coeff_X_mul, zero_add, map_zero, zero_mul]
    exact le_max_of_le_left (apply_nonneg v _)

theorem discNormPoly_X_sub_C (hr : 0 < r) (c : K) :
    discNormPoly v a r (X - C c) = max (v (c + a)) r := by
  have h1 : (X - C c : K[X]).comp (X - C a) = X - C (c + a) := by
    simp only [sub_comp, C_comp, X_comp, map_add]
    ring
  refine le_antisymm ?_ (max_le ?_ ?_)
  · have h2 := discNormPoly_linear_le (v := v) (r := r) a (-c) 1
    have h3 : (C (-c) + X * C 1 : K[X]) = X - C c := by
      simp only [map_neg, map_one, mul_one]
      ring
    rw [h3] at h2
    refine h2.trans (le_of_eq ?_)
    rw [map_one, one_mul, mul_one, ← map_neg_eq_map v]
    ring_nf
  · have h2 := le_gaussNorm v (X - C (c + a)) hr.le 0
    rw [discNormPoly, h1]
    calc v (c + a) = v (-(c + a)) := (v.map_neg _).symm
      _ = v ((X - C (c + a) : K[X]).coeff 0) * r ^ 0 := by simp
      _ ≤ _ := h2
  · have h2 := le_gaussNorm v (X - C (c + a)) hr.le 1
    rw [discNormPoly, h1]
    simpa using h2

/-- The value of the Gauss norm at a quotient of polynomials. -/
theorem discNorm_div (hv : IsNonarchimedean v) (hr : 0 < r) (p : K[X]) {q : K[X]} (hq : q ≠ 0) :
    discNorm v a r (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      discNormPoly v a r p / discNormPoly v a r q := by
  set x := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q with hx
  have h1 := congrArg (discNormPoly v a r) ((RatFunc.num_mul_eq_mul_denom_iff hq).2 hx)
  rw [discNormPoly_mul a hv hr, discNormPoly_mul a hv hr] at h1
  have h2 := discNormPoly_pos (v := v) a hr hq
  have h3 := discNormPoly_pos (v := v) a hr (RatFunc.denom_ne_zero x)
  change discNormPoly v a r x.num / discNormPoly v a r x.denom = _
  rw [div_eq_div_iff h3.ne' h2.ne', h1]

/-- The Gauss norm of a disc is multiplicative and satisfies the ultrametric inequality. -/
theorem isAbsLike_discNorm (hv : IsNonarchimedean v) (hr : 0 < r) :
    IsAbsLike 1 (discNorm v a r) := by
  have hd := fun x : RatFunc K => discNormPoly_pos (v := v) a hr (RatFunc.denom_ne_zero x)
  have key : ∀ x : RatFunc K, discNorm v a r x =
      discNormPoly v a r x.num / discNormPoly v a r x.denom := fun _ => rfl
  refine ⟨?_, fun x hx => ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [key, RatFunc.num_zero]
    simp [discNormPoly]
  · exact div_pos (discNormPoly_pos a hr (RatFunc.num_ne_zero hx)) (hd x)
  · have h1 : x * y = algebraMap K[X] (RatFunc K) (x.num * y.num) /
        algebraMap K[X] (RatFunc K) (x.denom * y.denom) := by
      rw [map_mul, map_mul, ← div_mul_div_comm, RatFunc.num_div_denom, RatFunc.num_div_denom]
    rw [h1, discNorm_div a hv hr _ (mul_ne_zero (RatFunc.denom_ne_zero x)
      (RatFunc.denom_ne_zero y)), discNormPoly_mul a hv hr, discNormPoly_mul a hv hr, key, key,
      div_mul_div_comm]
  · have h1 : x + y = algebraMap K[X] (RatFunc K) (x.num * y.denom + y.num * x.denom) /
        algebraMap K[X] (RatFunc K) (x.denom * y.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
      rw [div_add_div _ _ ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2
        (RatFunc.denom_ne_zero x)) ((map_ne_zero_iff _
        (IsFractionRing.injective K[X] (RatFunc K))).2 (RatFunc.denom_ne_zero y))]
      simp only [map_add, map_mul]
      ring
    rw [h1, discNorm_div a hv hr _ (mul_ne_zero (RatFunc.denom_ne_zero x)
      (RatFunc.denom_ne_zero y)), one_mul, key, key, discNormPoly_mul a hv hr,
      div_le_iff₀ (mul_pos (hd x) (hd y))]
    refine (discNormPoly_add_le a hv hr _ _).trans (max_le ?_ ?_)
    · rw [discNormPoly_mul a hv hr]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_pos (hd x) (hd y)).le)
      rw [div_mul_eq_mul_div, eq_div_iff (hd x).ne']
      ring
    · rw [discNormPoly_mul a hv hr]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_pos (hd x) (hd y)).le)
      rw [div_mul_eq_mul_div, eq_div_iff (hd y).ne']
      ring

theorem discNorm_algebraMap (p : K[X]) :
    discNorm v a r (algebraMap K[X] (RatFunc K) p) = discNormPoly v a r p := by
  change discNormPoly v a r _ / discNormPoly v a r _ = _
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, discNormPoly_one, div_one]

theorem discNorm_C (c : K) : discNorm v a r (RatFunc.C c) = v c := by
  rw [← RatFunc.algebraMap_C, discNorm_algebraMap, discNormPoly, C_comp, gaussNorm_C]

theorem discNorm_X_sub_C (hr : 0 < r) (c : K) :
    discNorm v a r (RatFunc.X - RatFunc.C c) = max (v (c + a)) r := by
  rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_sub, discNorm_algebraMap,
    discNormPoly_X_sub_C a hr]

theorem discNorm_C_add_X_mul_C_le (_ : 0 < r) (c d : K) :
    discNorm v a r (RatFunc.C c + RatFunc.X * RatFunc.C d) ≤ max (v (c - a * d)) (v d * r) := by
  rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_mul,
    ← map_add, discNorm_algebraMap]
  exact discNormPoly_linear_le a c d

end P0102.PlaneLift
