module

public import Formalized.P0102.PlaneLift.Family
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Rational functions over an algebraically closed field

Over an algebraically closed field `K` every rational function different from `0` is a product of
constants, of polynomials `X - c`, and of inverses of such. So a property of rational functions that
holds for these and is preserved by products and inverses holds for all of them. We apply this to
families of absolute values on `K(X)`: the logarithms of the values are integrable as soon as this
holds for the constants and for the polynomials `X - c`, and the integral of the logarithm is
determined by its values there.
-/

@[expose] public section

open MeasureTheory

namespace P0102.PlaneLift

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Induction for polynomials over an algebraically closed field: every polynomial different from
`0` is a constant times a product of polynomials `X - c`. -/
theorem polynomial_induction {P : Polynomial K → Prop}
    (const : ∀ c : K, c ≠ 0 → P (Polynomial.C c))
    (mul : ∀ (c : K) (q : Polynomial K), q ≠ 0 → P q → P ((Polynomial.X - Polynomial.C c) * q)) :
    ∀ p : Polynomial K, p ≠ 0 → P p := by
  intro p
  induction h : p.natDegree generalizing p with
  | zero =>
    intro hp
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hp ⊢
    exact const _ (by simpa using hp)
  | succ n ih =>
    intro hp
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree hp, h]
      exact_mod_cast Nat.succ_ne_zero n)
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hx
    have hq : q ≠ 0 := right_ne_zero_of_mul hp
    refine mul x q hq (ih q ?_ hq)
    have h1 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hq
    rw [h, Polynomial.natDegree_X_sub_C] at h1
    omega

/-- Induction for rational functions over an algebraically closed field. -/
theorem ratFunc_induction {P : RatFunc K → Prop} (const : ∀ c : K, c ≠ 0 → P (RatFunc.C c))
    (linear : ∀ c : K, P (RatFunc.X - RatFunc.C c))
    (mul : ∀ a b : RatFunc K, a ≠ 0 → b ≠ 0 → P a → P b → P (a * b))
    (inv : ∀ a : RatFunc K, a ≠ 0 → P a → P a⁻¹) : ∀ a : RatFunc K, a ≠ 0 → P a := by
  have hinj := IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hpoly : ∀ p : Polynomial K, p ≠ 0 → P (algebraMap _ (RatFunc K) p) := by
    refine polynomial_induction (fun c hc => ?_) fun c q hq h => ?_
    · rw [RatFunc.algebraMap_C]
      exact const c hc
    · have h1 := (map_ne_zero_iff _ hinj).2 (Polynomial.X_sub_C_ne_zero c)
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at h1
      rw [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      exact mul _ _ h1 ((map_ne_zero_iff _ hinj).2 hq) (linear c) h
  intro a ha
  have hn := (map_ne_zero_iff _ hinj).2 (RatFunc.num_ne_zero ha)
  have hd := (map_ne_zero_iff _ hinj).2 (RatFunc.denom_ne_zero a)
  rw [← RatFunc.num_div_denom a, div_eq_mul_inv]
  exact mul _ _ hn (inv_ne_zero hd) (hpoly _ (RatFunc.num_ne_zero ha))
    (inv _ hd (hpoly _ (RatFunc.denom_ne_zero a)))

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {C : ℝ}
  {N : Ω → RatFunc K → ℝ}

/-- A family of functions on `K(X)` that behave like absolute values almost everywhere is a family
in the sense of `IsAbsFamily` if the logarithms of the values of the constants and of the
polynomials `X - c` are integrable. -/
theorem isAbsFamily_ratFunc (ae : ∀ᵐ ω ∂ν, IsAbsLike C (N ω))
    (const : ∀ c : K, c ≠ 0 → Integrable (fun ω => Real.log (N ω (RatFunc.C c))) ν)
    (linear : ∀ c : K, Integrable (fun ω => Real.log (N ω (RatFunc.X - RatFunc.C c))) ν) :
    IsAbsFamily ν C N := by
  refine ⟨ae, ratFunc_induction const linear (fun a b ha hb ia ib => ?_) fun a ha ia => ?_⟩
  · refine (ia.add ib).congr ?_
    filter_upwards [ae] with ω h
    rw [Pi.add_apply, h.map_mul, Real.log_mul (h.pos a ha).ne' (h.pos b hb).ne']
  · refine ia.neg.congr ?_
    filter_upwards [ae] with ω h
    rw [Pi.neg_apply, h.map_inv ha, Real.log_inv]

omit [IsAlgClosed K] in
/-- The integral of `log (N ω a)` is additive in `a`. -/
theorem IsAbsFamily.integral_log_mul (h : IsAbsFamily ν C N) {a b : RatFunc K} (ha : a ≠ 0)
    (hb : b ≠ 0) : ∫ ω, Real.log (N ω (a * b)) ∂ν =
      ∫ ω, Real.log (N ω a) ∂ν + ∫ ω, Real.log (N ω b) ∂ν := by
  rw [← integral_add (h.integrable a ha) (h.integrable b hb)]
  refine integral_congr_ae ?_
  filter_upwards [h.ae] with ω hω
  rw [hω.map_mul, Real.log_mul (hω.pos a ha).ne' (hω.pos b hb).ne']

omit [IsAlgClosed K] in
theorem IsAbsFamily.integral_log_inv (h : IsAbsFamily ν C N) {a : RatFunc K} (ha : a ≠ 0) :
    ∫ ω, Real.log (N ω a⁻¹) ∂ν = -∫ ω, Real.log (N ω a) ∂ν := by
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h.ae] with ω hω
  rw [hω.map_inv ha, Real.log_inv]

end P0102.PlaneLift
