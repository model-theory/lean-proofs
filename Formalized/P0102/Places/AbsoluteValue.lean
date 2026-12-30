module

public import Formalized.P0102.Places.PlaceHeight
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Data.Nat.Choose.Sum
import PaperLib.FieldTheory.IsAlgClosed.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The absolute value of a place height

Let `v` be a place height on the field `K`. Suppose that the value of `v` at the set
`T = {0, 1, a} * {0, 1, 2}` does not change if `1 + a` is added to `T`, for all `a ∈ K`. We call
such a function a *place*. It means that the homomorphism `x ↦ exp (logAbs v x)` satisfies
`|x + y| ≤ max 1 |2| * max |x| |y|`. If `|2| ≤ 1`, then this is a non-Archimedean absolute value. If
`|2| > 1`, then a power of it satisfies `|2| = 2`; by an argument of Artin this power satisfies the
triangle inequality, and by the theorem of Ostrowski it is the restriction of the usual absolute
value of the complex numbers.

## Main definitions

* `P0102.Places.IsPlace v`: the function `v` is a place.
* `P0102.Places.scale v`: the exponent of the power; it is `1` if `|2| ≤ 1`.
* `P0102.Places.IsPlace.abv`: the absolute value of a place.

## Main results

* `P0102.Places.add_le_of_add_le_two_mul_max`: if a multiplicative function satisfies
  `|x + y| ≤ 2 * max |x| |y|`, then it satisfies the triangle inequality.
* `P0102.Places.exists_ringHom_of_apply_two`: an absolute value with `|2| = 2` is the restriction of
  the usual absolute value of `ℂ`.
* `P0102.Places.IsPlace.exists_ringHom`: this holds for the absolute value of a place if it is
  Archimedean.
* `P0102.Places.IsPlaceHeight.log_iSup_absFun`: the logarithm of the maximum of the absolute values
  of the entries of a tuple in terms of the place height.
-/

@[expose] public section

open scoped Pointwise

universe w

namespace P0102.Places

/-! ### An argument of Artin -/

section Artin

variable {K : Type w} [Field K] {N : K → ℝ}

theorem apply_sum_le (h0 : N 0 = 0) (h2 : ∀ x y, N (x + y) ≤ 2 * max (N x) (N y)) {M : ℝ}
    (hM : 0 ≤ M) {r m : ℕ} (hm : m ≤ 2 ^ r) {f : ℕ → K} (hf : ∀ i < m, N (f i) ≤ M) :
    N (∑ i ∈ Finset.range m, f i) ≤ 2 ^ r * M := by
  induction r generalizing m f with
  | zero =>
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simpa [h0] using hM
    · simpa using hf 0 one_pos
  | succ r ih =>
    have h1 : m = min m (2 ^ r) + (m - 2 ^ r) := by omega
    rw [h1, Finset.sum_range_add, pow_succ', mul_assoc]
    refine (h2 _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) zero_le_two)
    · exact ih (min_le_right _ _) fun i hi => hf i (by omega)
    · exact ih (by rw [pow_succ] at hm; omega) fun i hi => hf _ (by omega)

/-- If a multiplicative function satisfies `|x + y| ≤ 2 * max |x| |y|`, then it satisfies the
triangle inequality. -/
theorem add_le_of_add_le_two_mul_max (h0 : N 0 = 0) (h1 : N 1 = 1)
    (hmul : ∀ x y, N (x * y) = N x * N y) (hN : ∀ x, 0 ≤ N x)
    (h2 : ∀ x y, N (x + y) ≤ 2 * max (N x) (N y)) (x y : K) : N (x + y) ≤ N x + N y := by
  have hpow (x : K) (n : ℕ) : N (x ^ n) = N x ^ n := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hmul, ih, pow_succ]
  -- a sum of `m` terms
  have hsum {M : ℝ} (hM : 0 ≤ M) (m : ℕ) {f : ℕ → K} (hf : ∀ i < m, N (f i) ≤ M) :
      N (∑ i ∈ Finset.range m, f i) ≤ 2 * m * M := by
    rcases Nat.lt_or_ge 1 m with hm | hm
    · refine (apply_sum_le h0 h2 hM (Nat.le_pow_clog one_lt_two m) hf).trans
        (mul_le_mul_of_nonneg_right ?_ hM)
      have h3 := Nat.pow_pred_clog_lt_self 2 hm
      have h4 : 2 ^ Nat.clog 2 m ≤ 2 * m := by
        rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two hm), Nat.succ_eq_add_one, pow_succ]
        omega
      exact_mod_cast h4
    · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · simp [h0]
      · have h3 := hf 0 one_pos
        rw [Finset.sum_range_one, Nat.cast_one, mul_one]
        linarith
  have hnat (m : ℕ) : N m ≤ 2 * m := by
    have h3 := hsum zero_le_one m (f := fun _ => 1) fun _ _ => h1.le
    simpa using h3
  set M := N x + N y with hM
  have hM0 : 0 ≤ M := add_nonneg (hN x) (hN y)
  have key (n : ℕ) : N (x + y) ^ n ≤ 4 * (1 + n) * M ^ n := by
    rw [← hpow, add_pow]
    refine (hsum (M := 2 * M ^ n) (by positivity) (n + 1) fun j hj => ?_).trans_eq ?_
    · rw [hmul, hmul, hpow, hpow]
      calc
        N x ^ j * N y ^ (n - j) * N (n.choose j) ≤ N x ^ j * N y ^ (n - j) * (2 * n.choose j) :=
          mul_le_mul_of_nonneg_left (hnat _)
            (mul_nonneg (pow_nonneg (hN x) _) (pow_nonneg (hN y) _))
        _ = 2 * (N x ^ j * N y ^ (n - j) * n.choose j) := by ring
        _ ≤ 2 * M ^ n := by
          rw [hM, add_pow]
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          exact Finset.single_le_sum
            (f := fun j => N x ^ j * N y ^ (n - j) * (n.choose j : ℝ))
            (fun i _ => mul_nonneg (mul_nonneg (pow_nonneg (hN x) _) (pow_nonneg (hN y) _))
              (Nat.cast_nonneg _)) (Finset.mem_range.2 hj)
    · push_cast
      ring
  rcases hM0.eq_or_lt with hM1 | hM1
  · have h3 := key 1
    rw [← hM1] at h3 ⊢
    simpa using h3
  · refine (div_le_one hM1).1 (Real.le_one_of_forall_pow_le_mul_rpow (C := 4) (s := 1) fun n => ?_)
    rw [div_pow, Real.rpow_one, div_le_iff₀ (pow_pos hM1 n)]
    exact key n

end Artin

/-! ### Absolute values with `|2| = 2` -/

/-- An absolute value with `|2| = 2` is the restriction of the usual absolute value of the complex
numbers. This is a form of the theorem of Ostrowski. -/
theorem exists_ringHom_of_apply_two {K : Type w} [Field K] (u : AbsoluteValue K ℝ) (h2 : u 2 = 2) :
    ∃ σ : K →+* ℂ, ∀ c, u c = ‖σ c‖ := by
  let f : K →+* u.Completion :=
    { toFun x := (WithAbs.toAbs u x : u.Completion)
      map_one' := by simp
      map_mul' x y := by simp
      map_zero' := by simp
      map_add' x y := by simp }
  have hf (x : K) : ‖f x‖ = u x := AbsoluteValue.Completion.norm_coe (WithAbs.toAbs u x)
  have h2' : ‖(2 : u.Completion)‖ = 2 := by rw [← map_ofNat f 2, hf, h2]
  have harch : NormedField.IsArchimedean u.Completion := ⟨2, by
    rw [Nat.cast_ofNat, h2']
    exact one_lt_two⟩
  -- the exponent is `1`
  have hone {c : ℝ} (hc : (2 : ℝ) = 2 ^ c) : c = 1 := by
    have h3 := congrArg (Real.logb 2) hc
    rw [Real.logb_rpow two_pos (by norm_num), Real.logb_self_eq_one one_lt_two] at h3
    exact h3.symm
  rcases NormedField.ostrowski_archimedean u.Completion with
    ⟨c, _, E, _, hE, _⟩ | ⟨c, _, E, _, hE, _⟩
  · have hc := hone (c := c) (by simpa [h2', map_ofNat E 2] using hE 2)
    refine ⟨Complex.ofRealHom.comp (E.toRingHom.comp f), fun x => ?_⟩
    rw [← hf, hE, hc, Real.rpow_one]
    simp
  · have hc := hone (c := c) (by simpa [h2', map_ofNat E 2] using hE 2)
    refine ⟨E.toRingHom.comp f, fun x => ?_⟩
    rw [← hf, hE, hc, Real.rpow_one]
    rfl

/-! ### The absolute value of a place -/

variable {K : Type w} [Field K] [DecidableEq K]

/-- A place height `v` is a *place* if its value at the set `T = {0, 1, a} * {0, 1, 2}` does not
change if `1 + a` is added to `T`, for all `a ∈ K`. -/
structure IsPlace (v : Finset K → ℝ) : Prop extends IsPlaceHeight v where
  insert_add_eq : ∀ a : K,
    v (insert (1 + a) ({0, 1, a} * {0, 1, 2})) = v ({0, 1, a} * {0, 1, 2})

open scoped Classical in
/-- The exponent that gives the absolute value of `2` the value `2` if it is greater than `1`. -/
noncomputable def scale (v : Finset K → ℝ) : ℝ :=
  if 0 < logAbs v 2 then Real.log 2 / logAbs v 2 else 1

/-- The function `x ↦ exp (scale v * logAbs v x)`, with the value `0` at `0`. -/
noncomputable def absFun (v : Finset K → ℝ) (x : K) : ℝ :=
  if x = 0 then 0 else Real.exp (scale v * logAbs v x)

variable {v : Finset K → ℝ}

theorem scale_pos (v : Finset K → ℝ) : 0 < scale v := by
  rw [scale]
  split_ifs with h
  · exact div_pos (Real.log_pos one_lt_two) h
  · exact one_pos

@[simp]
theorem absFun_zero (v : Finset K → ℝ) : absFun v 0 = 0 := ite_eq_left rfl

theorem absFun_of_ne_zero (v : Finset K → ℝ) {x : K} (hx : x ≠ 0) :
    absFun v x = Real.exp (scale v * logAbs v x) := ite_eq_right hx

theorem absFun_nonneg (v : Finset K → ℝ) (x : K) : 0 ≤ absFun v x := by
  rw [absFun]
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem absFun_eq_zero {x : K} : absFun v x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, absFun_zero]⟩
  by_contra hx
  rw [absFun_of_ne_zero v hx] at h
  exact (Real.exp_pos _).ne' h

@[simp]
theorem absFun_one (v : Finset K → ℝ) : absFun v 1 = 1 := by
  rw [absFun_of_ne_zero v one_ne_zero, logAbs_one, mul_zero, Real.exp_zero]

theorem log_absFun (v : Finset K → ℝ) {x : K} (hx : x ≠ 0) :
    Real.log (absFun v x) = scale v * logAbs v x := by
  rw [absFun_of_ne_zero v hx, Real.log_exp]

theorem IsAdditiveHeight.absFun_mul (hv : IsAdditiveHeight v) (x y : K) :
    absFun v (x * y) = absFun v x * absFun v y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [absFun_of_ne_zero v hx, absFun_of_ne_zero v hy, absFun_of_ne_zero v (mul_ne_zero hx hy),
    hv.logAbs_mul hx hy, mul_add, Real.exp_add]

/-- The absolute value of `2` is `2` if it is greater than `1` before the normalization. -/
theorem absFun_two (h2 : 0 < logAbs v 2) : absFun v 2 = 2 := by
  have h3 : (2 : K) ≠ 0 := by
    intro h3
    rw [h3, logAbs_zero] at h2
    exact h2.false
  rw [absFun_of_ne_zero v h3, scale, ite_eq_left h2, div_mul_cancel₀ _ h2.ne',
    Real.exp_log two_pos]

/-- The logarithm of the maximum of the absolute values of the entries of a tuple. -/
theorem IsPlaceHeight.log_iSup_absFun (hv : IsPlaceHeight v) {n : ℕ} (x : Fin n → K) {j : Fin n}
    (hj : x j ≠ 0) : Real.log (⨆ i, absFun v (x i)) =
      scale v * (logAbs v (x j) + v (Finset.univ.image fun i => (x j)⁻¹ * x i)) := by
  have hv' := hv.toIsAdditiveHeight
  have h1 : (1 : K) ∈ Finset.univ.image fun i => (x j)⁻¹ * x i :=
    Finset.mem_image.2 ⟨j, Finset.mem_univ j, inv_mul_cancel₀ hj⟩
  obtain ⟨s, hs, hs0, hvs⟩ := hv.exists_eq_logAbs h1
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
  have hk : x k ≠ 0 := right_ne_zero_of_mul hs0
  have hlog {i : Fin n} (hi : x i ≠ 0) :
      logAbs v (x i) = logAbs v (x j) + logAbs v ((x j)⁻¹ * x i) := by
    rw [← hv'.logAbs_mul hj (mul_ne_zero (inv_ne_zero hj) hi), mul_inv_cancel_left₀ hj]
  have h2 : ⨆ i, absFun v (x i) = absFun v (x k) := by
    have : Nonempty (Fin n) := ⟨j⟩
    refine le_antisymm (ciSup_le fun i => ?_)
      (le_ciSup (f := fun i => absFun v (x i)) (Set.finite_range _).bddAbove k)
    by_cases hi : x i = 0
    · rw [hi, absFun_zero]
      exact absFun_nonneg v _
    rw [absFun_of_ne_zero v hi, absFun_of_ne_zero v hk, Real.exp_le_exp, hlog hi, hlog hk, ← hvs]
    refine mul_le_mul_of_nonneg_left ?_ (scale_pos v).le
    exact add_le_add_right (hv'.logAbs_le h1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))) _
  rw [h2, log_absFun v hk, hlog hk, hvs]

namespace IsPlace

theorem absFun_add_le_mul_max (hv : IsPlace v) (x y : K) : absFun v (x + y) ≤
    Real.exp (scale v * max 0 (logAbs v 2)) * max (absFun v x) (absFun v y) := by
  have hv' := hv.toIsAdditiveHeight
  have hs := (scale_pos v).le
  have hC : 1 ≤ Real.exp (scale v * max 0 (logAbs v 2)) :=
    Real.one_le_exp (mul_nonneg hs (le_max_left _ _))
  have hmax : 0 ≤ max (absFun v x) (absFun v y) := le_max_of_le_left (absFun_nonneg v x)
  by_cases hx : x = 0
  · rw [hx, zero_add, absFun_zero, max_eq_right (absFun_nonneg v y)]
    exact le_mul_of_one_le_left (absFun_nonneg v y) hC
  -- the case `x = 1`
  have key (a : K) : absFun v (1 + a) ≤
      Real.exp (scale v * max 0 (logAbs v 2)) * max 1 (absFun v a) := by
    by_cases h1 : 1 + a = 0
    · rw [h1, absFun_zero]
      exact mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (le_max_left _ _))
    have h2 (b : K) : v {0, 1, b} = max 0 (logAbs v b) := by
      have h3 : ({1, 0} : Finset K) * {1, b} = {0, 1, b} := by
        ext x
        simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨y, rfl | rfl, z, rfl | rfl, rfl⟩ <;> simp
        · rintro (rfl | rfl | rfl)
          exacts [⟨0, by simp, 1, by simp, by simp⟩, ⟨1, by simp, 1, by simp, by simp⟩,
            ⟨1, by simp, x, by simp, by simp⟩]
      rw [← h3, hv'.mul (by simp) (by simp), hv'.pair_zero, zero_add, hv.pair_eq]
    have h3 : logAbs v (1 + a) ≤ max 0 (logAbs v a) + max 0 (logAbs v 2) := by
      rw [← h2, ← h2, ← hv'.mul (by simp) (by simp), ← hv.insert_add_eq a]
      exact hv'.logAbs_le (Finset.mem_insert_of_mem (one_mem_mul (by simp) (by simp)))
        (Finset.mem_insert_self _ _)
    have h4 : Real.exp (scale v * max 0 (logAbs v a)) ≤ max 1 (absFun v a) := by
      rcases le_total (logAbs v a) 0 with h5 | h5
      · rw [max_eq_left h5, mul_zero, Real.exp_zero]
        exact le_max_left _ _
      · rw [max_eq_right h5]
        by_cases ha : a = 0
        · simp [ha]
        · rw [absFun_of_ne_zero v ha]
          exact le_max_right _ _
    rw [absFun_of_ne_zero v h1]
    calc
      Real.exp (scale v * logAbs v (1 + a)) ≤
          Real.exp (scale v * (max 0 (logAbs v a) + max 0 (logAbs v 2))) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 hs)
      _ = Real.exp (scale v * max 0 (logAbs v 2)) * Real.exp (scale v * max 0 (logAbs v a)) := by
        rw [mul_add, Real.exp_add, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
  calc
    absFun v (x + y) = absFun v x * absFun v (1 + x⁻¹ * y) := by
      rw [← hv'.absFun_mul, mul_add, mul_one, mul_inv_cancel_left₀ hx]
    _ ≤ absFun v x * (Real.exp (scale v * max 0 (logAbs v 2)) * max 1 (absFun v (x⁻¹ * y))) :=
      mul_le_mul_of_nonneg_left (key _) (absFun_nonneg v x)
    _ = Real.exp (scale v * max 0 (logAbs v 2)) *
        (absFun v x * max 1 (absFun v (x⁻¹ * y))) := by ring
    _ = _ := by
      rw [mul_max_of_nonneg _ _ (absFun_nonneg v x), mul_one, ← hv'.absFun_mul,
        mul_inv_cancel_left₀ hx]

theorem isNonarchimedean_absFun (hv : IsPlace v) (h2 : logAbs v 2 ≤ 0) :
    IsNonarchimedean (absFun v) := fun x y => by
  simpa [max_eq_left h2] using hv.absFun_add_le_mul_max x y

theorem absFun_add_le (hv : IsPlace v) (x y : K) :
    absFun v (x + y) ≤ absFun v x + absFun v y := by
  rcases le_or_gt (logAbs v 2) 0 with h2 | h2
  · exact (hv.isNonarchimedean_absFun h2 x y).trans
      (max_le_add_of_nonneg (absFun_nonneg v x) (absFun_nonneg v y))
  · refine add_le_of_add_le_two_mul_max (absFun_zero v) (absFun_one v) hv.absFun_mul
      (absFun_nonneg v) (fun x y => ?_) x y
    have h3 := hv.absFun_add_le_mul_max x y
    rwa [max_eq_right h2.le, scale, ite_eq_left h2, div_mul_cancel₀ _ h2.ne',
      Real.exp_log two_pos] at h3

/-- The absolute value of a place. -/
noncomputable def abv (hv : IsPlace v) : AbsoluteValue K ℝ where
  toFun := absFun v
  map_mul' := hv.absFun_mul
  nonneg' := absFun_nonneg v
  eq_zero' _ := absFun_eq_zero
  add_le' := hv.absFun_add_le

@[simp]
theorem abv_apply (hv : IsPlace v) (x : K) : hv.abv x = absFun v x := rfl

/-- If the absolute value of a place is Archimedean, then it is the restriction of the usual
absolute value of the complex numbers. -/
theorem exists_ringHom (hv : IsPlace v) (h : ¬ IsNonarchimedean hv.abv) :
    ∃ σ : K →+* ℂ, ∀ c, hv.abv c = ‖σ c‖ := by
  refine exists_ringHom_of_apply_two _ ?_
  rw [abv_apply]
  exact absFun_two (not_le.1 fun h2 => h (hv.isNonarchimedean_absFun h2))

theorem isNontrivial_abv (hv : IsPlace v) (h : v ≠ 0) : hv.abv.IsNontrivial := by
  obtain ⟨S, hS⟩ := Function.ne_iff.1 h
  rw [Pi.zero_apply] at hS
  have h1 : 1 ∈ S := by
    by_contra h1
    exact hS (hv.eq_zero h1)
  obtain ⟨s, -, hs0, hs⟩ := hv.exists_eq_logAbs h1
  refine ⟨s, hs0, fun h2 => ?_⟩
  have h3 := congrArg Real.log h2
  rw [abv_apply, log_absFun v hs0, Real.log_one, ← hs] at h3
  exact (mul_ne_zero (scale_pos v).ne' hS) h3

end IsPlace

end P0102.Places
