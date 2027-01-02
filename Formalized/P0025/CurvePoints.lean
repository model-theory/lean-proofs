module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.X3SubXAddOne.Rank

/-!
# P0025: the rational points of the curve `y² = x³ - x + 1` in terms of natural numbers

The proof that `∀E₁(ℕ)` has no nonstandard computable model needs a bounded Diophantine relation
between `x` and `m` that says that `m` has about the size of `√(log x)`. It comes from an elliptic
curve whose group of rational points is infinite cyclic. In this file we collect the facts on the
curve that are needed, and we express them by natural numbers.

We use the curve `y² = x³ - x + 1`. TauCeti contains the theorems that its group of rational points
is isomorphic to `ℤ`, that the point `(1, 1)` has infinite order, and that the canonical height is a
quadratic function which differs from the height by a bounded amount.

* Every rational point of the curve has the form `(U / B - 2, C / B²)`, where `U` and `B` are
  coprime positive integers. Since `x > -3/2` for all points, `log U` is the logarithmic height of
  `x`, up to a bounded error.
* `P0025.Curve.IsStep U B C U' B'` says that `(U / B - 2, C / B²)` is a point of the curve,
  different from `(1, 1)` and `(1, -1)`, and that `U' / B' - 2` is the `x`-coordinate of its sum
  with `(1, 1)`. This is a system of polynomial equations and inequalities.
* `P0025.Curve.exists_steps`: there are real numbers `c > 0` and `K` and a positive integer `k` such
  that for every step there is an integer `n` with `log U = c n² + O(1)` and
  `log U' = c (n + k)² + O(1)`, where the errors are at most `K`. There is also an infinite sequence
  of steps along which `U` is unbounded.

The point `(1, 1)` is `k` times a generator of the group. It is not necessary to know `k`.
-/

@[expose] public section

open TauCeti.WorkedExamples WeierstrassCurve WeierstrassCurve.Affine

namespace P0025

namespace Curve

/-- The elliptic curve `y² = x³ - x + 1` over `ℚ`. -/
noncomputable abbrev E : WeierstrassCurve.Affine ℚ := (curveX3SubXAddOne.baseChange ℚ).toAffine

/-- The points of the curve are the solutions of `y² = x³ - x + 1`. -/
theorem equation_iff (x y : ℚ) : E.Equation x y ↔ y ^ 2 = x ^ 3 - x + 1 :=
  equation_curveX3SubXAddOne_iff x y

/-- All points of the curve are nonsingular. -/
theorem nonsingular {x y : ℚ} (h : y ^ 2 = x ^ 3 - x + 1) : E.Nonsingular x y :=
  equation_iff_nonsingular.1 ((equation_iff x y).2 h)

/-- The point of the curve with given coordinates. -/
noncomputable def pt {x y : ℚ} (h : y ^ 2 = x ^ 3 - x + 1) : E.Point := .some x y (nonsingular h)

/-- The point `(1, 1)` of the curve. -/
noncomputable def P₁ : E.Point := pt (x := 1) (y := 1) (by norm_num)

/-- The point `(1, 1)` has infinite order. -/
theorem not_isOfFinAddOrder_P₁ : ¬ IsOfFinAddOrder P₁ := by
  have h : P₁ = curveX3SubXAddOnePoint := curveX3SubXAddOnePoint_def.symm
  rw [h]
  exact not_isOfFinAddOrder_curveX3SubXAddOnePoint

/-- All points of the curve have an `x`-coordinate greater than `-3/2`. -/
theorem neg_three_halves_lt {x y : ℚ} (h : y ^ 2 = x ^ 3 - x + 1) : -(3 / 2) < x := by
  by_contra! hx
  nlinarith [sq_nonneg y, mul_nonneg (sub_nonneg.2 hx) (sq_nonneg x),
    mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx)]

/-- Every point except the neutral element has coordinates. -/
theorem exists_eq_pt {Q : E.Point} (hQ : Q ≠ 0) :
    ∃ (x y : ℚ) (h : y ^ 2 = x ^ 3 - x + 1), Q = pt h := by
  match Q with
  | 0 => exact absurd rfl hQ
  | .some x y h => exact ⟨x, y, (equation_iff x y).1 h.1, rfl⟩

/-- The `x`-coordinate of the sum of a point and `(1, 1)`. -/
theorem pt_add {x y : ℚ} (h : y ^ 2 = x ^ 3 - x + 1) (hx : x ≠ 1) :
    ∃ (x' y' : ℚ) (h' : y' ^ 2 = x' ^ 3 - x' + 1),
      x' = ((y - 1) / (x - 1)) ^ 2 - x - 1 ∧ pt h + P₁ = pt h' := by
  have h₂ := nonsingular_add (nonsingular h) (nonsingular (x := 1) (y := 1) (by norm_num))
    fun hxy => hx hxy.left
  refine ⟨_, _, (equation_iff _ _).1 h₂.1, ?_, Point.add_of_X_ne hx⟩
  rw [slope_of_X_ne hx, addX]
  simp

/-- The only points with `x = 1` are `(1, 1)` and `(1, -1)`. -/
theorem x_ne_one {x y : ℚ} (h : y ^ 2 = x ^ 3 - x + 1) (h₁ : pt h ≠ P₁) (h₂ : pt h ≠ -P₁) :
    x ≠ 1 := by
  rintro rfl
  have hy : (y - 1) * (y + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 hy with hy | hy
  · obtain rfl : y = 1 := by linear_combination hy
    exact h₁ rfl
  · obtain rfl : y = -1 := by linear_combination hy
    refine h₂ (Eq.trans ?_ (Point.neg_some _).symm)
    simp [pt, negY]

/-- Equal points have equal `x`-coordinates. -/
theorem pt_inj {x y x' y' : ℚ} {h : y ^ 2 = x ^ 3 - x + 1} {h' : y' ^ 2 = x' ^ 3 - x' + 1}
    (hh : pt h = pt h') : x = x' := (Point.some.inj hh).1

/-- The canonical height is a positive definite quadratic function on the group of points, which is
isomorphic to `ℤ`, and it differs from the height by a bounded amount. -/
theorem exists_height : ∃ (c K : ℝ) (k : ℕ) (φ : E.Point ≃+ ℤ), 0 < c ∧ 0 ≤ K ∧ 0 < k ∧
    φ P₁ = k ∧ ∀ {x y : ℚ} (h : y ^ 2 = x ^ 3 - x + 1),
      |Height.logHeight₁ x - c * φ (pt h) ^ 2| ≤ K := by
  obtain ⟨φ₀⟩ : Nonempty (E.Point ≃+ ℤ) := nonempty_addEquiv_int_point_curveX3SubXAddOne
  have hP₀ : φ₀ P₁ ≠ 0 := fun h => not_isOfFinAddOrder_P₁ <| by
    rw [(map_eq_zero_iff φ₀ φ₀.injective).1 h]
    exact IsOfFinAddOrder.zero
  obtain ⟨φ, k, hk, hφ⟩ : ∃ (φ : E.Point ≃+ ℤ) (k : ℕ), 0 < k ∧ φ P₁ = k := by
    rcases lt_or_gt_of_ne hP₀ with h | h
    · refine ⟨φ₀.trans (AddEquiv.neg ℤ), (-φ₀ P₁).toNat, by omega, ?_⟩
      change -φ₀ P₁ = _
      omega
    · exact ⟨φ₀, (φ₀ P₁).toNat, by omega, by omega⟩
  obtain ⟨D, hD⟩ := Point.abs_canonicalHeight_sub_naiveHeight_le (W := E)
  have hφ' : ∀ Q : E.Point, Q.canonicalHeight = φ Q ^ 2 * (φ.symm 1).canonicalHeight := fun Q => by
    rw [← Point.canonicalHeight_zsmul, ← map_zsmul, zsmul_one, Int.cast_id, φ.symm_apply_apply]
  refine ⟨(φ.symm 1).canonicalHeight, D, k, φ, ?_, (abs_nonneg _).trans (hD 0), hk, hφ,
    fun {x y} h => ?_⟩
  · refine lt_of_le_of_ne (Point.canonicalHeight_nonneg _) fun h => not_isOfFinAddOrder_P₁ ?_
    rw [← Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder, hφ', ← h, mul_zero]
  · have h₁ := hD (pt h)
    rw [abs_sub_comm, Point.naiveHeight_eq_logHeight₁, hφ', mul_comm] at h₁
    exact h₁

/-! ### Integral coordinates -/

/-- A rational number whose square is an integer is an integer. -/
theorem exists_eq_intCast {q : ℚ} {z : ℤ} (h : q ^ 2 = z) : ∃ c : ℤ, q = c := by
  have h₁ : q.den ^ 2 = 1 := by rw [← Rat.den_pow, h, Rat.den_intCast]
  exact ⟨q.num, ((Rat.den_eq_one_iff q).1 (Nat.pow_eq_one.1 h₁ |>.resolve_right two_ne_zero)).symm⟩

/-- A rational point `(x, y)` of the curve has the form `x = U / B - 2`, `y = C / B²`, where `U`
and `B` are positive and coprime. -/
theorem exists_coords {x y : ℚ} (h : y ^ 2 = x ^ 3 - x + 1) : ∃ (U B : ℕ) (C : ℤ),
    0 < U ∧ 0 < B ∧ U.Coprime B ∧ x + 2 = U / B ∧ y = C / (B : ℚ) ^ 2 := by
  have hB : (0 : ℚ) < x.den := Nat.cast_pos.2 x.den_pos
  have hx : x * x.den = x.num := Rat.mul_den_eq_num x
  obtain ⟨U, hU⟩ : ∃ U : ℕ, (U : ℤ) = x.num + 2 * x.den := by
    refine ⟨(x.num + 2 * x.den).toNat, Int.toNat_of_nonneg ?_⟩
    have h₁ : (0 : ℚ) < x.num + 2 * x.den := by
      rw [← hx]
      nlinarith [neg_three_halves_lt h]
    exact_mod_cast h₁.le
  have hU' : (U : ℚ) = x.num + 2 * x.den := by exact_mod_cast congrArg (Int.cast (R := ℚ)) hU
  obtain ⟨C, hC⟩ : ∃ C : ℤ, y * (x.den : ℚ) ^ 2 = C := by
    refine exists_eq_intCast (z := x.den * (x.num ^ 3 - x.num * x.den ^ 2 + x.den ^ 3)) ?_
    push_cast
    rw [← hx]
    linear_combination (x.den : ℚ) ^ 4 * h
  refine ⟨U, x.den, C, ?_, x.den_pos, ?_, ?_, ?_⟩
  · have h₁ : (0 : ℚ) < U := by
      rw [hU', ← hx]
      nlinarith [neg_three_halves_lt h]
    exact_mod_cast h₁
  · rw [← Nat.isCoprime_iff_coprime, hU]
    obtain ⟨a, b, hab⟩ := Rat.isCoprime_num_den x
    exact ⟨a, b - 2 * a, by linear_combination hab⟩
  · rw [eq_div_iff hB.ne', hU', ← hx]
    ring
  · rw [eq_div_iff (by positivity), hC]

/-- If `(x, y)` is a point of the curve and `x + 2 = U / B` in lowest terms, then `log U` is the
logarithmic height of `x`, up to a bounded error. -/
theorem abs_log_sub_logHeight₁_le {x y : ℚ} (h : y ^ 2 = x ^ 3 - x + 1) {U B : ℕ} (hB : 0 < B)
    (hUB : U.Coprime B) (hx : x + 2 = U / B) :
    B < 2 * U ∧ |Real.log U - Height.logHeight₁ x| ≤ Real.log 3 := by
  have hB' : (0 : ℚ) < B := Nat.cast_pos.2 hB
  have hBU : B < 2 * U := by
    have h₁ : (B : ℚ) < 2 * U := by
      rw [eq_div_iff hB'.ne'] at hx
      nlinarith [neg_three_halves_lt h]
    exact_mod_cast h₁
  have hx' : x = ((U - 2 * B : ℤ) : ℚ) / ((B : ℤ) : ℚ) := by
    push_cast
    rw [sub_div, ← hx, mul_div_cancel_right₀ _ hB'.ne']
    ring
  have hcop : Nat.Coprime (U - 2 * B : ℤ).natAbs (B : ℤ).natAbs := by
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hUB
    exact Int.isCoprime_iff_gcd_eq_one.1 ⟨a, b + 2 * a, by linear_combination hab⟩
  have hnum : x.num = U - 2 * B := by
    rw [hx']
    exact Rat.num_div_eq_of_coprime (by exact_mod_cast hB) hcop
  have hden : (x.den : ℤ) = B := by
    rw [hx']
    exact Rat.den_div_eq_of_coprime (by exact_mod_cast hB) hcop
  refine ⟨hBU, ?_⟩
  rw [Rat.logHeight₁_eq_log_max]
  have h₁ : max x.num.natAbs x.den ≤ 3 * U := by omega
  have h₂ : U ≤ 3 * max x.num.natAbs x.den := by omega
  have h₃ : 0 < max x.num.natAbs x.den := by omega
  generalize max x.num.natAbs x.den = H at *
  have hH : (0 : ℝ) < H := Nat.cast_pos.2 h₃
  have hU : (0 : ℝ) < U := Nat.cast_pos.2 (by omega)
  have h₄ : Real.log H ≤ Real.log 3 + Real.log U := by
    rw [← Real.log_mul three_ne_zero hU.ne']
    exact Real.log_le_log hH (by exact_mod_cast h₁)
  have h₅ : Real.log U ≤ Real.log 3 + Real.log H := by
    rw [← Real.log_mul three_ne_zero hH.ne']
    exact Real.log_le_log hU (by exact_mod_cast h₂)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The equation of the curve in integral coordinates. -/
theorem equation_iff_int {U B C : ℚ} (hB : B ≠ 0) :
    (C / B ^ 2) ^ 2 = (U / B - 2) ^ 3 - (U / B - 2) + 1 ↔
      C ^ 2 = B * ((U - 2 * B) ^ 3 - (U - 2 * B) * B ^ 2 + B ^ 3) := by
  have h : (C / B ^ 2) ^ 2 - ((U / B - 2) ^ 3 - (U / B - 2) + 1) =
      (C ^ 2 - B * ((U - 2 * B) ^ 3 - (U - 2 * B) * B ^ 2 + B ^ 3)) / B ^ 4 := by
    field_simp
  rw [← sub_eq_zero, h, div_eq_zero_iff, or_iff_left (pow_ne_zero 4 hB), sub_eq_zero]

/-- The addition of `(1, 1)` in integral coordinates. -/
theorem add_iff_int {U B C U' B' : ℚ} (hB : B ≠ 0) (hB' : B' ≠ 0) (hD : U - 3 * B ≠ 0) :
    ((C / B ^ 2 - 1) / (U / B - 2 - 1)) ^ 2 - (U / B - 2) - 1 = U' / B' - 2 ↔
      U' * B ^ 2 * (U - 3 * B) ^ 2 = B' * ((C - B ^ 2) ^ 2 - U * B * (U - 3 * B) ^ 2 +
        3 * B ^ 2 * (U - 3 * B) ^ 2) := by
  obtain ⟨D, rfl⟩ : ∃ D, U = D + 3 * B := ⟨U - 3 * B, by ring⟩
  rw [add_sub_cancel_right] at hD ⊢
  have h₁ : (D + 3 * B) / B - 2 - 1 = D / B := by
    field_simp
    ring
  have h : ((C / B ^ 2 - 1) / ((D + 3 * B) / B - 2 - 1)) ^ 2 - ((D + 3 * B) / B - 2) - 1 -
      (U' / B' - 2) =
      (B' * ((C - B ^ 2) ^ 2 - (D + 3 * B) * B * D ^ 2 + 3 * B ^ 2 * D ^ 2) -
        U' * B ^ 2 * D ^ 2) / (B' * B ^ 2 * D ^ 2) := by
    rw [h₁]
    field_simp
    ring
  rw [← sub_eq_zero, h, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero, eq_comm]

/-- The relation "`Q = (U / B - 2, C / B²)` is a rational point of the curve, different from
`(1, 1)` and `(1, -1)`, and `U' / B' - 2` is the `x`-coordinate of `Q + (1, 1)`", where `U / B` and
`U' / B'` are positive fractions in lowest terms. -/
def IsStep (U B : ℕ) (C : ℤ) (U' B' : ℕ) : Prop :=
  (0 < U ∧ U.Coprime B) ∧ (0 < U' ∧ U'.Coprime B') ∧ 0 < B ∧ 0 < B' ∧ (U : ℤ) ≠ 3 * B ∧
    C ^ 2 = B * ((U - 2 * B) ^ 3 - (U - 2 * B) * B ^ 2 + B ^ 3) ∧
    (U' : ℤ) * B ^ 2 * (U - 3 * B) ^ 2 = B' * ((C - B ^ 2) ^ 2 - U * B * (U - 3 * B) ^ 2 +
      3 * B ^ 2 * (U - 3 * B) ^ 2)

/-- **Heights on the curve in terms of natural numbers.** The number `log U` is, up to a bounded
error, a quadratic function of an integer `n`, which is increased by the constant `k` in every step.
Moreover, there is an infinite sequence of steps along which `U` is unbounded. -/
theorem exists_steps : ∃ (c K : ℝ) (k : ℕ), 0 < c ∧ 0 ≤ K ∧ 0 < k ∧
    (∀ {U B : ℕ} {C : ℤ} {U' B' : ℕ}, IsStep U B C U' B' → B < 2 * U ∧ B' < 2 * U' ∧ ∃ n : ℤ,
      |Real.log U - c * n ^ 2| ≤ K ∧ |Real.log U' - c * (n + k) ^ 2| ≤ K) ∧
    ∃ (U B : ℕ → ℕ) (C : ℕ → ℤ), (∀ i, IsStep (U i) (B i) (C i) (U (i + 1)) (B (i + 1))) ∧
      ∀ x : ℕ, ∃ i, x < U i := by
  obtain ⟨c, K, k, φ, hc, hK, hk, hφ, hH⟩ := exists_height
  -- the height estimate for `U` instead of the height
  have hU : ∀ {x y : ℚ} (h : y ^ 2 = x ^ 3 - x + 1) {U B : ℕ}, 0 < B → U.Coprime B →
      x + 2 = U / B → B < 2 * U ∧ |Real.log U - c * φ (pt h) ^ 2| ≤ K + Real.log 3 := by
    intro x y h U B hB hUB hx
    obtain ⟨h₁, h₂⟩ := abs_log_sub_logHeight₁_le h hB hUB hx
    exact ⟨h₁, (abs_sub_le _ (Height.logHeight₁ x) _).trans (by linarith [hH h])⟩
  refine ⟨c, K + Real.log 3, k, hc, by positivity, hk, ?_, ?_⟩
  · rintro U B C U' B' ⟨⟨hU0, hUB⟩, ⟨hU0', hUB'⟩, hB, hB', hne, heq, hadd⟩
    have hBQ : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
    have hBQ' : (B' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hB'.ne'
    have hD : (U : ℚ) - 3 * B ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    have h := (equation_iff_int (U := U) (C := C) hBQ).2 (by exact_mod_cast heq)
    have hx : (U : ℚ) / B - 2 ≠ 1 := fun hx => hD <| by
      field_simp at hx
      linear_combination hx
    obtain ⟨x', y', h', hx', hQ⟩ := pt_add h hx
    rw [(add_iff_int (C := C) (U' := U') hBQ hBQ' hD).2 (by exact_mod_cast hadd)] at hx'
    obtain ⟨h₁, h₂⟩ := hU h hB hUB (by ring)
    obtain ⟨h₁', h₂'⟩ := hU h' hB' hUB' (by rw [hx']; ring)
    refine ⟨h₁, h₁', φ (pt h), h₂, ?_⟩
    rw [← hQ, map_add, hφ] at h₂'
    exact_mod_cast h₂'
  · -- the sequence of the multiples `(i + 2) • P₁`
    have hk' : (0 : ℤ) < k := Int.natCast_pos.2 hk
    have hφQ : ∀ i : ℕ, φ ((i + 2) • P₁) = (i + 2) * k := fun i => by
      rw [map_nsmul, hφ, nsmul_eq_mul]
      push_cast
      rfl
    have hQ : ∀ i : ℕ, ∃ (x y : ℚ) (h : y ^ 2 = x ^ 3 - x + 1),
        (i + 2) • P₁ = pt h ∧ x ≠ 1 := fun i => by
      have h₀ := hφQ i
      obtain ⟨x, y, h, hQ⟩ := exists_eq_pt (Q := (i + 2) • P₁) fun h => by
        rw [h, map_zero] at h₀
        nlinarith
      rw [hQ] at h₀
      refine ⟨x, y, h, hQ, x_ne_one h (fun h₁ => ?_) fun h₁ => ?_⟩
      · rw [h₁, hφ] at h₀
        nlinarith
      · rw [h₁, map_neg, hφ] at h₀
        nlinarith
    choose X Y hXY hQ hX using hQ
    choose U B C hU₀ hB₀ hUB hXU hYC using fun i => exists_coords (hXY i)
    have hX' : ∀ i, X (i + 1) = ((Y i - 1) / (X i - 1)) ^ 2 - X i - 1 := fun i => by
      obtain ⟨x', y', h', hx', hP⟩ := pt_add (hXY i) (hX i)
      rw [← hQ, ← succ_nsmul] at hP
      rw [← hx']
      exact pt_inj ((hQ (i + 1)).symm.trans hP)
    have hXU' : ∀ i, X i = U i / B i - 2 := fun i => by rw [← hXU, add_sub_cancel_right]
    refine ⟨U, B, C, fun i => ?_, fun x => ?_⟩
    · have hBQ : ∀ i, (B i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hB₀ i).ne'
      have hD : (U i : ℚ) - 3 * B i ≠ 0 := fun h => hX i <| by
        rw [hXU', sub_eq_zero.1 h, mul_div_cancel_right₀ _ (hBQ i)]
        norm_num
      have h₁ := hXY i
      have h₂ := hX' i
      rw [hXU', hYC, equation_iff_int (hBQ i)] at h₁
      rw [hXU', hXU', hYC, eq_comm, add_iff_int (hBQ i) (hBQ (i + 1)) hD] at h₂
      exact ⟨⟨hU₀ i, hUB i⟩, ⟨hU₀ _, hUB _⟩, hB₀ i, hB₀ _, by exact_mod_cast sub_ne_zero.1 hD,
        by exact_mod_cast h₁, by exact_mod_cast h₂⟩
    · obtain ⟨i, hi⟩ := exists_nat_gt ((Real.log x + (K + Real.log 3)) / c)
      refine ⟨i, ?_⟩
      have h₁ := (abs_le.1 (hU (hXY i) (hB₀ i) (hUB i) (hXU i)).2).1
      rw [← hQ, hφQ] at h₁
      rw [div_lt_iff₀ hc] at hi
      have h₂ : (i : ℝ) ≤ (((i + 2) * k : ℤ) : ℝ) ^ 2 := by
        have h₃ : (i : ℤ) + 2 ≤ (i + 2) * k := le_mul_of_one_le_right (by positivity) hk'
        have h₄ : (i : ℤ) ≤ ((i + 2) * k) ^ 2 :=
          (by omega : (i : ℤ) ≤ (i + 2) * k).trans (le_self_pow₀ (by omega) two_ne_zero)
        exact_mod_cast h₄
      have h₃ := mul_le_mul_of_nonneg_left h₂ hc.le
      by_contra! h
      have h₄ := Real.log_le_log (Nat.cast_pos.2 (hU₀ i)) (Nat.cast_le (α := ℝ).2 h)
      linarith

end Curve

end P0025
