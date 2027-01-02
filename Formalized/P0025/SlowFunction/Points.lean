module

public import Formalized.P0025.CurvePoints

/-!
# P0025: the numerators of the points of the curve

The group of the rational points of the curve `y² = x³ - x + 1` is isomorphic to `ℤ`. For a natural
number `n` let `u n` be the numerator of `x + 2`, where `x` is the first coordinate of the point
with the number `n`. The point `(1, 1)` has some number `k > 0`.

`P0025.Curve.exists_numerators`: `log (u n)` is `c n²` up to a bounded error, for large `n` the
sequence `u n` is strictly increasing, and for large `x` the pairs `(U, U')` of numerators of two
points `Q` and `Q + (1, 1)` with `U ≤ x < U'` are exactly the pairs `(u n, u (n + k))` with
`u n ≤ x < u (n + k)`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace P0025

namespace Curve

/-- Two positive fractions in lowest terms that are equal have the same numerator. -/
theorem numerator_unique {U B U' B' : ℕ} (hB : 0 < B) (hB' : 0 < B') (h : U.Coprime B)
    (h' : U'.Coprime B') (heq : (U : ℚ) / B = U' / B') : U = U' := by
  have := (Rat.div_int_inj (a := U) (b := B) (c := U') (d := B') (by exact_mod_cast hB)
    (by exact_mod_cast hB') (by simpa using h) (by simpa using h')
    (by push_cast; exact heq)).1
  exact_mod_cast this

/-- A step gives two points of the curve whose difference is `(1, 1)`. -/
theorem IsStep.exists_points {U B : ℕ} {C : ℤ} {U' B' : ℕ} (h : IsStep U B C U' B') :
    ∃ (x y : ℚ) (h : y ^ 2 = x ^ 3 - x + 1) (x' y' : ℚ) (h' : y' ^ 2 = x' ^ 3 - x' + 1),
      x + 2 = U / B ∧ x' + 2 = U' / B' ∧ pt h + P₁ = pt h' := by
  obtain ⟨⟨hU0, hUB⟩, ⟨hU0', hUB'⟩, hB, hB', hne, heq, hadd⟩ := h
  have hBQ : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  have hBQ' : (B' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hB'.ne'
  have hD : (U : ℚ) - 3 * B ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
  have h := (equation_iff_int (U := U) (C := C) hBQ).2 (by exact_mod_cast heq)
  have hx : (U : ℚ) / B - 2 ≠ 1 := fun hx => hD <| by
    field_simp at hx
    linear_combination hx
  obtain ⟨x', y', h', hx', hQ⟩ := pt_add h hx
  rw [(add_iff_int (C := C) (U' := U') hBQ hBQ' hD).2 (by exact_mod_cast hadd)] at hx'
  exact ⟨_, _, h, x', y', h', by ring, by rw [hx']; ring, hQ⟩

/-- Two points of the curve whose difference is `(1, 1)` give a step. -/
theorem isStep_of_points {x y x' y' : ℚ} {h : y ^ 2 = x ^ 3 - x + 1}
    {h' : y' ^ 2 = x' ^ 3 - x' + 1} (hx : x ≠ 1) (hQ : pt h + P₁ = pt h') {U B : ℕ} {C : ℤ}
    {U' B' : ℕ} (hU : 0 < U) (hB : 0 < B) (hUB : U.Coprime B) (hxU : x + 2 = U / B)
    (hyC : y = C / (B : ℚ) ^ 2) (hU' : 0 < U') (hB' : 0 < B') (hUB' : U'.Coprime B')
    (hxU' : x' + 2 = U' / B') : IsStep U B C U' B' := by
  have hBQ : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  have hBQ' : (B' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hB'.ne'
  have hxU₀ : x = U / B - 2 := by rw [← hxU, add_sub_cancel_right]
  have hxU₀' : x' = U' / B' - 2 := by rw [← hxU', add_sub_cancel_right]
  have hD : (U : ℚ) - 3 * B ≠ 0 := fun h => hx <| by
    rw [hxU₀, sub_eq_zero.1 h, mul_div_cancel_right₀ _ hBQ]
    norm_num
  obtain ⟨x₁, y₁, h₁, hx₁, hP⟩ := pt_add h hx
  have h₂ : x' = ((y - 1) / (x - 1)) ^ 2 - x - 1 := by
    rw [← hx₁]
    exact pt_inj (hQ.symm.trans hP)
  have h₃ := h
  rw [hxU₀, hyC, equation_iff_int hBQ] at h₃
  rw [hxU₀, hxU₀', hyC, eq_comm, add_iff_int hBQ hBQ' hD] at h₂
  exact ⟨⟨hU, hUB⟩, ⟨hU', hUB'⟩, hB, hB', by exact_mod_cast sub_ne_zero.1 hD,
    by exact_mod_cast h₃, by exact_mod_cast h₂⟩

/-- The numerators of the points of the curve. -/
theorem exists_numerators : ∃ (c K : ℝ) (k N : ℕ) (u : ℕ → ℕ), 0 < c ∧ 0 ≤ K ∧ 0 < k ∧
    (∀ n, N ≤ n → 0 < u n ∧ |Real.log (u n) - c * n ^ 2| ≤ K) ∧
    (∀ n, N ≤ n → u n < u (n + 1)) ∧
    (∀ n, N ≤ n → ∃ B C B', IsStep (u n) B C (u (n + k)) B') ∧
    ∃ X₁ : ℕ, ∀ {U B : ℕ} {C : ℤ} {U' B' x : ℕ}, X₁ ≤ x → IsStep U B C U' B' → U ≤ x → x < U' →
      ∃ n, N ≤ n ∧ U = u n ∧ U' = u (n + k) := by
  obtain ⟨c, K₀, k, φ, hc, hK₀, hk, hφ, hH⟩ := exists_height
  set K := K₀ + Real.log 3 with hKdef
  have hK : 0 ≤ K := by positivity
  -- the height estimate for the numerators instead of the height
  have hU : ∀ {x y : ℚ} (h : y ^ 2 = x ^ 3 - x + 1) {U B : ℕ}, 0 < B → U.Coprime B →
      x + 2 = U / B → |Real.log U - c * φ (pt h) ^ 2| ≤ K := by
    intro x y h U B hB hUB hx
    obtain ⟨-, h₂⟩ := abs_log_sub_logHeight₁_le h hB hUB hx
    exact (abs_sub_le _ (Height.logHeight₁ x) _).trans (by linarith [hH h])
  -- the coordinates of the point with the number `n + 1`
  have hpt (n : ℕ) : ∃ (x y : ℚ) (h : y ^ 2 = x ^ 3 - x + 1) (U B : ℕ) (C : ℤ),
      φ (pt h) = n + 1 ∧ 0 < U ∧ 0 < B ∧ U.Coprime B ∧ x + 2 = U / B ∧ y = C / (B : ℚ) ^ 2 := by
    obtain ⟨x, y, h, hQ⟩ := exists_eq_pt (Q := φ.symm (n + 1)) fun h => by
      have := congrArg φ h
      rw [φ.apply_symm_apply, map_zero] at this
      omega
    obtain ⟨U, B, C, h₁, h₂, h₃, h₄, h₅⟩ := exists_coords h
    exact ⟨x, y, h, U, B, C, by rw [← hQ, φ.apply_symm_apply], h₁, h₂, h₃, h₄, h₅⟩
  choose X Y hXY U B C hφX hU₀ hB₀ hUB hXU hYC using hpt
  obtain ⟨N, hN⟩ := exists_nat_gt (K / c + k + 1)
  rw [← sub_pos] at hN
  -- the sequence `u n` for `n ≥ 1`
  have hlog (n : ℕ) : |Real.log (U n) - c * (n + 1) ^ 2| ≤ K := by
    have := hU (hXY n) (hB₀ n) (hUB n) (hXU n)
    rw [hφX] at this
    exact_mod_cast this
  have hstep (n : ℕ) (hn : k ≤ n) : IsStep (U n) (B n) (C n) (U (n + k)) (B (n + k)) := by
    have hx : X n ≠ 1 := x_ne_one (hXY n)
      (fun h => by have := hφX n; rw [h, hφ] at this; omega)
      fun h => by have := hφX n; rw [h, map_neg, hφ] at this; omega
    refine isStep_of_points (h := hXY n) (h' := hXY (n + k)) hx (φ.injective ?_) (hU₀ n) (hB₀ n)
      (hUB n) (hXU n) (hYC n) (hU₀ _) (hB₀ _) (hUB _) (hXU _)
    rw [map_add, hφX, hφX, hφ]
    push_cast
    ring
  refine ⟨c, K, k, N + 1, fun n => U (n - 1), hc, hK, hk, fun n hn => ?_, fun n hn => ?_,
    fun n hn => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨hU₀ _, by simpa using hlog n⟩
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h₁ := abs_le.1 (hlog n)
    have h₂ := abs_le.1 (hlog (n + 1))
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    have h₃ : K < c * n := by
      rw [← div_lt_iff₀' hc]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h₄ : Real.log (U n) < Real.log (U (n + 1)) := by
      push_cast at h₂
      nlinarith [h₁.2, h₂.1]
    exact_mod_cast (Real.log_lt_log_iff (Nat.cast_pos.2 (hU₀ _)) (Nat.cast_pos.2 (hU₀ _))).1 h₄
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hkN : k ≤ N := by
      have : (k : ℝ) ≤ N := by
        have : 0 ≤ K / c := div_nonneg hK hc.le
        linarith
      exact_mod_cast this
    refine ⟨B n, C n, B (n + k), ?_⟩
    change IsStep (U n) (B n) (C n) (U (n + 1 + k - 1)) (B (n + k))
    rw [show n + 1 + k - 1 = n + k by omega]
    exact hstep n (by omega)
  · -- all steps `U ≤ x < U'` for large `x`
    obtain ⟨X₁, hX₁⟩ := exists_nat_gt (Real.exp (c * (N + 2 * k + 2) ^ 2 + K))
    refine ⟨X₁, fun {V D E V' D' x} hx hst hVx hxV => ?_⟩
    obtain ⟨x₀, y₀, h₀, x₁, y₁, h₁, hxV₀, hxV₁, hadd⟩ := hst.exists_points
    obtain ⟨⟨hV0, hVD⟩, ⟨hV0', hVD'⟩, hD, hD', -⟩ := hst
    have e₀ := abs_le.1 (hU h₀ hD hVD hxV₀)
    have e₁ := abs_le.1 (hU h₁ hD' hVD' hxV₁)
    have hz : φ (pt h₁) = φ (pt h₀) + k := by rw [← hadd, map_add, hφ]
    rw [hz] at e₁
    generalize hzdef : φ (pt h₀) = z at *
    -- the number `z` is large
    have hlogV : Real.log V ≤ Real.log V' :=
      Real.log_le_log (Nat.cast_pos.2 hV0) (by exact_mod_cast hVx.trans hxV.le)
    have hbig : c * (N + 2 * k + 2) ^ 2 + K < Real.log V' := by
      rw [Real.lt_log_iff_exp_lt (Nat.cast_pos.2 hV0')]
      exact hX₁.trans_le (by exact_mod_cast hx.trans hxV.le)
    push_cast at e₁
    have hkpos : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hN' : K < c * N := by
      rw [← div_lt_iff₀' hc]
      linarith
    have h₂ : ((N : ℝ) + 2 * k + 2) ^ 2 < (z + k) ^ 2 := by
      have := e₁.2
      by_contra! hle
      nlinarith [mul_le_mul_of_nonneg_left hle hc.le]
    -- `z` is not very negative, because `log V ≤ log V'`
    have h₃ : -(2 * K) ≤ c * (2 * k * z + k ^ 2) := by nlinarith [e₀.1, e₁.2]
    have h₄ : (N : ℝ) + k + 2 ≤ z := by
      have hNk : (0 : ℝ) ≤ N + 2 * k + 2 := by positivity
      have h₅ := sq_lt_sq.1 h₂
      rw [abs_of_nonneg hNk] at h₅
      rcases lt_abs.1 h₅ with h₆ | h₆
      · linarith
      · exfalso
        have h₇ : (z : ℝ) ≤ -(N + 3 * k + 2) := by linarith
        have h₈ := mul_le_mul_of_nonneg_left h₇ (by positivity : (0 : ℝ) ≤ 2 * k)
        have h₉ : (0 : ℝ) ≤ (k - 1) * N := mul_nonneg (by linarith) (Nat.cast_nonneg N)
        have h₁₀ : 2 * k * z + k ^ 2 ≤ -(2 * N : ℝ) := by nlinarith
        have h₁₁ := mul_le_mul_of_nonneg_left h₁₀ hc.le
        linarith
    have h₅ : (N : ℤ) + k + 2 ≤ z := by exact_mod_cast h₄
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) + 1 = z := ⟨(z - 1).toNat, by omega⟩
    refine ⟨n + 1, by omega, ?_, ?_⟩
    · have hP : pt h₀ = pt (hXY n) := φ.injective (by rw [hzdef, hφX, hn])
      change V = U n
      refine numerator_unique hD (hB₀ n) hVD (hUB n) ?_
      rw [← hxV₀, ← hXU, pt_inj hP]
    · have hP : pt h₁ = pt (hXY (n + k)) := φ.injective (by
        rw [hz, hφX, ← hn]; push_cast; ring)
      change V' = U (n + 1 + k - 1)
      rw [show n + 1 + k - 1 = n + k by omega]
      refine numerator_unique hD' (hB₀ _) hVD' (hUB _) ?_
      rw [← hxV₁, ← hXU, pt_inj hP]

end Curve

end P0025
