/-
The PaperLib contributors, Apache License 2.0. See PaperLib/LICENSE or the copy in
Formalized/Vendor/PaperLib/LICENSE.
The first two private lemmas below come from PaperLib.
-/
module

public import PaperLib.NumberTheory.Prime.Goldbach.CircleMethodArcs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Pointwise cancellation on the minor arcs

The first two private lemmas are adapted from
PaperLib, <https://github.com/google-deepmind/formal-papers>, commit
`a83cc06f548cf3e81555fba2de928e8d66fbe8e5`,
`PaperLib/NumberTheory/Prime/Goldbach/CircleMethodArcs.lean`, lines 492–592.
The imports and namespace have changed. The original file has no copyright header.
The last lemma turns the estimate into the uniform little-o bound used here.
-/

@[expose] public section

namespace P0151.Arc
open Filter

private lemma eventually_mul_log_pow_le_rpow (c : ℝ) (hc : 0 < c) (k : ℕ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ x : ℝ in Filter.atTop, c * (Real.log x) ^ k ≤ x ^ p := by
  have ho := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hp).bound (inv_pos.mpr hc)
  filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hx0 : 0 ≤ x ^ p := Real.rpow_nonneg (by linarith) p
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hx0] at hx
  calc c * (Real.log x) ^ k
      = c * (Real.log x) ^ (k : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ c * (c⁻¹ * x ^ p) := mul_le_mul_of_nonneg_left hx hc.le
    _ = x ^ p := by field_simp [hc.ne']

private lemma norm_primeExpSum_le_on_minorArcs {N : ℕ}
    (hL3 : 3 ≤ Real.log (N : ℝ))
    (h50 : 3 * (Real.log (N : ℝ)) ^ (50 : ℕ) ≤ (N : ℝ))
    (h8 : (Real.log (N : ℝ)) ^ (8 : ℕ) ≤ (N : ℝ) ^ (1 / 5 : ℝ))
    {α : ℝ}
    (hα : α ∈ CircleMethod.minorArcs
      ⌊(Real.log (N : ℝ)) ^ (16 : ℕ)⌋₊
      ((N : ℝ) / (Real.log (N : ℝ)) ^ (34 : ℕ))) :
    ‖CircleMethod.primeExpSum (N : ℝ) α‖ ≤
      (1200 * (Real.sqrt 2 + 2)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 := by
  set L : ℝ := Real.log (N : ℝ)
  set Q : ℕ := ⌊L ^ (16 : ℕ)⌋₊
  set K : ℝ := (N : ℝ) / L ^ (34 : ℕ)
  have hL_pos : 0 < L := by linarith
  have hL50_pos : 0 < L ^ (50 : ℕ) := by positivity
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h50
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
    have hL50_1 : (1 : ℝ) ≤ L ^ (50 : ℕ) := one_le_pow₀ (by linarith)
    linarith
  have hL16_ge : (2 : ℝ) ≤ L ^ (16 : ℕ) := by
    have : (2 : ℝ) ≤ 3 ^ (16 : ℕ) := by norm_num
    exact this.trans (pow_le_pow_left₀ (by positivity) hL3 16)
  have hQ1 : 1 ≤ Q := Nat.floor_pos.mpr (by linarith)
  have hQ_le : (Q : ℝ) ≤ L ^ (16 : ℕ) := Nat.floor_le (by positivity)
  have hQ_ge : (1 / 2 : ℝ) * L ^ (16 : ℕ) ≤ Q := by
    have hlt := Nat.sub_one_lt_floor (L ^ (16 : ℕ))
    linarith
  have hK_gt : 2 * (Q : ℝ) < K := by
    have h16_50 : 2 * (Q : ℝ) * L ^ (34 : ℕ) < N := by
      calc 2 * (Q : ℝ) * L ^ (34 : ℕ)
          ≤ 2 * L ^ (16 : ℕ) * L ^ (34 : ℕ) := by gcongr
        _ = 2 * L ^ (50 : ℕ) := by ring
        _ < 3 * L ^ (50 : ℕ) := by linarith
        _ ≤ N := h50
    rw [lt_div_iff₀ (by positivity)]
    exact h16_50
  have hminor := CircleMethod.norm_primeExpSum_le_of_mem_minorArcs hN2 hQ1 hK_gt hα
  have h1L : (1 + L) ^ 4 ≤ 16 * L ^ 4 := by
    have h1 : 1 + L ≤ 2 * L := by linarith
    calc (1 + L) ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = 16 * L ^ 4 := by ring
  have hQ_rpow : (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 / L ^ 8 := by
    have hle := Real.rpow_le_rpow_of_nonpos (z := -(1 / 2 : ℝ))
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * L ^ 16) hQ_ge (by norm_num)
    have heq : ((1 / 2 : ℝ) * L ^ (16 : ℕ)) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / L ^ 8 := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast L 16,
        ← Real.rpow_mul hL_pos.le, show ((16 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -((8 : ℕ) : ℝ) by
          norm_num,
        Real.rpow_neg hL_pos.le, Real.rpow_natCast,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
        Real.rpow_neg zero_le_two, inv_inv, Real.sqrt_eq_rpow, div_eq_mul_inv]
      norm_num
    exact hle.trans_eq heq
  have hN45 : (N : ℝ) ^ (4 / 5 : ℝ) ≤ (N : ℝ) / L ^ 8 := by
    have hdiv : (N : ℝ) / (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) / L ^ 8 :=
      div_le_div_of_nonneg_left hN_pos.le (by positivity) h8
    have hpow : (N : ℝ) / (N : ℝ) ^ (1 / 5 : ℝ) = (N : ℝ) ^ (4 / 5 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hN_pos.le, ← Real.rpow_one_add' hN_pos.le (by norm_num)]
      norm_num
    exact hpow ▸ hdiv
  have hNK : (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) ≤ (N : ℝ) / L ^ 8 := by
    have hK_eq : (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) = (N : ℝ) / L ^ 17 := by
      rw [show K = (N : ℝ) / L ^ (34 : ℕ) by rfl,
        Real.div_rpow hN_pos.le (by positivity),
        ← Real.rpow_natCast L 34, ← Real.rpow_mul hL_pos.le,
        show ((34 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← mul_div_assoc, ← Real.rpow_add hN_pos,
        show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hL8_17 : L ^ 8 ≤ L ^ 17 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact hK_eq ▸ div_le_div_of_nonneg_left hN_pos.le (by positivity) hL8_17
  have hsum3 : (N : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (4 / 5 : ℝ) +
      (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) ≤ (Real.sqrt 2 + 2) * (N : ℝ) / L ^ 8 := by
    have h1 : (N : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * (N : ℝ) / L ^ 8 := by
      calc (N : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (N : ℝ) * (Real.sqrt 2 / L ^ 8) := mul_le_mul_of_nonneg_left hQ_rpow hN_pos.le
        _ = Real.sqrt 2 * (N : ℝ) / L ^ 8 := by ring
    calc (N : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (4 / 5 : ℝ) +
          (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)
        ≤ Real.sqrt 2 * (N : ℝ) / L ^ 8 + (N : ℝ) / L ^ 8 + (N : ℝ) / L ^ 8 := by gcongr
      _ = (Real.sqrt 2 + 2) * (N : ℝ) / L ^ 8 := by ring
  calc ‖CircleMethod.primeExpSum (N : ℝ) α‖
      ≤ 75 * (1 + L) ^ 4 * ((N : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) +
          (N : ℝ) ^ (4 / 5 : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) := hminor
    _ ≤ 75 * (16 * L ^ 4) * ((Real.sqrt 2 + 2) * (N : ℝ) / L ^ 8) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1L (by norm_num)) hsum3 (by positivity)
          (by positivity)
    _ = (1200 * (Real.sqrt 2 + 2)) * (N : ℝ) / L ^ 4 := by
        field_simp [hL_pos.ne']
        ring

/-- On the minor arcs the weighted prime sum is uniformly o(N). -/
lemma minor_bound {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ CircleMethod.minorArcs
      ⌊(Real.log (N : ℝ)) ^ (16 : ℕ)⌋₊ ((N : ℝ) / (Real.log (N : ℝ)) ^ (34 : ℕ)),
        ‖CircleMethod.primeExpSum (N : ℝ) α‖ ≤ η * N := by
  let C : ℝ := 1200 * (Real.sqrt 2 + 2)
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ha := (eventually_mul_log_pow_le_rpow 3 (by norm_num) 50 zero_lt_one)
  have hb := (eventually_mul_log_pow_le_rpow 1 one_pos 8 (p := 1 / 5) (by norm_num))
  filter_upwards [hl.eventually (eventually_ge_atTop 3),
    hl.eventually (eventually_ge_atTop (C / η)),
    tendsto_natCast_atTop_atTop.eventually ha, tendsto_natCast_atTop_atTop.eventually hb]
    with N hL hηL h50 h8
  intro α hα
  have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith
  refine (norm_primeExpSum_le_on_minorArcs hL (by simpa using h50)
    (by simpa using h8) hα).trans ?_
  have hL4 : 0 < Real.log (N : ℝ) ^ 4 := pow_pos (by linarith) _
  have hc : C ≤ Real.log (N : ℝ) ^ 4 * η :=
    (div_le_iff₀ hη).mp (hηL.trans (le_self_pow₀ hL1 (by decide)))
  rw [div_le_iff₀ hL4]
  calc
    C * N ≤ Real.log (N : ℝ) ^ 4 * η * N := by gcongr
    _ = η * N * Real.log (N : ℝ) ^ 4 := by ring

end P0151.Arc
