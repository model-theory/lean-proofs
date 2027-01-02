module

public import Formalized.P0151.Fourier

/-!
A Fourier bound on cyclic shifts gives the weighted overlap estimate on every subset.
-/

@[expose] public section

namespace P0151
noncomputable section
open Finset ZMod

variable {M : ℕ} [NeZero M]

/-- Squared modulus of an unnormalized Fourier coefficient of the indicator of B. -/
private def energy (B : Finset (ZMod M)) (j : ZMod M) : ℝ :=
  ‖∑ x ∈ B, stdAddChar (x * j)‖ ^ 2

private lemma energy_cast (B : Finset (ZMod M)) (j : ZMod M) :
    (energy B j : ℂ) = ∑ x ∈ B, ∑ y ∈ B, stdAddChar (-((y - x) * j)) := by
  rw [energy, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
  simp only [mul_sum, sub_mul, neg_sub]
  simp only [sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj]

private lemma energy_zero (B : Finset (ZMod M)) :
    energy B 0 = (B.card : ℝ) ^ 2 := by
  simp [energy, AddChar.map_zero_eq_one]

private lemma energy_sum (B : Finset (ZMod M)) :
    ∑ j, energy B j = (M : ℝ) * B.card := by
  have orth (x y : ZMod M) : (∑ j, stdAddChar (-((y - x) * j))) =
      if x = y then (M : ℂ) else 0 := by
    by_cases h : x = y
    · simp [h, AddChar.map_zero_eq_one, ZMod.card]
    · rw [ite_eq_right h]
      simp only [← neg_mul, neg_sub]
      exact AddChar.sum_eq_zero_of_ne_one
        (ZMod.isPrimitive_stdAddChar M (sub_ne_zero.mpr h))
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_natCast]
  simp_rw [energy_cast]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ B, (M : ℂ) := by
      refine sum_congr rfl fun x hx => ?_
      rw [sum_comm]
      simp_rw [orth]
      exact sum_ite_eq_of_mem B x (fun _ => (M : ℂ)) hx
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

private lemma hat_inv (b : ZMod M → ℝ) (d : ZMod M) :
    (b d : ℂ) = ∑ j, hat b j * stdAddChar (-(d * j)) := by
  have hhat : hat b = ZMod.dft.symm (fun u => (b u : ℂ)) := by
    funext j
    simp only [hat, ZMod.invDFT_apply, smul_eq_mul, div_eq_inv_mul, mul_comm (stdAddChar _)]
  rw [hhat]
  simpa only [ZMod.dft_apply, smul_eq_mul, mul_comm _ d, mul_comm (stdAddChar _)] using
    (congrFun (ZMod.dft.apply_symm_apply (fun u => (b u : ℂ))) d).symm

private lemma overlap_pairs (b : ZMod M → ℝ) (B : Finset (ZMod M)) :
    (∑ d, b d * ((B.filter fun x => x + d ∈ B).card : ℝ)) =
      ∑ x ∈ B, ∑ y ∈ B, b (y-x) := by
  have hx (x : ZMod M) : (∑ d, if x + d ∈ B then b d else 0) = ∑ y ∈ B, b (y-x) := by
    rw [← Fintype.sum_ite_mem B (fun y => b (y-x))]
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun d => ?_
    change (if x + d ∈ B then b d else 0) = if x + d ∈ B then b (x + d-x) else 0
    rw [add_sub_cancel_left]
  simp_rw [← hx]
  rw [sum_comm (s := B)]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

private lemma overlap_fourier (b : ZMod M → ℝ) (B : Finset (ZMod M)) :
    (∑ d, b d * ((B.filter fun x => x + d ∈ B).card : ℝ)) =
      ∑ j, (hat b j).re * energy B j := by
  have hc : (↑(∑ x ∈ B, ∑ y ∈ B, b (y-x)) : ℂ) =
      ∑ j, hat b j * (energy B j : ℂ) := by
    simp_rw [Complex.ofReal_sum, hat_inv b, energy_cast, mul_sum]
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [overlap_pairs]
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.re_mul_ofReal] using
    congrArg Complex.re hc

private lemma hat_zero_re (b : ZMod M → ℝ) :
    (hat b 0).re = (∑ y, b y) / M := by
  suffices h : hat b 0 = (↑((∑ y, b y) / M) : ℂ) by
    rw [h, Complex.ofReal_re]
  simp only [hat, mul_zero, AddChar.map_zero_eq_one, mul_one, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast]

private lemma overlap_lower_bound {ε : ℝ} (hε : 0 < ε) (b : ZMod M → ℝ)
    (hpos : 0 < ∑ y, b y)
    (hs : ∀ j : ZMod M, j ≠ 0 → ‖hat b j‖ ≤ ε * ((∑ y, b y) / M))
    (B : Finset (ZMod M)) :
    ((B.card : ℝ) ^ 2 / M - ε * B.card) * (∑ y, b y) ≤
      ∑ d, b d * ((B.filter fun x => x + d ∈ B).card : ℝ) := by
  let μ := (∑ y, b y) / M
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hμ : 0 < μ := div_pos hpos hM
  have hpt (j : ZMod M) :
      (if j = 0 then μ else 0) - ε * μ ≤ (hat b j).re := by
    by_cases hj : j = 0
    · subst j
      rw [ite_eq_left rfl, hat_zero_re]
      exact sub_le_self _ (mul_pos hε hμ).le
    · rw [ite_eq_right hj, zero_sub]
      exact neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (hs j hj))
  rw [overlap_fourier]
  calc
    _ = ∑ j : ZMod M, ((if j = 0 then μ else 0) - ε * μ) * energy B j := by
      simp only [sub_mul, ite_mul, zero_mul, sum_sub_distrib]
      rw [sum_ite_eq_of_mem' _ _ (fun j => μ * energy B j) (mem_univ _), ← mul_sum,
        energy_sum, energy_zero]
      dsimp [μ]
      field_simp
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hpt j) (sq_nonneg _)

/-- Normalize a nonnegative weight supported on good shifts to obtain the overlap estimate. -/
theorem overlap_of_hat {M q r : ℕ} [NeZero M] {ε : ℝ} (hε : 0 < ε)
    (b : ZMod M → ℝ) (hn : ∀ d, 0 ≤ b d)
    (hg : ∀ d, b d ≠ 0 → PrimeShift (q := q) (M := M) r d.val)
    (hpos : 0 < ∑ y, b y)
    (hs : ∀ j : ZMod M, j ≠ 0 → ‖hat b j‖ ≤ ε * ((∑ y, b y) / M)) :
    Overlap (M := M) q r ε := by
  refine ⟨fun d => b d / (∑ y, b y), fun d => div_nonneg (hn d) hpos.le, ?_, ?_, ?_⟩
  · rw [← sum_div, div_self hpos.ne']
  · intro d hd
    exact hg d fun hb => hd (by simp only [hb, zero_div])
  · intro B
    simp_rw [div_mul_eq_mul_div, ← sum_div]
    exact (le_div_iff₀ hpos).mpr (overlap_lower_bound hε b hpos hs B)

/-- Restrict the prime weight to a progression and apply the local model's estimate. -/
theorem overlap_of_local_model {ε : ℝ} (hε : 0 < ε) {M q r : ℕ}
    [NeZero M] [NeZero q] [NeZero (q * M)]
    (a : ZMod (q * M) → ℝ) (ha : ∀ u, 0 ≤ a u)
    (hs : ∀ u, a u ≠ 0 → q < u.val ∧ u.val.Prime)
    (h : let b : ZMod M → ℝ := fun y => a ((r : ZMod (q * M)) + q * (y.val : ZMod (q * M)))
         0 < (∑ y, b y) ∧ ∀ j : ZMod M, j ≠ 0 → ‖hat b j‖ ≤ ε * ((∑ y, b y) / M)) :
    Overlap (M := M) q r ε := by
  refine overlap_of_hat hε _ (fun _ => ha _) ?_ h.1 h.2
  intro d hd
  let u := (r : ZMod (q * M)) + q * (d.val : ZMod (q * M))
  obtain ⟨hqu, hu⟩ := hs u hd
  refine ⟨u.val, hu, hqu, u.val_lt.le, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul]

end
end P0151
