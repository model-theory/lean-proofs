module

public import Formalized.P0151.Fourier
public import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.Data.ZMod.Count

/-!
Restricting a function on `ZMod (q * M)` to the progression `r + q * y`.
At a fixed frequency modulo `M`, precisely `q` frequencies contribute.
-/

@[expose] public section

namespace P0151

open ZMod

namespace Thin

/-- The normalization and sign in `hat` give exactly the inverse DFT. -/
lemma dft_hat {N : ℕ} [NeZero N] (a : ZMod N → ℝ) :
    dft (hat a) = fun x => (a x : ℂ) := by
  have h : hat a = dft.symm (fun x => (a x : ℂ)) := by
    ext1 k
    rw [hat, invDFT_apply]
    simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [h, LinearEquiv.apply_symm_apply]

variable {q M : ℕ} [NeZero M] [NeZero (q * M)]

/-- The restricted character has frequency `k` reduced modulo `M`. -/
lemma phase (r : ℕ) (k : ZMod (q * M)) (y j : ZMod M) :
    stdAddChar (-(k * ((r : ZMod (q * M)) + (q : ZMod (q * M)) * (y.val : ZMod (q * M))))) *
        stdAddChar (y * j) =
      stdAddChar (-(k * (r : ZMod (q * M)))) * stdAddChar (y * (j - (k.val : ZMod M))) := by
  have hk : stdAddChar (-(k * ((q : ZMod (q * M)) * (y.val : ZMod (q * M))))) =
      stdAddChar (-(y * (k.val : ZMod M))) := by
    have h := stdAddChar_intCast_natCast_mul (mul_comm q M) (-((y.val : ℤ) * k.val))
    push_cast at h
    rw [natCast_zmod_val, natCast_zmod_val] at h
    convert h using 2
    ring
  rw [mul_add, neg_add, AddChar.map_add_eq_mul, hk, mul_assoc,
    ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg, add_comm (-(y * _))]

/-- Exact formula for every offset and every frequency, with no coprimality condition. -/
lemma hat_progression (r : ℕ) (a : ZMod (q * M) → ℝ) (j : ZMod M) :
    hat (fun y : ZMod M => a ((r : ZMod (q * M)) + (q : ZMod (q * M)) * (y.val : ZMod (q * M)))) j =
      ∑ k : ZMod (q * M), if j = (k.val : ZMod M) then
        stdAddChar (-(k * (r : ZMod (q * M)))) * hat a k else 0 := by
  have hinv (x : ZMod (q * M)) : (a x : ℂ) =
      ∑ k : ZMod (q * M), stdAddChar (-(k * x)) * hat a k := by
    simpa only [dft_apply, smul_eq_mul] using (congrFun (dft_hat a) x).symm
  rw [hat]
  simp_rw [hinv, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp (y : ZMod M) :
      stdAddChar (-(k * ((r : ZMod (q * M)) + (q : ZMod (q * M)) * (y.val : ZMod (q * M))))) *
          hat a k * stdAddChar (y * j) =
        (stdAddChar (-(k * (r : ZMod (q * M)))) * hat a k) *
        stdAddChar (y * (j - (k.val : ZMod M))) := by
    rw [mul_right_comm, phase, mul_right_comm]
  simp_rw [hp, ← Finset.mul_sum, AddChar.sum_mulShift _ (isPrimitive_stdAddChar M),
    ZMod.card, sub_eq_zero]
  split_ifs
  · exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
  · simp

end Thin

/-- Restriction to an arithmetic progression costs a factor of at most `q` in Fourier error. -/
theorem thin_hat {ε : ℝ} (hε : 0 < ε)
    {q M : ℕ} [NeZero M] [NeZero q] [NeZero (q * M)] (r : ℕ)
    (a u : ZMod (q * M) → ℝ)
    (h : ∀ j, ‖hat a j - hat u j‖ ≤ ε / (8 * q)) (j : ZMod M) :
    ‖hat (fun y : ZMod M => a ((r : ZMod (q * M)) + q * (y.val : ZMod (q * M)))) j -
      hat (fun y : ZMod M => u ((r : ZMod (q * M)) + q * (y.val : ZMod (q * M)))) j‖ ≤ ε / 8 := by
  rw [Thin.hat_progression, Thin.hat_progression, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k : ZMod (q * M), if j = (k.val : ZMod M) then ε / (8 * q) else 0 := by
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs
      · rw [← mul_sub, norm_mul, AddChar.norm_apply, one_mul]
        exact h k
      · simp
    _ = ε / 8 := by
      rw [ZMod.sum_comp_natCast_val (Nat.dvd_mul_left M q)
        (fun x => if j = x then ε / (8 * q) else 0), Nat.mul_div_cancel q (NeZero.pos M)]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, nsmul_eq_mul]
      field_simp [NeZero.ne q]

end P0151
