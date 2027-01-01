module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Formalized.Common.Rounded.Line

/-!
# Rounded positions on the circle

* `Rounded.circle`: the positions are the elements of the circle `ℝ/ℤ`, and the colours of precision
  `k` are the multiples of `2 * rad k = 1 / 2 ^ (k + 4)`. They form a cyclic group with
  `2 ^ (k + 4)` elements. All points of a structure are in one component.
* `Rounded.exists_lift`: every element of `ℝ/ℤ` is the class of a real number whose absolute value
  is the norm of the element. This reduces Helly's theorem for small arcs to the one for intervals.
-/

@[expose] public noncomputable section

namespace Rounded

/-- Every element of the circle is the class of a real number whose absolute value is the norm of
the element. -/
theorem exists_lift (x : UnitAddCircle) : ∃ a : ℝ, (a : UnitAddCircle) = x ∧ |a| = ‖x‖ := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    refine ⟨y - round y, ?_, UnitAddCircle.norm_eq.symm⟩
    rw [AddCircle.coe_sub, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff 1).2 ⟨round y, by simp⟩

/-- The norm of the class of a real number is at most the absolute value of the number. -/
theorem norm_coe_le_abs (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  simpa [UnitAddCircle.norm_eq] using round_le x 0

/-- Every element of the circle is close to a multiple of `1 / N`. -/
theorem exists_norm_sub_toAddCircle_le (N : ℕ) [NeZero N] (s : UnitAddCircle) :
    ∃ g : ZMod N, ‖s - ZMod.toAddCircle g‖ ≤ 1 / N / 2 := by
  obtain ⟨y, rfl, -⟩ := exists_lift s
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  refine ⟨(round (y * N) : ℤ), ?_⟩
  rw [ZMod.toAddCircle_intCast, ← AddCircle.coe_sub]
  refine (norm_coe_le_abs _).trans ?_
  rw [show y - round (y * N) / N = (y * N - round (y * N)) / N by field_simp, abs_div,
    abs_of_pos hN, div_right_comm]
  exact div_le_div_of_nonneg_right (abs_sub_round _) hN.le

/-- A nonzero multiple of `1 / N` is at least `1 / N` away from `0`. -/
theorem one_div_le_norm_toAddCircle {N : ℕ} [NeZero N] {g : ZMod N} (hg : g ≠ 0) :
    1 / (N : ℝ) ≤ ‖ZMod.toAddCircle g‖ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h₀ : N • ZMod.toAddCircle g = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]
  have h₁ := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, NeZero.pos N, h₀⟩) (by simpa using hg)
  have h₂ : (addOrderOf (ZMod.toAddCircle g) : ℝ) ≤ N :=
    Nat.cast_le.2 (addOrderOf_le_of_nsmul_eq_zero (NeZero.pos N) h₀)
  rw [nsmul_eq_mul] at h₁
  rw [div_le_iff₀' hN]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

/-- The constant `2 * rad k` is `1 / N` for `N = 2 ^ (k + 4)`. -/
theorem two_mul_rad (k : ℕ) : 2 * rad k = 1 / ((2 ^ (k + 4) : ℕ) : ℝ) := by
  unfold rad
  push_cast
  rw [pow_succ (1 / 2 : ℝ), one_div_pow]
  ring

/-- Positions on the circle `ℝ/ℤ`. The colours of precision `k` are the multiples of
`2 * rad k = 1 / 2 ^ (k + 4)`. -/
def circle : Rounding UnitAddCircle fun k => ZMod (2 ^ (k + 4)) where
  val k := ZMod.toAddCircle
  exists_round k s := by
    obtain ⟨g, hg⟩ := exists_norm_sub_toAddCircle_le (2 ^ (k + 4)) s
    exact ⟨g, by linarith [two_mul_rad k]⟩
  two_rad_le k g hg := (two_mul_rad k).trans_le (one_div_le_norm_toAddCircle hg)
  finite_ball k r := Set.toFinite _
  helly s c ρ hρ h := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · exact ⟨0, by simp⟩
    -- all centres are near `c i₀`, so the arcs correspond to intervals around the numbers `a i`
    choose a ha ha' using fun i => exists_lift (c i - c i₀)
    have h₀ : ∀ i ∈ s, |a i| ≤ 1 / 8 := fun i hi => by
      rw [ha']
      linarith [h i hi i₀ hi₀, hρ i hi, hρ i₀ hi₀, rad_zero]
    obtain ⟨p, hp⟩ := helly_real s a ρ fun i hi j hj => by
      have h₁ : ((a i - a j : ℝ) : UnitAddCircle) = c i - c j := by
        rw [AddCircle.coe_sub, ha, ha, sub_sub_sub_cancel_right]
      have h₂ : |a i - a j| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_one]
        linarith [abs_sub (a i) (a j), h₀ i hi, h₀ j hj]
      rw [← (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 h₂, h₁]
      exact h i hi j hj
    refine ⟨c i₀ + p, fun i hi => ?_⟩
    rw [show c i₀ + (p : UnitAddCircle) - c i = ((p - a i : ℝ) : UnitAddCircle) by
      rw [AddCircle.coe_sub, ha]; abel]
    exact (norm_coe_le_abs _).trans (hp i hi)
  conn := True
  finite_of_conn _ k := inferInstance

@[simp]
theorem circle_val (k : ℕ) (g : ZMod (2 ^ (k + 4))) : circle.val k g = ZMod.toAddCircle g := rfl

@[simp]
theorem circle_conn : circle.conn ↔ True := Iff.rfl

end Rounded
