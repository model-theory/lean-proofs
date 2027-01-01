module

public import Mathlib.Analysis.Normed.Group.Real
public import Formalized.Common.Rounded.Basic

/-!
# Rounded positions on the line

* `Rounded.helly_real`: Helly's theorem for finitely many closed intervals.
* `Rounded.line`: the positions are the real numbers, and the colours of precision `k` are the
  multiples of `2 * rad k`. A structure may have any number of components.
-/

@[expose] public noncomputable section

namespace Rounded

/-- **Helly's theorem on the line.** If any two of finitely many closed intervals meet, then all of
them have a common point. The intervals are given by their centres `c i` and their radii `ρ i`. -/
theorem helly_real {ι : Type*} (s : Finset ι) (c ρ : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, |c i - c j| ≤ ρ i + ρ j) : ∃ p, ∀ i ∈ s, |p - c i| ≤ ρ i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp⟩
  -- the largest left end of the intervals lies in all of them
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => c i - ρ i) hs
  refine ⟨c j - ρ j, fun i hi => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [hmax i hi]
  · linarith [(abs_le.1 (h i hi j hj)).1]

/-- Positions on the line. The colours of precision `k` are the multiples of `2 * rad k`. -/
def line : Rounding ℝ fun _ => ℤ where
  val k := (AddMonoidHom.mulRight (2 * rad k)).comp (Int.castAddHom ℝ)
  exists_round k s := by
    have hk := rad_pos k
    refine ⟨round (s / (2 * rad k)), ?_⟩
    have h := abs_sub_round (s / (2 * rad k))
    have hs : s - round (s / (2 * rad k)) * (2 * rad k) =
        (s / (2 * rad k) - round (s / (2 * rad k))) * (2 * rad k) := by
      field_simp
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom,
      AddMonoidHom.coe_mulRight, Real.norm_eq_abs]
    rw [hs, abs_mul, abs_of_pos (by positivity : 0 < 2 * rad k)]
    nlinarith
  two_rad_le k g hg := by
    have hk := rad_pos k
    have h : (1 : ℝ) ≤ |(g : ℝ)| := by exact_mod_cast Int.one_le_abs hg
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom,
      AddMonoidHom.coe_mulRight, Real.norm_eq_abs]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * rad k)]
    nlinarith
  finite_ball k r := by
    have hk := rad_pos k
    refine (Set.finite_Icc (-⌈r / (2 * rad k)⌉) ⌈r / (2 * rad k)⌉).subset fun g hg => ?_
    simp only [Set.mem_ofPred_eq, AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom,
      AddMonoidHom.coe_mulRight, Real.norm_eq_abs] at hg
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * rad k), ← le_div_iff₀ (by positivity)] at hg
    have h : |g| ≤ ⌈r / (2 * rad k)⌉ := by
      exact_mod_cast hg.trans (Int.le_ceil _)
    exact abs_le.1 h
  helly s c ρ _ h := helly_real s c ρ h
  conn := False
  finite_of_conn := False.elim

@[simp]
theorem line_val (k : ℕ) (g : ℤ) : line.val k g = g * (2 * rad k) := rfl

@[simp]
theorem line_conn : line.conn ↔ False := Iff.rfl

end Rounded
