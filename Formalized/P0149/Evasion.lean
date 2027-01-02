module

public import Formalized.P0149.GoodPairs
public import Formalized.P0149.Adjust

/-!
# The probability of avoiding a prescribed value on an affine hyperplane

For each plane the perturbations lift to translations of the uniform random variable.
Thus their average preserves the probability of escape.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X E Y : Type*} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup E] [Module (ZMod p) E] [AddCommGroup Y] [Module (ZMod p) Y]
  [Finite X] [Finite E] [Finite Y] {T : X →ₗ[ZMod p] E →ₗ[ZMod p] Y}
  (ℓ : E →ₗ[ZMod p] ZMod p) (a : E → Y)


omit [Finite Y] in
theorem avg_steps (T : X →ₗ[ZMod p] E →ₗ[ZMod p] Y) (u : Plane p →ₗ[ZMod p] Y) :
    (avg fun z => freq fun P : steps T u => Escapes ℓ a (T z + u.comp P.val)) =
    freq fun z => Escapes ℓ a (T z) := by
  unfold freq
  rw [avg_comm (fun z (P : steps T u) => flag (Escapes ℓ a (T z + u.comp P.val)))]
  refine Eq.trans (b := avg fun _ : steps T u => freq fun z => Escapes ℓ a (T z))
    (avg_congr ?_) (avg_const _)
  intro P
  obtain ⟨x, hx⟩ := lift_step T u P
  rw [← hx]
  simpa only [freq, map_add] using (freq_translate (fun z => Escapes ℓ a (T z)) x)


theorem Rich.escape_at_plane (h : Rich T) (K : ℕ) (u : Plane p →ₗ[ZMod p] Y) :
    freq (fun z => h.Good ℓ a K u z) * ((p : ℝ) ^ K)⁻¹ ≤
      freq fun z => Escapes ℓ a (T z) := by
  rw [← avg_steps ℓ a T u]
  unfold freq
  rw [← avg_mul]
  apply avg_mono
  intro z
  by_cases hg : h.Good ℓ a K u z
  · rw [show flag (h.Good ℓ a K u z) = 1 by simp [flag, hg], one_mul]
    exact hg.adjust
  · rw [show flag (h.Good ℓ a K u z) = 0 by simp [flag, hg], zero_mul]
    exact avg_nonneg fun _ => flag_nonneg _


/-- The random section avoids an arbitrary target on the hyperplane with probability
strictly greater than the tolerated error. -/
theorem Rich.evasion (h : Rich T) {c K : ℕ}
    (he : finrank (ZMod p) E ≤ finrank (ZMod p) Y + c)
    (hm : 2 * ((c + 6) * (K + 1) + c + 10) ≤ finrank (ZMod p) Y)
    (hK : 8 * p ^ (c + 3) ≤ K) :
    ((p : ℝ) ^ finrank (ZMod p) Y)⁻¹ / 4 < freq fun z => Escapes ℓ a (T z) := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpos : (0 : ℝ) < p := by linarith
  have hk : K ≤ finrank (ZMod p) Y := by nlinarith
  have hγ := h.freq_good ℓ a he hm hK
  rw [freq_prod] at hγ
  calc
    _ < 1 / 2 * ((p : ℝ) ^ K)⁻¹ := by
      have hpow := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (p : ℝ) ^ K)
        (pow_le_pow_right₀ hp hk)
      simp only [one_div] at hpow
      linarith [show 0 < ((p : ℝ) ^ K)⁻¹ by positivity]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hγ (by positivity)).trans ?_
      rw [← avg_mul]
      exact (avg_mono (fun u => h.escape_at_plane ℓ a K u)).trans_eq (avg_const _)

end

end P0149
