module

public import Formalized.P0151.MajorArcs
public import Formalized.P0151.MinorArcs
public import Formalized.P0151.Geometric
public import Formalized.P0151.PrimeWeight

/-!
# Uniform approximation on all cyclic frequencies

We keep the main term at frequencies whose reduced denominator divides `Q`.
At the other frequencies the prime sum is small, by the minor arc bound or by cancellation
in the geometric sum on a major arc. Removing the prime powers preserves uniformity.
-/

@[expose] public section

namespace P0151
open Filter CircleMethod PaperLib.Goldbach

/-- Every rational frequency has a uniform approximation for fixed Q ∣ N.
Q must include the primes below a cutoff depending only on the tolerance. -/
theorem uniform_mangoldt {η : ℝ} (hη : 0 < η) :
    ∃ W : ℕ, ∀ Q : ℕ, 0 < Q → ContainsSmallPrimes W Q →
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Q ∣ N → ∀ j : ZMod N,
        ‖primeExpSum (N : ℝ) ((j.val : ℝ)/N) / (N : ℂ) - model Q j‖ ≤ η := by
  have hp := half_pos hη
  obtain ⟨W, hW⟩ := exists_nat_gt (1 / (η / 2))
  have hw : 1 ≤ η / 2 * W := by rw [mul_comm]; exact (div_le_iff₀ hp).mp hW.le
  refine ⟨W, fun Q hQ hs => ?_⟩
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Arc.eventually_bound hp, Arc.minor_bound hη,
    hl.eventually (eventually_ge_atTop (Q : ℝ))] with N hmaj hmin hL
  intro hn hd j
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have h1 : 1 ≤ Real.log (N : ℝ) := (show 1 ≤ (Q : ℝ) by exact_mod_cast hQ).trans hL
  rw [div_sub' (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N : ℂ) ≠ 0), norm_div,
    Complex.norm_natCast, div_le_iff₀ hN]
  rw [mul_comm (N : ℂ)]
  by_cases hj : N / Nat.gcd N j.val ∣ Q
  · have hb : ((N / Nat.gcd N j.val : ℕ) : ℝ) ≤ Real.log (N : ℝ) ^ (16 : ℕ) :=
      (Nat.cast_le.mpr (Nat.le_of_dvd hQ hj)).trans (hL.trans (le_self_pow₀ h1 (by decide)))
    simp only [model, ite_eq_left hj]
    exact (Arc.center_bound hmaj j hb).trans
      (mul_le_mul_of_nonneg_right (half_le_self hη.le) hN.le)
  simp only [model, ite_eq_right hj, zero_mul, sub_zero]
  by_cases hx : (j.val : ℝ) / N ∈ majorArcUnion
      ⌊(Real.log (N : ℝ)) ^ (16 : ℕ)⌋₊ ((N : ℝ) / (Real.log (N : ℝ)) ^ (34 : ℕ))
  · obtain ⟨a, b, m, hb, he⟩ := Arc.neighbor_bound hmaj h1 hx
    have hg := small_geom hp hw hQ hs hd j hj hb a m
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hg).trans_eq (by ring))
  apply hmin
  rw [mem_minorArcs_iff]
  exact ⟨⟨by positivity, (div_lt_one hN).mpr (by exact_mod_cast j.val_lt)⟩, hx⟩

theorem uniform_primes (q : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ W : ℕ, ∀ Q : ℕ, 0 < Q → ContainsSmallPrimes W Q →
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Q ∣ N →
        ∃ a : ZMod N → ℝ, (∀ u, 0 ≤ a u) ∧ (∀ u, a u ≠ 0 → q < u.val ∧ u.val.Prime) ∧
          ∀ j, ‖hat a j - model Q j‖ ≤ η := by
  obtain ⟨W, hW⟩ := uniform_mangoldt (half_pos hη)
  refine ⟨W, fun Q hQ hs => ?_⟩
  filter_upwards [hW Q hQ hs, prime_weight q (half_pos hη)] with N hN hp
  intro hn hd
  obtain ⟨a, ha, hu, hf⟩ := hp
  refine ⟨a, ha, hu, fun j => ?_⟩
  rw [← dist_eq_norm]
  exact (dist_triangle _ _ _).trans ((add_le_add
    (show dist _ _ ≤ _ from (dist_eq_norm ..).trans_le (hf j))
    (show dist _ _ ≤ _ from (dist_eq_norm ..).trans_le (hN hd j))).trans_eq (add_halves η))

end P0151
