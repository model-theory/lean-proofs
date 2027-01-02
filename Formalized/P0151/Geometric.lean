module

public import Formalized.P0151.Fourier
public import PaperLib.NumberTheory.Prime.Goldbach.CircleMethodArcs

/-!
# Cancellation at a frequency different from the center of an arc

When the arc denominator divides the model modulus, the geometric sum vanishes at every
other cyclic frequency. Otherwise the Möbius factor vanishes or the totient is large.
-/

@[expose] public section

namespace P0151
open CircleMethod PaperLib.Goldbach

/-- If the phase agrees with the arc center modulo one, its reduced denominator divides b. -/
private lemma denom_dvd_of_integral {N b : ℕ} [NeZero N] (hb : 0 < b)
    (j : ZMod N) (a : ℕ) (m k : ℤ)
    (h : (j.val : ℝ)/N - a/b - m = k) : N / Nat.gcd N j.val ∣ b := by
  have hN := NeZero.pos N
  have hj : N ∣ j.val * b := by
    apply Int.ofNat_dvd.mp
    refine ⟨(k + m) * (b : ℤ) + a, ?_⟩
    apply Int.cast_injective (α := ℝ)
    push_cast
    field_simp at h
    linear_combination h
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_pos_of_pos_left _ hN),
    ← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (dvd_mul_right _ _) hj

/-- The sum over 1 through N vanishes when its ratio is a nontrivial N-th root of unity. -/
theorem geom_vanish {N b : ℕ} [NeZero N] (hb : 0 < b) (hd : b ∣ N) (j : ZMod N)
    (hj : ¬ N / Nat.gcd N j.val ∣ b) (a : ℕ) (m : ℤ) :
    geomExpSum N ((j.val : ℝ)/N - a/b - m) = 0 := by
  let β := (j.val : ℝ)/N - a/b - m
  have hN := NeZero.pos N
  have hne : stdExp β ≠ 1 := by
    intro he
    have h4 := four_mul_distInt_le_norm_stdExp_sub_one β
    rw [he, sub_self, norm_zero] at h4
    have hz : Real.distInt β = 0 := le_antisymm (by linarith) (Real.distInt_nonneg β)
    obtain ⟨k, hk⟩ := Real.distInt_eq_zero_iff.mp hz
    exact hj (denom_dvd_of_integral hb j a m k hk)
  have hpow : stdExp β ^ N = 1 := by
    let c : ℕ := N / b
    have hc : (c : ℝ) = (N : ℝ) / b := Nat.cast_div_charZero hd
    have hm : (N : ℝ) * β = (((j.val : ℤ) - a * (c : ℤ) - N * m : ℤ) : ℝ) := by
      dsimp only [β]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      rw [hc]
      field_simp
    rw [← stdExp_nat_mul, hm, stdExp_intCast]
  have hI : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  change geomExpSum N β = 0
  simp only [geomExpSum_def, hI, stdExp_nat_mul]
  rw [geom_sum_Ico hne (Nat.succ_le_succ (Nat.zero_le N)), pow_succ, hpow,
    one_mul, pow_one, sub_self, zero_div]

/-- An omitted squarefree modulus has a prime divisor above the smoothness bound. -/
private lemma large_totient_of_missing {W Q b : ℕ} (hS : ContainsSmallPrimes W Q)
    (hQ : Q ≠ 0) (hsq : Squarefree b) (hb : ¬ b ∣ Q) :
    W ≤ b.totient := by
  rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff hQ] at hb
  obtain ⟨p, hp, hpQ⟩ := Finset.not_subset.mp hb
  obtain ⟨hp', hpb, hb0⟩ := Nat.mem_primeFactors.mp hp
  have hpW : W < p := by
    by_contra! h
    exact hpQ (Nat.mem_primeFactors.mpr ⟨hp', hS p hp' h, hQ⟩)
  have hle := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hb0))
    (Nat.totient_dvd_of_dvd hpb)
  rw [Nat.totient_prime hp'] at hle
  omega

/-- At frequencies absent from the model, the major arc main term is uniformly small. -/
theorem small_geom {η : ℝ} {N Q W : ℕ} [NeZero N] (hη : 0 < η)
    (hw : 1 ≤ η * W) (hQ : 0 < Q) (hs : ContainsSmallPrimes W Q) (hd : Q ∣ N)
    (j : ZMod N) (hj : ¬ N / Nat.gcd N j.val ∣ Q) {b : ℕ}
    (hb : 0 < b) (a : ℕ) (m : ℤ) :
    ‖((ArithmeticFunction.moebius b : ℂ) / (b.totient : ℂ)) *
      geomExpSum N ((j.val : ℝ)/N - a/b - m)‖ ≤ η * N := by
  by_cases hd' : b ∣ Q
  · rw [geom_vanish hb (hd'.trans hd) j (fun h => hj (h.trans hd')) a m, mul_zero, norm_zero]
    positivity
  rw [norm_mul]
  refine mul_le_mul ?_ (norm_geomExpSum_le _ _) (norm_nonneg _) hη.le
  by_cases hsq : Squarefree b
  · have hφ : (W : ℝ) ≤ b.totient := by
      exact_mod_cast large_totient_of_missing hs hQ.ne' hsq hd'
    have hμ : |(ArithmeticFunction.moebius b : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := b))
    have ht := Nat.totient_pos.mpr hb
    rw [norm_div, Complex.norm_intCast, Complex.norm_natCast,
      div_le_iff₀ (Nat.cast_pos.mpr ht : (0 : ℝ) < b.totient)]
    exact hμ.trans (hw.trans (mul_le_mul_of_nonneg_left hφ hη.le))
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero,
      zero_div, norm_zero]
    exact hη.le

end P0151
