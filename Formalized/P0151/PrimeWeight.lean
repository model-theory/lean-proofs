module

public import Formalized.P0151.Fourier
public import PaperLib.NumberTheory.Analytic.PrimeExpSum
public import Mathlib.NumberTheory.Chebyshev

/-!
Passing from the von Mangoldt exponential sum to weights supported on
primes greater than a fixed cutoff. The error bound is independent of the frequency.
-/

@[expose] public section

namespace P0151

open Chebyshev Filter Finset
open ArithmeticFunction hiding log id

namespace Weight

variable {N : ℕ} [NeZero N]

/-- In the interval `(0, N]`, the residue zero is represented by `N`. -/
lemma sum_Ioc (f : ZMod N → ℂ) :
    ∑ u, f u = ∑ n ∈ Ioc 0 N, f (n : ZMod N) := by
  symm
  refine sum_bij' (fun n _ => (n : ZMod N)) (fun u _ => (u-1).val + 1)
    (fun _ _ => mem_univ _) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    exact mem_Ioc.mpr ⟨Nat.succ_pos _, (u-1).val_lt⟩
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Ioc.mp hn
    rw [← Nat.cast_one (R := ZMod N), ← Nat.cast_sub hn₁,
      ZMod.val_natCast_of_lt (by omega), Nat.sub_add_cancel hn₁]
  · intro u _
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, sub_add_cancel]

lemma exp_sum (j : ZMod N) :
    CircleMethod.primeExpSum (N : ℝ) ((j.val : ℝ)/N) =
      ∑ n ∈ Ioc 0 N, (Λ n : ℂ) * ZMod.stdAddChar ((n : ZMod N) * j) := by
  rw [CircleMethod.primeExpSum_def, Nat.floor_natCast,
    show Icc 1 N = Ioc 0 N from Icc_succ_left_eq_Ioc 0 N]
  refine sum_congr rfl fun n _ => ?_
  congr 1
  have h := CircleMethod.stdExp_div_eq_stdAddChar (q := N) ((n : ℤ) * j.val)
  simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_div_assoc] using h

noncomputable def weight (q : ℕ) (u : ZMod N) : ℝ :=
  if q < u.val ∧ u.val.Prime then Λ u.val else 0

omit [NeZero N] in
lemma weight_nonneg (q : ℕ) (u : ZMod N) : 0 ≤ weight q u := by
  unfold weight
  split
  · exact vonMangoldt_nonneg
  · exact le_rfl

omit [NeZero N] in
lemma weight_support (q : ℕ) (u : ZMod N) (h : weight q u ≠ 0) :
    q < u.val ∧ u.val.Prime := by
  by_contra hn
  exact h (ite_eq_right hn)

/-- At most three types of terms are removed. We count an overlap more than once. -/
lemma discarded (q n : ℕ) (hn : n ≤ N) :
    ‖weight q (n : ZMod N) - Λ n‖ ≤
      (if ¬n.Prime then Λ n else 0) + (if n ≤ q then Λ n else 0) +
        (if n = N then Λ n else 0) := by
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  rcases hn.eq_or_lt with rfl | hlt
  · simp only [weight, ZMod.natCast_self, ZMod.val_zero, Nat.not_lt_zero, false_and,
      ite_false, zero_sub, norm_neg, Real.norm_of_nonneg hΛ, ite_true]
    exact le_add_of_nonneg_left (by split_ifs <;> positivity)
  · rw [weight, ZMod.val_natCast_of_lt hlt, ite_eq_right hlt.ne]
    by_cases hp : n.Prime
    · by_cases hq : q < n
      · simp [hp, hq, hq.not_ge]
      · simp [hp, hq, le_of_not_gt hq, Real.norm_of_nonneg hΛ]
    · simp [hp, Real.norm_of_nonneg hΛ]
      split <;> positivity

lemma loss (q : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖weight q (n : ZMod N) - Λ n‖ ≤
      ψ N - θ N + ψ q + Real.log N := by
  have small : (∑ n ∈ Ioc 0 N, if n ≤ q then Λ n else 0) ≤ ψ q := by
    rw [← sum_filter, psi, Nat.floor_natCast]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
    intro n hn
    obtain ⟨hn, hq⟩ := mem_filter.mp hn
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, hq⟩
  have hN : N ∈ Ioc 0 N := mem_Ioc.mpr ⟨NeZero.pos N, le_rfl⟩
  refine (sum_le_sum (fun n hn => discarded q n (mem_Ioc.mp hn).2)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left hN,
    psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
  exact add_le_add (add_le_add le_rfl small) vonMangoldt_le_log

lemma error (q : ℕ) (j : ZMod N) :
    ‖hat (weight q) j - CircleMethod.primeExpSum N ((j.val : ℝ)/N) / (N : ℂ)‖ ≤
      (ψ N - θ N + ψ q + Real.log N) / (N : ℝ) := by
  rw [hat, sum_Ioc, exp_sum, ← sub_div, norm_div, Complex.norm_natCast,
    ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  refine (norm_sum_le _ _).trans ?_
  simpa only [← sub_mul, ← Complex.ofReal_sub, norm_mul, AddChar.norm_apply,
    mul_one, Complex.norm_real] using loss (N := N) q

end Weight

/-- Large primes alone give a uniform approximation to the normalized exponential sum. -/
theorem prime_weight (q : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∃ a : ZMod N → ℝ, (∀ u, 0 ≤ a u) ∧
      (∀ u, a u ≠ 0 → q < u.val ∧ u.val.Prime) ∧
      ∀ j, ‖hat a j - CircleMethod.primeExpSum (N : ℝ) ((j.val : ℝ)/N)/(N : ℂ)‖ ≤ η := by
  have h := ((isLittleO_psi_sub_theta_id.add
    (Asymptotics.isLittleO_const_id_atTop (ψ q))).add Real.isLittleO_log_id_atTop).bound hη
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  intro hn
  refine ⟨Weight.weight q, Weight.weight_nonneg q, Weight.weight_support q, fun j => ?_⟩
  refine (Weight.error q j).trans ((div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos N))).mpr ?_)
  simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs, Nat.abs_cast] at hN
  exact (le_abs_self _).trans hN

end P0151
