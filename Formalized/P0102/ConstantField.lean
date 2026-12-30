module

public import Formalized.P0102.Height
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Minpoly.Finite

/-!
# Heights of constants

Let `K` be a field with a global height.

## Main results

* `P0102.GVFHeight.ht_natCast_le`: the height of a natural number `n ≥ 1` is at most
  `log₂ n * ht 2`.
* `P0102.GVFHeight.ht_map_rat_eq_zero`, `P0102.GVFHeight.ht_map_zmod_eq_zero`: the elements of the
  prime field have the height `0` if the characteristic is `0` and `ht 2 = 0`, or if the
  characteristic is positive.
* `P0102.GVFHeight.ht_eq_zero_of_isAlgebraic`: if the elements of a subfield `k` have the height
  `0`, then so have the elements that are algebraic over `k`.
-/

@[expose] public section

open Filter Topology
open scoped IntermediateField

universe u w

namespace P0102

/-- A comparison of numbers up to a logarithmic error. -/
theorem le_of_forall_natCast_mul_le {a b c e : ℝ}
    (h : ∀ k : ℕ, 0 < k → k * a ≤ k * b + (Real.logb 2 k + c) * e) : a ≤ b := by
  have h1 : Tendsto (fun k : ℕ => b + (Real.logb 2 k * (k : ℝ)⁻¹ + c * (k : ℝ)⁻¹) * e) atTop
      (𝓝 (b + (0 + c * 0) * e)) := by
    have h2 : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have h3 : Tendsto (fun k : ℕ => Real.logb 2 k * (k : ℝ)⁻¹) atTop (𝓝 0) := by
      have h4 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop).div_const (Real.log 2)
      rw [zero_div] at h4
      refine h4.congr fun k => ?_
      simp only [Function.comp_apply, pow_one, one_mul, add_zero, Real.logb]
      ring
    exact ((h3.add (h2.const_mul c)).mul_const e).const_add b
  rw [mul_zero, add_zero, zero_mul, add_zero] at h1
  refine ge_of_tendsto h1 ((eventually_gt_atTop 0).mono fun k hk => ?_)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine le_of_mul_le_mul_left ((h k hk).trans_eq ?_) hk'
  field_simp

/-- A comparison of numbers up to a logarithmic error, in another form. -/
theorem le_of_forall_natCast_mul_le_logb {a b C D : ℝ} (hD : 0 ≤ D)
    (h : ∀ k : ℕ, 0 < k → k * a ≤ k * b + (C + Real.logb 2 k * D)) : a ≤ b := by
  refine le_of_forall_natCast_mul_le (c := |C|) (e := D + 1) fun k hk => (h k hk).trans ?_
  have h1 : 0 ≤ Real.logb 2 k := Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 hk)
  have h2 := le_abs_self C
  have h3 := mul_nonneg (abs_nonneg C) hD
  nlinarith

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K)

/-- The height of a natural number `n ≥ 1` is at most `log₂ n` times the height of `2`. -/
theorem ht_natCast_le {n : ℕ} (hn : n ≠ 0) : H.ht (n : K) ≤ Real.logb 2 n * H.ht 2 := by
  have he := H.error_nonneg
  have hL : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn))
  -- the binary expansion of `N`
  have key (N : ℕ) : H.ht (N : K) ≤ Nat.log 2 N * H.ht 2 +
      Real.logb 2 (Nat.log 2 N + 1 : ℕ) * e := by
    have h1 (i : ℕ) (hi : i ∈ N.bitIndices) : i < Nat.log 2 N + 1 :=
      Nat.lt_succ_of_le (Nat.le_log_of_pow_le one_lt_two (Nat.two_pow_le_of_mem_bitIndices hi))
    rw [← height_powers, ← height_pair]
    refine H.height_le_of_forall_sum_logb fun j => ?_
    fin_cases j
    · refine ⟨N.bitIndices.map fun i => 2 ^ i, ?_, fun a ha => ?_, ?_⟩
      · rw [List.length_map, ← List.length_range (n := Nat.log 2 N + 1)]
        exact ((Nat.bitIndices_nodup (n := N)).subperm fun i hi =>
          List.mem_range.2 (h1 i hi)).length_le
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        exact .inr ⟨⟨i, h1 i hi⟩, .inl rfl⟩
      · have h2 := congrArg (Nat.cast : ℕ → K) (Nat.sum_map_two_pow_bitIndices N)
        rw [Nat.cast_list_sum, List.map_map] at h2
        simpa [Function.comp_def] using h2.symm
    · exact ⟨[1], by simp, fun a ha => .inr ⟨0, .inl (by simpa using ha)⟩, by simp⟩
  -- the inequality for the powers of `n`
  refine le_of_forall_natCast_mul_le (c := Real.logb 2 (Real.logb 2 n + 1)) (e := e) fun k hk => ?_
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h1 : (Nat.log 2 (n ^ k) : ℝ) ≤ k * Real.logb 2 n := by
    rw [← Real.logb_pow, ← Nat.cast_pow]
    exact Real.natLog_le_logb _ _
  have h2 := key (n ^ k)
  rw [Nat.cast_pow, ht_pow] at h2
  refine h2.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ he))
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (H.ht_nonneg _)
  · rw [← Real.logb_mul (by positivity) (by positivity)]
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    push_cast
    nlinarith

theorem ht_natCast_eq_zero (h : H.ht 2 = 0) (n : ℕ) : H.ht (n : K) = 0 := by
  obtain rfl | hn := eq_or_ne n 0
  · rw [Nat.cast_zero, ht_zero]
  · refine le_antisymm ((H.ht_natCast_le hn).trans_eq ?_) (H.ht_nonneg _)
    rw [h, mul_zero]

/-- If `ht 2 = 0`, then all rational numbers have the height `0`. -/
theorem ht_map_rat_eq_zero (h : H.ht 2 = 0) (f : ℚ →+* K) (q : ℚ) : H.ht (f q) = 0 := by
  have h1 : H.ht (f q.num) = 0 := by
    rw [map_intCast]
    obtain h | h := Int.natAbs_eq q.num
    · rw [h, Int.cast_natCast, H.ht_natCast_eq_zero ‹_›]
    · rw [h, Int.cast_neg, Int.cast_natCast, ht_neg, H.ht_natCast_eq_zero ‹_›]
  refine le_antisymm ?_ (H.ht_nonneg _)
  rw [← Rat.num_div_den q, map_div₀, div_eq_mul_inv]
  refine (H.ht_mul_le _ _).trans_eq ?_
  rw [h1, ht_inv, map_natCast, H.ht_natCast_eq_zero h, add_zero]

/-- In characteristic `p` the element `2` has the height `0`. -/
theorem ht_two_eq_zero (p : ℕ) [Fact p.Prime] (f : ZMod p →+* K) : H.ht 2 = 0 := by
  have h1 : (2 : K) = f 2 := (map_ofNat f 2).symm
  obtain h | h := eq_or_ne (2 : ZMod p) 0
  · rw [h1, h, map_zero, ht_zero]
  · have h2 : H.ht ((2 : K) ^ (p - 1)) = 0 := by
      rw [h1, ← map_pow, ZMod.pow_card_sub_one_eq_one h, map_one, ht_one]
    rw [ht_pow, mul_eq_zero, Nat.cast_eq_zero] at h2
    have h3 := (Fact.out : p.Prime).two_le
    exact h2.resolve_left (by omega)

/-- In characteristic `p` all elements of the prime field have the height `0`. -/
theorem ht_map_zmod_eq_zero (p : ℕ) [Fact p.Prime] (f : ZMod p →+* K) (c : ZMod p) :
    H.ht (f c) = 0 := by
  rw [← ZMod.natCast_zmod_val c, map_natCast]
  exact H.ht_natCast_eq_zero (H.ht_two_eq_zero p f) _

/-- If all elements of a subfield `k` have the height `0`, then so have all elements that are
algebraic over `k`. -/
theorem ht_eq_zero_of_isAlgebraic {k : Type u} [Field k] [Algebra k K]
    (h : ∀ c : k, H.ht (algebraMap k K c) = 0) {z : K} (hz : IsAlgebraic k z) : H.ht z = 0 := by
  have he := H.error_nonneg
  have : FiniteDimensional k k⟮z⟯ := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  have hd : 0 < Module.finrank k k⟮z⟯ := Module.finrank_pos
  refine le_antisymm (le_of_forall_natCast_mul_le (c := Real.logb 2 (Module.finrank k k⟮z⟯))
    (e := e) fun m hm => ?_) (H.ht_nonneg z)
  -- the powers of `z` are roots of monic polynomials of bounded degree over `k`
  let w : k⟮z⟯ := IntermediateField.AdjoinSimple.gen k z ^ m
  have hw : algebraMap k⟮z⟯ K w = z ^ m := by
    rw [map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hw' : IsIntegral k w := Algebra.IsIntegral.isIntegral w
  have h1 := H.ht_le_of_root (z := z ^ m)
    (fun i : Fin (minpoly k w).natDegree => algebraMap k K ((minpoly k w).coeff i)) (by
      have h2 := congrArg (algebraMap k⟮z⟯ K) (minpoly.aeval k w)
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply, hw, (minpoly.monic hw').as_sum] at h2
      simpa [Finset.sum_range] using h2)
  have h2 := h1.trans (add_le_add_left (H.height_option_le_sum_ht _) _)
  simp only [h, Finset.sum_const_zero, zero_add] at h2
  rw [ht_pow] at h2
  rw [mul_zero, zero_add]
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ he)
  have h3 : 0 ≤ Real.logb 2 m := Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 hm)
  have h4 : Real.logb 2 (minpoly k w).natDegree ≤ Real.logb 2 (Module.finrank k k⟮z⟯) :=
    Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 (minpoly.natDegree_pos hw'))
      (Nat.cast_le.2 (minpoly.natDegree_le w))
  linarith

/-- If all elements of `K` have the height `0`, then all tuples `x ≠ 0` have the height `0`. -/
theorem toFun_eq_zero (h : ∀ z : K, H.ht z = 0) {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    H.toFun x = 0 := by
  rw [← height_fin]
  refine le_antisymm ((H.height_le_sum_ht x).trans_eq ?_) (H.height_nonneg hx)
  simp [h]

end GVFHeight

end P0102
