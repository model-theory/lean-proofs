module

public import Formalized.P0102.SetHeight
public import Formalized.P0102.Places.AdditiveHeight

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# The triangle inequality of a global height in terms of maxima

Let `H` be a global height on the field `K`, and let `a ∈ K`. Every absolute value `|·|` on `K`
satisfies `|1 + a| ≤ max 1 |a| * max 1 |2|`, if it is not Archimedean or if it is the restriction of
the usual absolute value of the complex numbers. The right-hand side is the maximum of the absolute
values of the elements of `T = {0, 1, a} * {0, 1, 2}`. We prove the corresponding statement for the
height: the height of `T` does not change if `1 + a` is added to `T`. Here the Archimedean error of
`H` does not occur.

For the proof we consider the set `(T ∪ {1 + a}) ^ n`. Its elements have the form `(1 + a) ^ k * t`
with `t ∈ T ^ (n - k)`. By the binomial theorem, and by the expansion of the binomial coefficients
to the base `2`, such an element is a sum of at most `(n + 1) ^ 2` elements of `T ^ n`. So the
triangle inequality for `H` gives `n * H (T ∪ {1 + a}) ≤ n * H T + O(log n)`. We divide by `n` and
let `n` tend to infinity.

## Main results

* `P0102.GVFHeight.setHeight_insert_add_le`: the height of `T ∪ {1 + a}` is at most the height of
  `T`, where `T = {0, 1, a} * {0, 1, 2}`.
* `P0102.GVFHeight.isAdditiveHeight_unitHeight`: the restriction of a global height to the finite
  sets that contain `1` is an additive height.
-/

@[expose] public section

open Filter
open scoped Pointwise Topology

universe w

namespace P0102

variable {K : Type w} [Field K] [DecidableEq K]

namespace Places

/-! ### Sums with few summands -/

theorem subset_sums {U : Finset K} (h0 : 0 ∈ U) (r : ℕ) : U ⊆ sums r U :=
  sums_mono_left r.zero_le h0

/-- A sum of at most `2 ^ r` elements of a set that contains `0` is a sum of `2 ^ r` elements. -/
theorem sum_mem_sums {U : Finset K} (h0 : 0 ∈ U) {r m : ℕ} (hm : m ≤ 2 ^ r) {f : ℕ → K}
    (hf : ∀ i < m, f i ∈ U) : ∑ i ∈ Finset.range m, f i ∈ sums r U := by
  induction r generalizing m f with
  | zero =>
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simpa using h0
    · simpa using hf 0 one_pos
  | succ r ih =>
    have h1 : m = min m (2 ^ r) + (m - 2 ^ r) := by omega
    rw [sums_succ, h1, Finset.sum_range_add]
    refine Finset.add_mem_add (ih (min_le_right _ _) fun i hi => hf i (by omega))
      (ih (by rw [pow_succ] at hm; omega) fun i hi => hf _ (by omega))

/-- The expansion of a natural number to the base `2`. -/
theorem sum_div_pow_mod_two (k : ℕ) {m : ℕ} (hm : m < 2 ^ k) :
    ∑ i ∈ Finset.range k, m / 2 ^ i % 2 * 2 ^ i = m := by
  induction k generalizing m with
  | zero => simp at hm ⊢; omega
  | succ k ih =>
    have h1 := ih (m := m / 2) (by rw [pow_succ] at hm; omega)
    rw [Finset.sum_range_succ']
    simp only [pow_succ', ← Nat.div_div_eq_div_mul, pow_zero, Nat.div_one, mul_one]
    calc
      ∑ i ∈ Finset.range k, m / 2 / 2 ^ i % 2 * (2 * 2 ^ i) + m % 2 =
          2 * ∑ i ∈ Finset.range k, m / 2 / 2 ^ i % 2 * 2 ^ i + m % 2 := by
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = m := by rw [h1]; omega

theorem exists_eq_pow_mul_of_mem_insert_pow {x z : K} {T : Finset K} {n : ℕ}
    (hz : z ∈ insert x T ^ n) : ∃ k ≤ n, ∃ t ∈ T ^ (n - k), z = x ^ k * t := by
  induction n generalizing z with
  | zero => exact ⟨0, le_rfl, z, by simpa using hz, by simp⟩
  | succ n ih =>
    rw [pow_succ] at hz
    obtain ⟨y, hy, u, hu, rfl⟩ := Finset.mem_mul.1 hz
    obtain ⟨k, hk, t, ht, rfl⟩ := ih hy
    rcases Finset.mem_insert.1 hu with rfl | hu
    · refine ⟨k + 1, by omega, t, by rwa [Nat.add_sub_add_right], by ring⟩
    · refine ⟨k, by omega, t * u, ?_, by ring⟩
      rw [Nat.succ_sub hk, pow_succ]
      exact Finset.mul_mem_mul ht hu

/-- The `n`-th power of `T ∪ {1 + a}`, for `T = {0, 1, a} * {0, 1, 2}`, consists of sums of at most
`2 ^ (r + r)` elements of `T ^ n`, if `n + 1 ≤ 2 ^ r`. -/
theorem insert_add_pow_subset (a : K) {n r : ℕ} (hn : n ≠ 0) (hr : n + 1 ≤ 2 ^ r) :
    insert (1 + a) ({0, 1, a} * {0, 1, 2} : Finset K) ^ n ⊆
      sums (r + r) (({0, 1, a} * {0, 1, 2} : Finset K) ^ n) := by
  set T : Finset K := {0, 1, a} * {0, 1, 2} with hT
  have h0 : (0 : K) ∈ T ^ n := by
    have h1 : (0 : K) ∈ T := Finset.mem_mul.2 ⟨0, by simp, 0, by simp, mul_zero 0⟩
    simpa [hn] using Finset.pow_mem_pow h1 (n := n)
  intro z hz
  obtain ⟨k, hk, t, ht, rfl⟩ := exists_eq_pow_mul_of_mem_insert_pow hz
  have h1 : (1 + a) ^ k * t = ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
      ((k.choose j / 2 ^ i % 2 : ℕ) : K) * (a ^ j * 2 ^ i * t) := by
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : k.choose j < 2 ^ (k + 1) :=
      (Nat.choose_le_two_pow k j).trans_lt (Nat.pow_lt_pow_right one_lt_two k.lt_succ_self)
    calc
      a ^ j * 1 ^ (k - j) * (k.choose j : K) * t = (k.choose j : K) * (a ^ j * t) := by ring
      _ = ((∑ i ∈ Finset.range (k + 1), k.choose j / 2 ^ i % 2 * 2 ^ i : ℕ) : K) * (a ^ j * t) := by
        rw [sum_div_pow_mod_two (k + 1) h2]
      _ = _ := by
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
  have hkr : k + 1 ≤ 2 ^ r := by omega
  rw [h1, sums_add]
  refine sum_mem_sums (subset_sums h0 r h0) hkr fun j hj => sum_mem_sums h0 hkr fun i hi => ?_
  rcases Nat.mod_two_eq_zero_or_one (k.choose j / 2 ^ i) with h2 | h2
  · rwa [h2, Nat.cast_zero, zero_mul]
  · rw [h2, Nat.cast_one, one_mul, ← Nat.add_sub_cancel' hk, pow_add]
    refine Finset.mul_mem_mul ?_ ht
    rw [hT, mul_pow]
    exact Finset.mul_mem_mul
      (Finset.pow_subset_pow_right (by simp) (Nat.lt_succ_iff.1 hj) (Finset.pow_mem_pow (by simp)))
      (Finset.pow_subset_pow_right (by simp) (Nat.lt_succ_iff.1 hi) (Finset.pow_mem_pow (by simp)))

end Places

namespace GVFHeight

open Places

variable {e : ℝ} (H : GVFHeight e K)

/-- The height of `T = {0, 1, a} * {0, 1, 2}` does not increase if `1 + a` is added to `T`. -/
theorem setHeight_insert_add_le (a : K) :
    H.setHeight (insert (1 + a) ({0, 1, a} * {0, 1, 2})) ≤
      H.setHeight ({0, 1, a} * {0, 1, 2}) := by
  set T : Finset K := {0, 1, a} * {0, 1, 2} with hT
  have h1 (r : ℕ) : H.setHeight (insert (1 + a) T) - H.setHeight T ≤
      2 * e * ((r : ℝ) ^ 1 / 2 ^ r) + 2 * e * ((r : ℝ) ^ 0 / 2 ^ r) := by
    have h2 := H.isSubadditiveHeight.mono (insert_add_pow_subset a (n := 2 ^ r) (r := r + 1)
      (pow_ne_zero r two_ne_zero) (by rw [pow_succ]; have := Nat.one_le_two_pow (n := r); omega))
    have h3 := h2.trans (H.isSubadditiveHeight.sums_le _ _)
    rw [← hT, H.setHeight_pow, H.setHeight_pow] at h3
    push_cast at h3
    have h4 : (0 : ℝ) < 2 ^ r := by positivity
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ h4]
    linarith
  have h2 : Tendsto (fun r : ℕ => 2 * e * ((r : ℝ) ^ 1 / 2 ^ r) + 2 * e * ((r : ℝ) ^ 0 / 2 ^ r))
      atTop (𝓝 (2 * e * 0 + 2 * e * 0)) :=
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).const_mul _).add
      ((tendsto_pow_const_div_const_pow_of_one_lt 0 one_lt_two).const_mul _)
  have h3 := ge_of_tendsto' h2 h1
  linarith

open scoped Classical in
/-- The height of the finite sets that contain `1`, and `0` for the other finite sets. -/
noncomputable def unitHeight (S : Finset K) : ℝ := if 1 ∈ S then H.setHeight S else 0

theorem unitHeight_eq {S : Finset K} (hS : 1 ∈ S) : H.unitHeight S = H.setHeight S :=
  ite_eq_left hS

/-- The restriction of a global height to the finite sets that contain `1` is an additive height. -/
theorem isAdditiveHeight_unitHeight : IsAdditiveHeight H.unitHeight where
  eq_zero hS := ite_eq_right hS
  mono hS hST := by
    rw [H.unitHeight_eq hS, H.unitHeight_eq (hST hS)]
    exact H.isSubadditiveHeight.mono hST
  mul hS hT := by
    rw [H.unitHeight_eq hS, H.unitHeight_eq hT, H.unitHeight_eq (one_mem_mul hS hT)]
    exact H.setHeight_mul ⟨1, hS, one_ne_zero⟩ ⟨1, hT, one_ne_zero⟩

end GVFHeight

end P0102
