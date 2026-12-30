module

public import Formalized.P0102.Places.Extreme

/-!
# Place heights and the logarithm of an absolute value

Let `v` be an additive height on the finite subsets of the field `K`. The difference
`v {1, a} - v {1, a⁻¹}` is a homomorphism from the multiplicative group of `K` to `ℝ`. If `v` is a
place height, then `v` is determined by this homomorphism: the value of `v` at a finite set `S` that
contains `1` is the maximum of the homomorphism on the elements of `S` that are different from `0`.

## Main definitions

* `P0102.Places.logAbs v a`: the number `v {1, a} - v {1, a⁻¹}`, the logarithm of the absolute value
  of `a` that belongs to the place height `v`.

## Main results

* `P0102.Places.IsAdditiveHeight.logAbs_mul`: `logAbs v` is a homomorphism.
* `P0102.Places.IsPlaceHeight.pair_eq`: `v {1, a}` is the maximum of `0` and `logAbs v a`.
* `P0102.Places.IsAdditiveHeight.logAbs_le`, `P0102.Places.IsPlaceHeight.exists_eq_logAbs`: the
  value of a place height at `S` is the maximum of `logAbs v` on the nonzero elements of `S`.
-/

@[expose] public section

open scoped Pointwise

universe w

namespace P0102.Places

variable {K : Type w} [Field K] [DecidableEq K]

/-- The logarithm of the absolute value of `a` that belongs to the place height `v`. Its value at
`0` is `0`. -/
def logAbs (v : Finset K → ℝ) (a : K) : ℝ := v {1, a} - v {1, a⁻¹}

variable {v h : Finset K → ℝ} {S T : Finset K} {a b s : K}

@[simp]
theorem logAbs_zero (v : Finset K → ℝ) : logAbs v 0 = 0 := by simp [logAbs]

@[simp]
theorem logAbs_one (v : Finset K → ℝ) : logAbs v 1 = 0 := by simp [logAbs]

theorem logAbs_inv (v : Finset K → ℝ) (a : K) : logAbs v a⁻¹ = -logAbs v a := by simp [logAbs]

namespace IsAdditiveHeight

theorem pair_zero (hh : IsAdditiveHeight h) : h {1, 0} = 0 := by
  have h1 : ({1, 0} : Finset K) * {1, 0} = {1, 0} := by
    ext x
    simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, z, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      exacts [⟨1, by simp, 1, by simp, by simp⟩, ⟨0, by simp, 0, by simp, by simp⟩]
  have h2 := hh.mul (S := {1, 0}) (T := {1, 0}) (by simp) (by simp)
  rw [h1] at h2
  linarith

/-- The logarithm of the absolute value is a homomorphism. -/
theorem logAbs_mul (hh : IsAdditiveHeight h) (ha : a ≠ 0) (hb : b ≠ 0) :
    logAbs h (a * b) = logAbs h a + logAbs h b := by
  have key {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
      h {1, a} + h {1, b} + h {1, (a * b)⁻¹} ≤ h {1, a⁻¹} + h {1, b⁻¹} + h {1, a * b} := by
    have h1 : ({1, a} : Finset K) * {1, b} * {1, (a * b)⁻¹} ⊆
        {1, a⁻¹} * {1, b⁻¹} * {1, a * b} := by
      intro x hx
      obtain ⟨_, hyz, u, hu, rfl⟩ := Finset.mem_mul.1 hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.1 hyz
      have mem {y z u : K} (hy : y = 1 ∨ y = a⁻¹) (hz : z = 1 ∨ z = b⁻¹) (hu : u = 1 ∨ u = a * b) :
          y * z * u ∈ ({1, a⁻¹} : Finset K) * {1, b⁻¹} * {1, a * b} :=
        Finset.mul_mem_mul (Finset.mul_mem_mul (by simpa using hy) (by simpa using hz))
          (by simpa using hu)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz hu
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> rcases hu with rfl | rfl
      · exact mem (.inl rfl) (.inl rfl) (.inl rfl)
      · convert! mem (.inr rfl) (.inr rfl) (.inl rfl) using 1
        rw [mul_inv]
        ring
      · convert! mem (.inr rfl) (.inl rfl) (.inr rfl) using 1
        field_simp
      · convert! mem (.inr rfl) (.inl rfl) (.inl rfl) using 1
        field_simp
      · convert! mem (.inl rfl) (.inr rfl) (.inr rfl) using 1
        field_simp
      · convert! mem (.inl rfl) (.inr rfl) (.inl rfl) using 1
        field_simp
      · convert! mem (.inl rfl) (.inl rfl) (.inr rfl) using 1
        ring
      · convert! mem (.inl rfl) (.inl rfl) (.inl rfl) using 1
        field_simp
    have h2 := hh.mono (one_mem_mul (one_mem_mul (by simp) (by simp)) (by simp)) h1
    rwa [hh.mul (one_mem_mul (by simp) (by simp)) (by simp), hh.mul (by simp) (by simp),
      hh.mul (one_mem_mul (by simp) (by simp)) (by simp), hh.mul (by simp) (by simp)] at h2
  have h1 := key ha hb
  have h2 := key (inv_ne_zero ha) (inv_ne_zero hb)
  rw [← mul_inv, inv_inv, inv_inv, inv_inv] at h2
  simp only [logAbs]
  linarith

theorem logAbs_le (hh : IsAdditiveHeight h) (hS : 1 ∈ S) (hs : s ∈ S) : logAbs h s ≤ h S := by
  have h1 : h {1, s} ≤ h S := hh.mono (by simp) (Finset.insert_subset hS (by simpa using hs))
  rw [logAbs]
  linarith [hh.nonneg {1, s⁻¹}]

/-- If the additive height is `0` at all sets `{1, q}` for `q ∈ T`, then it is `0` at `T`. -/
theorem eq_zero_of_forall (hh : IsAdditiveHeight h) (hT : 1 ∈ T) (h1 : ∀ q ∈ T, h {1, q} = 0) :
    h T = 0 := by
  have key (U : Finset K) (hU : ∀ q ∈ U, h {1, q} = 0) : h (insert 1 U) = 0 := by
    induction U using Finset.induction_on with
    | empty => simpa using hh.singleton_one
    | insert q U _ ih =>
      have h2 : insert 1 (insert q U) ⊆ {1, q} * insert 1 U := by
        intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact one_mem_mul (by simp) (by simp)
        · exact Finset.mem_mul.2 ⟨x, by simp, 1, by simp, mul_one x⟩
        · exact Finset.mem_mul.2 ⟨1, by simp, x, by simp [hx], one_mul x⟩
      have h3 := hh.mono (by simp) h2
      rw [hh.mul (by simp) (by simp), hU q (by simp),
        ih fun r hr => hU r (Finset.mem_insert_of_mem hr), add_zero] at h3
      exact le_antisymm h3 (hh.nonneg _)
  rw [← Finset.insert_eq_of_mem hT]
  exact key T h1

end IsAdditiveHeight

namespace IsPlaceHeight

theorem pair_eq (hv : IsPlaceHeight v) (a : K) : v {1, a} = max 0 (logAbs v a) := by
  have hv' := hv.toIsAdditiveHeight
  by_cases ha : a = 0
  · rw [ha, hv'.pair_zero, logAbs_zero, max_self]
  rcases hv.eq_zero_or a ha with h1 | h1
  · rw [logAbs, h1, zero_sub, max_eq_left (neg_nonpos.2 (hv'.nonneg _))]
  · rw [logAbs, h1, sub_zero, max_eq_right (hv'.nonneg _)]

/-- The value of a place height at a finite set `S` that contains `1` is the logarithm of the
absolute value of a nonzero element of `S`. By `P0102.Places.IsAdditiveHeight.logAbs_le` it is the
largest of these logarithms. -/
theorem exists_eq_logAbs (hv : IsPlaceHeight v) (hS : 1 ∈ S) :
    ∃ s ∈ S, s ≠ 0 ∧ v S = logAbs v s := by
  have hv' := hv.toIsAdditiveHeight
  have h1 : (1 : K) ∈ S.filter (· ≠ 0) := Finset.mem_filter.2 ⟨hS, one_ne_zero⟩
  obtain ⟨s, hs, hmax⟩ := (S.filter (· ≠ 0)).exists_max_image (logAbs v) ⟨1, h1⟩
  obtain ⟨hsS, hs0⟩ := Finset.mem_filter.1 hs
  have h2 : 0 ≤ logAbs v s := by simpa using hmax 1 h1
  refine ⟨s, hsS, hs0, le_antisymm ?_ (hv'.logAbs_le hS hsS)⟩
  have hT : (1 : K) ∈ S * {s⁻¹} :=
    Finset.mem_mul.2 ⟨s, hsS, s⁻¹, Finset.mem_singleton_self _, mul_inv_cancel₀ hs0⟩
  have hT0 : v (S * {s⁻¹}) = 0 := by
    refine hv'.eq_zero_of_forall hT fun q hq => ?_
    obtain ⟨r, hr, _, hs', rfl⟩ := Finset.mem_mul.1 hq
    rw [Finset.mem_singleton.1 hs', hv.pair_eq]
    by_cases hr0 : r = 0
    · rw [hr0, zero_mul, logAbs_zero, max_self]
    · rw [hv'.logAbs_mul hr0 (inv_ne_zero hs0), logAbs_inv]
      exact max_eq_left (by linarith [hmax r (Finset.mem_filter.2 ⟨hr, hr0⟩)])
  have h3 : S ⊆ {1, s} * (S * {s⁻¹}) := fun r hr => Finset.mem_mul.2 ⟨s, by simp, r * s⁻¹,
    Finset.mul_mem_mul hr (Finset.mem_singleton_self _), by field_simp⟩
  have h4 := hv'.mono hS h3
  rwa [hv'.mul (by simp) hT, hT0, add_zero, hv.pair_eq, max_eq_right h2] at h4

end IsPlaceHeight

end P0102.Places
