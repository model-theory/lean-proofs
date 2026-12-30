module

public import Formalized.P0102.Height
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The heights of the elements of an algebraically closed field

* `P0102.GVFHeight.exists_ht_mem_Ioo`: in an algebraically closed field with a nontrivial height the
  heights of the elements are dense in the nonnegative real numbers.
-/

@[expose] public section

namespace P0102

variable {e : ℝ}

/-- The heights of the elements of an algebraically closed field with a nontrivial height are dense
in the nonnegative real numbers. -/
theorem GVFHeight.exists_ht_mem_Ioo {K : Type*} [Field K] [IsAlgClosed K] (H : GVFHeight e K)
    {x : K} (hx : 0 < H.ht x) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    ∃ y : K, H.ht y ∈ Set.Ioo r s := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (div_lt_div_of_pos_right hrs hx)
  have hq : 0 < q := by exact_mod_cast (div_nonneg hr hx.le).trans_lt hq1
  -- the element `y` with `y ^ v = x ^ u` has the height `(u / v) * ht x`
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ q.num.toNat) q.den_pos
  have h1 : (q.den : ℝ) * H.ht y = q.num.toNat * H.ht x := by
    rw [← H.ht_pow, ← H.ht_pow, hy]
  have h2 : (q.num.toNat : ℝ) = q * q.den := by
    have h3 : ((q.num.toNat : ℤ) : ℚ) = q * q.den := by
      rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hq.le), Rat.mul_den_eq_num]
    exact_mod_cast h3
  have h4 : H.ht y = q * H.ht x := by
    have h5 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
    refine mul_left_cancel₀ h5 (h1.trans ?_)
    rw [h2]
    ring
  exact ⟨y, by rw [h4]; exact (div_lt_iff₀ hx).1 hq1, by rw [h4]; exact (lt_div_iff₀ hx).1 hq2⟩

end P0102
