module

public import Formalized.P0096.Additivity.ArcBase

/-! # A big height from generators of a function field

The pivot is a coordinate of maximal value at each place. Products of
homogeneous denominators clear finite lists at every place simultaneously.
-/

@[expose] public section

namespace P0096.ArcCover

variable {Ω : Type} [Field Ω] (F : Subfield Ω) (S : Finset Ω)

/-- At every place there is a nonzero coordinate dividing all others. -/
theorem exists_pivot (h1 : 1 ∈ S) (v : Places F) :
    ∃ p ∈ S, p ≠ 0 ∧ ∀ x ∈ S, x / p ∈ v.val := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S v.val.valuation ⟨1, h1⟩
  have hp0 : p ≠ 0 := by
    obtain ⟨a, ha⟩ := (v.val.valuation_le_iff 1 p).mp (hmax 1 h1)
    intro h
    rw [h, mul_zero] at ha
    exact zero_ne_one ha
  refine ⟨p, hp, hp0, fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := (v.val.valuation_le_iff x p).mp (hmax x hx)
  rw [← (eq_div_iff hp0).mpr ha]
  exact a.2

/-- For one function, clear its denominator by taking a common degree for
the numerator and denominator in the chosen homogeneous coordinates. -/
theorem exists_height_factor (h1 : 1 ∈ S)
    (hgen : (⊤ : Subfield Ω) = F ⊔ Subfield.closure S)
    (p : Places F → Ω) (hd : ∀ v, ∀ x ∈ S, x / p v ∈ v.val) (x : Ω) :
    ∃ n : ℕ, ∃ c : Ω, c ≠ 0 ∧
      ∀ v, (p v)⁻¹ ^ n * c ∈ v.val ∧ (p v)⁻¹ ^ n * c * x ∈ v.val := by
  have hx : x ∈ Subfield.closure ((F : Set Ω) ∪ S) := by
    rw [Subfield.closure_union, Subfield.closure_eq, ← hgen]
    trivial
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, 1, one_ne_zero, fun v ↦ by simpa using v.2 x hx⟩
    · refine ⟨1, 1, one_ne_zero, fun v ↦ ⟨?_, ?_⟩⟩
      · simpa using hd v 1 h1
      · simpa [div_eq_mul_inv, mul_comm] using hd v x hx
  | one =>
    exact ⟨0, 1, one_ne_zero, fun _ ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, c, hc, hx⟩ := hx
    obtain ⟨m, d, hd, hy⟩ := hy
    refine ⟨n + m, c * d, mul_ne_zero hc hd, fun v ↦ ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    have e (a b : Ω) : a * b * (x + y) = a * x * b + a * (b * y) := by ring
    rw [e]
    exact ⟨mul_mem (hx v).1 (hy v).1, add_mem (mul_mem (hx v).2 (hy v).1)
      (mul_mem (hx v).1 (hy v).2)⟩
  | neg x _ hx =>
    obtain ⟨n, c, hc, hx⟩ := hx
    exact ⟨n, c, hc, fun v ↦ ⟨(hx v).1, by rw [mul_neg]; exact neg_mem (hx v).2⟩⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, c, hc, hx⟩ := hx
    obtain ⟨m, d, hd, hy⟩ := hy
    refine ⟨n + m, c * d, mul_ne_zero hc hd, fun v ↦ ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    refine ⟨mul_mem (hx v).1 (hy v).1, ?_⟩
    rw [mul_mul_mul_comm]
    exact mul_mem (hx v).2 (hy v).2
  | inv x _ hx =>
    obtain ⟨n, c, hc, hx⟩ := hx
    by_cases h : x = 0
    · exact ⟨0, 1, one_ne_zero, fun _ ↦ by simp [h]⟩
    refine ⟨n, c * x, mul_ne_zero hc h, fun v ↦ ?_⟩
    rw [← mul_assoc, mul_inv_cancel_right₀ h]
    exact ⟨(hx v).2, (hx v).1⟩

theorem exists_height (h1 : 1 ∈ S)
    (hgen : (⊤ : Subfield Ω) = F ⊔ Subfield.closure S) : Nonempty (Height F S) := by
  classical
  choose p hp hp0 hd using exists_pivot F S h1
  refine ⟨⟨p, hp, hp0, hd, ?_⟩⟩
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨1, 1, Nat.one_pos, one_ne_zero, fun v ↦ ?_⟩
    simpa using hd v 1 h1
  | @insert x s _ _ ih =>
    obtain ⟨n, c, hpos, hc, hs⟩ := ih
    obtain ⟨m, d, hd0, hx⟩ := exists_height_factor F S h1 hgen p hd x
    refine ⟨n + m, c * d, by omega, mul_ne_zero hc hd0, fun v ↦ ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    refine ⟨mul_mem (hs v).1 (hx v).1, ?_⟩
    rintro z (rfl | hz)
    · rw [mul_assoc]
      exact mul_mem (hs v).1 (hx v).2
    · rw [mul_right_comm]
      exact mul_mem ((hs v).2 z hz) (hx v).1

end P0096.ArcCover
