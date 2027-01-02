module

public import Formalized.P0149.LinearCount

/-!
# A collision bound for quadratic maps, also after adjoining a linear coordinate

For most increments h, the difference f(x + h) − f(x) is uniform as x varies. For a
linear map L, adjoining L(x) only keeps the increments with L(h) = 0. This avoids any
character sums, including for restrictions to affine hyperplanes.
-/

@[expose] public section

open Module Function LinearMap Finset

namespace P0149

noncomputable section

variable {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]

/-- The collision probability is the sum of the squared errors plus the uniform term. -/
theorem deviation_sum [Nonempty X] [Fintype Z] [Nonempty Z] (f : X → Z) :
    (∑ z, (freq (fun x => f x = z) - (Nat.card Z : ℝ)⁻¹) ^ 2) =
      (avg fun x => freq fun y => f y = f x) - (Nat.card Z : ℝ)⁻¹ := by
  rw [freq_eq_sum_sq]
  have hcard : (Nat.card Z : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_freq_fibre, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  field_simp
  ring

omit [Finite Y] in
/-- Use a uniformly chosen increment instead of a second independent argument. -/
theorem collision_increment [AddGroup X] (f : X → Y) :
    (avg fun x => freq fun y => f y = f x) =
      avg fun h => freq fun x => f (h + x) = f x := by
  calc
    _ = avg fun x => freq fun h => f (h + x) = f x :=
        avg_congr fun x => (freq_translate (fun y => f y = f x) x).symm
    _ = _ := avg_comm (fun x h => flag (f (h + x) = f x))

theorem deviation_sq_le [AddGroup X] [Nonempty Y] (f : X → Y) (y : Y) {δ : ℝ}
    (h : (avg fun k => freq fun x => f (k + x) = f x) ≤ (Nat.card Y : ℝ)⁻¹ + δ) :
    (freq (fun x => f x = y) - (Nat.card Y : ℝ)⁻¹) ^ 2 ≤ δ := by
  let _ := Fintype.ofFinite Y
  have hs := single_le_sum
    (f := fun i => (freq (fun x => f x = i) - (Nat.card Y : ℝ)⁻¹) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ y)
  rw [deviation_sum f, collision_increment f] at hs
  exact hs.trans (sub_le_iff_le_add'.mpr h)

theorem deviation_le [AddGroup X] [Nonempty Y] (f : X → Y) (y : Y) {t : ℝ} (ht : 0 ≤ t)
    (h : (avg fun k => freq fun x => f (k + x) = f x) ≤ (Nat.card Y : ℝ)⁻¹ + t ^ 2) :
    |freq (fun x => f x = y) - (Nat.card Y : ℝ)⁻¹| ≤ t := by
  exact le_of_sq_le_sq (by rw [sq_abs]; exact deviation_sq_le f y h) ht

variable {p : ℕ} [Fact p.Prime] [AddCommGroup X] [Module (ZMod p) X] [Nonempty Y]

theorem real_card_pos (Z : Type*) [Finite Z] [Nonempty Z] : 0 < (Nat.card Z : ℝ) := by
  exact_mod_cast Nat.card_pos

theorem small_deviation (f : X → Y) (P : X → Prop) {t : ℝ}
    (ht : 0 ≤ t) (hP : freq P ≤ t ^ 2)
    (hinc : ∀ k, ¬ P k → freq (fun x => f (k + x) = f x) ≤ (Nat.card Y : ℝ)⁻¹)
    (y : Y) : |freq (fun x => f x = y) - (Nat.card Y : ℝ)⁻¹| ≤ t := by
  apply deviation_le f y ht
  exact (avg_le_add_freq (by positivity) (fun _ => freq_le_one _) hinc).trans
    (by gcongr)

/-- The same additive error works for an arbitrary surjective linear coordinate. -/
theorem joint_deviation [AddCommGroup Z] [Module (ZMod p) Z]
    (f : X → Y) (P : X → Prop) {t : ℝ}
    (ht : 0 ≤ t) (hP : freq P ≤ t ^ 2)
    (hinc : ∀ k, ¬ P k → freq (fun x => f (k + x) = f x) ≤ (Nat.card Y : ℝ)⁻¹)
    (L : X →ₗ[ZMod p] Z) (hL : Surjective L) (y : Y) (z : Z) :
    |freq (fun x => f x = y ∧ L x = z) - (Nat.card Y : ℝ)⁻¹ * (Nat.card Z : ℝ)⁻¹| ≤ t := by
  let g (x : X) := (f x, L x)
  have h (k : X) : freq (fun x => g (k + x) = g x) ≤
      (Nat.card Y : ℝ)⁻¹ * flag (L k = 0) + flag (P k) := by
    by_cases hk : P k
    · rw [flag_of_true hk]
      exact (freq_le_one _).trans (le_add_of_nonneg_left
        (mul_nonneg (by positivity) (flag_nonneg _)))
    rw [flag_of_false hk, add_zero]
    by_cases h0 : L k = 0
    · rw [flag_of_true h0, mul_one]
      exact (freq_mono fun _ hx => congrArg Prod.fst hx).trans (hinc k hk)
    rw [flag_of_false h0, mul_zero]
    apply le_of_eq
    apply freq_zero
    intro x hx
    have he : L (k + x) = L x := congrArg Prod.snd hx
    rw [map_add, add_eq_right] at he
    exact h0 he
  have heq : (Nat.card (Y × Z) : ℝ)⁻¹ = (Nat.card Y : ℝ)⁻¹ * (Nat.card Z : ℝ)⁻¹ := by
    rw [Nat.card_prod, Nat.cast_mul, mul_inv]
  have hb := avg_mono h
  rw [avg_add, mul_avg] at hb
  change _ ≤ (Nat.card Y : ℝ)⁻¹ * freq (fun k => L k = 0) + freq P at hb
  rw [freq_surj L hL, ← heq] at hb
  have hd := deviation_le g (y, z) ht (hb.trans (by gcongr))
  rw [heq] at hd
  simpa only [g, Prod.mk.injEq] using hd

/-- A nonconstant linear coordinate cannot contain most of a fibre. -/
theorem joint_upper [AddCommGroup Z] [Module (ZMod p) Z]
    (f : X → Y) (P : X → Prop) {t : ℝ}
    (ht : 0 ≤ t) (hP : freq P ≤ t ^ 2)
    (hinc : ∀ k, ¬ P k → freq (fun x => f (k + x) = f x) ≤ (Nat.card Y : ℝ)⁻¹)
    (L : X →ₗ[ZMod p] Z) (hL : L ≠ 0) (y : Y) (z : Z) :
    freq (fun x => f x = y ∧ L x = z) ≤ (Nat.card Y : ℝ)⁻¹ / 2 + t := by
  by_cases hz : z ∈ L.range
  · have hr : Nontrivial L.range := by
      have h : ∃ x, L x ≠ 0 := by
        by_contra! h
        exact hL (LinearMap.ext h)
      obtain ⟨x, hx⟩ := h
      exact ⟨L.rangeRestrict x, 0, fun he => hx (congrArg Subtype.val he)⟩
    have hc : (2 : ℝ) ≤ Nat.card L.range := by
      let _ := Fintype.ofFinite L.range
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast (show 2 ≤ Fintype.card L.range from Fintype.one_lt_card)
    have hu : (Nat.card L.range : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div, inv_le_inv₀ (by linarith) (by norm_num)]
      exact hc
    have h := (le_abs_self _).trans (joint_deviation f P ht hP hinc L.rangeRestrict
      (range_eq_top.mp L.range_rangeRestrict) y ⟨z, hz⟩)
    have he : freq (fun x => f x = y ∧ L x = z) =
        freq (fun x => f x = y ∧ L.rangeRestrict x = ⟨z, hz⟩) :=
      freq_congr fun _ => and_congr_right fun _ =>
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [he, div_eq_mul_one_div]
    exact (sub_le_iff_le_add'.mp h).trans
      (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) le_rfl)
  rw [freq_zero (fun x hx => hz ⟨x, hx.2⟩)]
  positivity

/-- If the good agreement set forces a linear equation, that equation is universal. -/
theorem rigid_fibre [AddCommGroup Z] [Module (ZMod p) Z]
    (f : X → Y) (P : X → Prop)
    (hP : freq P ≤ ((Nat.card Y : ℝ)⁻¹ / 8) ^ 2)
    (hinc : ∀ k, ¬ P k → freq (fun x => f (k + x) = f x) ≤ (Nat.card Y : ℝ)⁻¹)
    (L : X →ₗ[ZMod p] Z) (y : Y) (z : Z) (E : X → Prop)
    (hE : freq E < (Nat.card Y : ℝ)⁻¹ / 4)
    (hmatch : ∀ x, f x = y → ¬E x → L x = z) :
    L = 0 ∧ z = 0 := by
  have hl := (abs_le.mp (small_deviation f P (by positivity) hP hinc y)).1
  have hu : freq (fun x => f x = y) ≤ freq E + freq (fun x => f x = y ∧ L x = z) := by
    refine (freq_mono ?_).trans (freq_union _ _)
    intro x hx
    exact or_iff_not_imp_left.mpr fun h => ⟨hx, hmatch x hx h⟩
  have hlarge : (Nat.card Y : ℝ)⁻¹ / 2 + (Nat.card Y : ℝ)⁻¹ / 8 <
      freq (fun x => f x = y ∧ L x = z) := by linarith
  have hL : L = 0 := by
    by_contra hn
    exact hlarge.not_ge (joint_upper f P (by positivity) hP hinc L hn y z)
  obtain ⟨x, _, hx⟩ := exists_of_freq_pos (lt_of_le_of_lt (by positivity) hlarge)
  exact ⟨hL, by rw [hL, LinearMap.zero_apply] at hx; exact hx.symm⟩

end

end P0149
