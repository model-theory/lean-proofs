module

public import Formalized.P0070.Isometry
public import Formalized.P0070.Tree

/-!
# Locally constant definable functions have finite image

Let `h : K → K` be a definable function that changes distances in a uniform way near `p`, in the
sense of `P0070.IsUniform`: it is constant on open balls of radius `ρ`, and the distance of `h y`
and `h x` is `g (v (y - x))` if `v (y - x) > ρ`. We derive a contradiction
(`P0070.IsUniform.false`).

We write `k x = h (p + x) - h p` and say that two elements of `K` have the same *leading term* if
their difference is smaller than each of them. The leading term of `k x` depends only on the leading
term of `x`, if `ρ < v x < ρ₁`. Let `t` be an element with `v t = 1`. If `v x` is close to `ρ`, then
the leading term of `k (t * x) / k x` does not depend on `x`; here "close" means the same for all
`t` (`P0070.IsUniform.exists_forall_lt`). We fix an element `u` with `v u > 1` that is close to `1`
in value. It follows that the leading term of `k (u * x) / k x` depends only on `v x`. The value of
this quotient is not bounded if `v x` tends to `ρ`. So every leading term of a certain large value
`η` is obtained. By the results on the choice of a radius, one value of `v x` is sufficient for
almost all of these leading terms. This is a contradiction.

Together with `P0070.exists_eventually_not_const` and `P0070.exists_isUniform` it follows that a
definable function that is locally constant outside a finite set has finite image
(`P0070.finite_range`).
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u

namespace P0070

variable {L : Language} {K : Type u} [Field K] [ValField K] [L.Structure K] [CMin L K]
  {h : K → K} {p : K} {ρ ρ₁ γ : Γ K} {g : Γ K → Γ K}

theorem v_div_sub_div_lt {a b c d : K} (ha : a ≠ 0) (hab : v b = v a)
    (h : v (d * a - b * c) < v c * v a) : v (d / b - c / a) < v (c / a) := by
  have ha₀ : 0 < v a := (Valuation.pos_iff v).2 ha
  have hb : b ≠ 0 := (Valuation.pos_iff v).1 (hab ▸ ha₀)
  rw [div_sub_div _ _ hb ha, map_div₀, map_div₀, map_mul v b a, hab,
    div_lt_div_iff₀ (mul_pos ha₀ ha₀) ha₀, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h ha₀

namespace IsUniform

variable (H : IsUniform h p ρ ρ₁ g)
include H

/-- The value of `k x = h (p + x) - h p`. -/
theorem v_k {x : K} (h₁ : ρ < v x) (h₂ : v x < ρ₁) : v (h (p + x) - h p) = g (v x) := by
  have h₃ := H.eq p (p + x) (by simpa using H.pos) (by simpa using h₂) (by simpa using h₁)
  simpa using h₃

variable [Ample K]

theorem v_lt (hh : Def[L, K] h) (h₁ : ρ < γ) (h₂ : γ < ρ₁) {a b : K} (ha : v (a - p) < ρ₁)
    (hb : v (b - p) < ρ₁) (hab : v (a - b) < γ) : v (h a - h b) < g γ := by
  obtain ⟨γ', h₃, h₄⟩ := exists_between (max_lt h₁ hab)
  rw [max_lt_iff] at h₃
  obtain ⟨z, rfl⟩ := exists_v_sub_eq b γ'
  have hz : v (z - p) < ρ₁ := v_sub_lt (h₄.trans h₂) hb
  have h₅ : v (z - a) = v (z - b) := by
    rw [v_sub_comm z a, v_sub_comm z b]
    exact v_sub_eq_of_lt (v_sub_comm z b ▸ h₃.2)
  refine lt_of_le_of_lt ?_ (H.strictMonoOn hh ⟨h₃.1, h₄.trans h₂⟩ ⟨h₁, h₂⟩ h₄)
  rw [← sub_sub_sub_cancel_left (h b) (h a) (h z)]
  refine (Valuation.map_sub v _ _).trans (max_le (H.eq b z hb hz h₃.1).le ?_)
  rw [H.eq a z ha hz (h₅ ▸ h₃.1), h₅]

/-- Let `k x = h (p + x) - h p`. If `v t = 1` and if `v x` and `v y` are close to `ρ`, then the
quotients `k (t * x) / k x` and `k (t * y) / k y` have the same leading term. -/
theorem exists_forall_lt (hh : Def[L, K] h) : ∃ ρ₂, ρ < ρ₂ ∧ ρ₂ ≤ ρ₁ ∧ ∀ t x y, v t = 1 →
    ρ < v x → v x < ρ₂ → ρ < v y → v y < ρ₂ →
      v ((h (p + t * x) - h p) * (h (p + y) - h p) - (h (p + t * y) - h p) * (h (p + x) - h p)) <
        v (h (p + x) - h p) * v (h (p + y) - h p) := by
  -- `X t w x`: the leading term of `k (t * x) / k x` is the leading term of `w`
  let X : K → K → K → Prop := fun t w x =>
    v (h (p + t * x) - h p - w * (h (p + x) - h p)) < v (h (p + x) - h p)
  have hX₁ (t w w' x : K) (hw : v (w' - w) < 1) (h₁ : X t w x) : X t w' x := by
    have h₂ : 0 < v (h (p + x) - h p) := zero_le.trans_lt h₁
    have h₃ : h (p + t * x) - h p - w' * (h (p + x) - h p) =
      (h (p + t * x) - h p - w * (h (p + x) - h p)) - (w' - w) * (h (p + x) - h p) := by ring
    change v _ < _
    rw [h₃]
    refine Valuation.map_sub_lt v h₁ ?_
    rw [map_mul]
    exact mul_lt_of_lt_one_left h₂ hw
  have hX₂ (t t' w x : K) (ht : v t = 1) (ht' : v (t' - t) < 1) (hx : ρ < v x) (hx' : v x < ρ₁)
      (h₁ : X t w x) : X t' w x := by
    have h₀ : 0 < v x := zero_le.trans_lt hx
    have ht₁ : v t' = 1 := by
      rw [← sub_add_cancel t' t, Valuation.map_add_eq_of_lt_right v (ht ▸ ht'), ht]
    have h₂ : v (h (p + t' * x) - h (p + t * x)) < v (h (p + x) - h p) := by
      rw [H.v_k hx hx']
      refine H.v_lt hh hx hx' (by simpa [ht₁] using hx') (by simpa [ht] using hx') ?_
      rw [add_sub_add_left_eq_sub, ← sub_mul, map_mul]
      exact mul_lt_of_lt_one_left h₀ ht'
    have h₃ : h (p + t' * x) - h p - w * (h (p + x) - h p) =
      (h (p + t' * x) - h (p + t * x)) + (h (p + t * x) - h p - w * (h (p + x) - h p)) := by ring
    change v _ < _
    rw [h₃]
    exact Valuation.map_add_lt v h₂ h₁
  -- for given `t` and `w` the property `X t w x` does not depend on `x` if `v x` is close to `ρ`
  let R : K → K → Γ K → Prop := fun t w δ => δ ≤ ρ₁ ∧
    ((∀ x, ρ < v x → v x < δ → X t w x) ∨ ∀ x, ρ < v x → v x < δ → ¬ X t w x)
  have hanti (t w : K) (δ δ' : Γ K) (hδ : δ' ≤ δ) (h₁ : R t w δ) : R t w δ' :=
    ⟨hδ.trans h₁.1, h₁.2.imp (fun h₂ x hx hx' => h₂ x hx (hx'.trans_le hδ))
      fun h₂ x hx hx' => h₂ x hx (hx'.trans_le hδ)⟩
  have h₁ (t w : K) : ∃ δ, ρ < δ ∧ R t w δ := by
    obtain ⟨δ, hδ, h₂⟩ := exists_right (L := L) (P := X t w) (by fun_prop) 0 ρ
    simp only [sub_zero, mem_Ioo, and_imp] at h₂
    exact ⟨min δ ρ₁, lt_min hδ H.lt, min_le_right _ _,
      h₂.imp (fun h₃ x hx hx' => h₃ x hx (lt_min_iff.1 hx').1)
        fun h₃ x hx hx' => h₃ x hx (lt_min_iff.1 hx').1⟩
  -- uniformly in `w`
  have h₂ (t : K) : ∃ δ, ρ < δ ∧ ∀ w, v (w - 0) ≤ 1 → R t w δ :=
    exists_gt_forall_ball (L := L) (R := fun w δ => R t w δ) (by fun_prop)
      (fun w w' δ _ hw h₃ => ⟨h₃.1, h₃.2.imp (fun h₄ x hx hx' => hX₁ t w w' x hw (h₄ x hx hx'))
        fun h₄ x hx hx' h₅ => h₄ x hx hx' (hX₁ t w' w x (v_sub_comm w w' ▸ hw) h₅)⟩)
      (fun w δ δ' _ hδ => hanti t w δ δ' hδ) fun w _ => h₁ t w
  -- uniformly in `t`
  obtain ⟨ρ₂, hρ₂, h₃⟩ := exists_gt_forall_ball (L := L) (p := 0) (γ := 1) (ρ := ρ)
    (R := fun t δ => v t = 1 → ∀ w, v (w - 0) ≤ 1 → R t w δ) (by fun_prop)
    (fun t t' δ _ ht h₃ ht₁ w hw => by
      have ht₂ : v t = 1 := by
        rw [← sub_add_cancel t t', Valuation.map_add_eq_of_lt_right v
          (ht₁ ▸ v_sub_comm t t' ▸ ht), ht₁]
      obtain ⟨h₄, h₅⟩ := h₃ ht₂ w hw
      exact ⟨h₄, h₅.imp
        (fun h₆ x hx hx' => hX₂ t t' w x ht₂ ht hx (hx'.trans_le h₄) (h₆ x hx hx'))
        fun h₆ x hx hx' h₇ => h₆ x hx hx' (hX₂ t' t w x ht₁ (v_sub_comm t t' ▸ ht) hx
          (hx'.trans_le h₄) h₇)⟩)
    (fun t δ δ' _ hδ h₃ ht w hw => hanti t w δ δ' hδ (h₃ ht w hw))
    fun t _ => (h₂ t).imp fun δ hδ => ⟨hδ.1, fun _ => hδ.2⟩
  have hρ₂' : ρ₂ ≤ ρ₁ := (h₃ 1 (by simp) (by simp) 1 (by simp)).1
  refine ⟨ρ₂, hρ₂, hρ₂', fun t x y ht hx hx' hy hy' => ?_⟩
  have hk : v (h (p + y) - h p) = g (v y) := H.v_k hy (hy'.trans_le hρ₂')
  have hk₀ : v (h (p + y) - h p) ≠ 0 := hk ▸ H.apply_ne_zero hy (hy'.trans_le hρ₂')
  have hk₁ : h (p + y) - h p ≠ 0 := (Valuation.ne_zero_iff v).1 hk₀
  have hty : v (t * y) = v y := by rw [map_mul, ht, one_mul]
  have hk₂ : v (h (p + t * y) - h p) = g (v y) := by
    rw [H.v_k (hty ▸ hy) (hty ▸ hy'.trans_le hρ₂'), hty]
  let w : K := (h (p + t * y) - h p) / (h (p + y) - h p)
  have hw : v (w - 0) ≤ 1 := by
    rw [sub_zero, map_div₀, hk₂, ← hk, div_self hk₀]
  have h₄ : X t w y := by
    change v _ < _
    rw [div_mul_cancel₀ _ hk₁, sub_self, map_zero]
    exact pos_iff_ne_zero.2 hk₀
  have h₅ : X t w x := (h₃ t (by simp [ht]) ht w hw).2.resolve_right (fun h₆ => h₆ y hy hy' h₄)
    x hx hx'
  have h₆ : (h (p + t * x) - h p) * (h (p + y) - h p) -
      (h (p + t * y) - h p) * (h (p + x) - h p) =
        (h (p + t * x) - h p - w * (h (p + x) - h p)) * (h (p + y) - h p) := by
    simp only [w]
    field_simp
  rw [h₆, map_mul]
  exact mul_lt_mul_of_pos_right h₅ (pos_iff_ne_zero.2 hk₀)

/-- There are no such functions. -/
theorem false (hh : Def[L, K] h) : False := by
  obtain ⟨ρ₂, hρ₂, hρ₂', h₁⟩ := H.exists_forall_lt hh
  -- an element `u` of value slightly larger than `1`
  obtain ⟨β, hβ, hβ'⟩ := exists_between hρ₂
  obtain ⟨u, hu, hu'⟩ : ∃ u : K, 1 < v u ∧ ρ * v u = β := by
    obtain ⟨u, hu⟩ := exists_v_eq (β / ρ)
    exact ⟨u, hu ▸ (one_lt_div₀ (pos_iff_ne_zero.2 H.ne_zero)).2 hβ,
      hu ▸ mul_div_cancel₀ _ H.ne_zero⟩
  have hu₀ : 0 < v u := zero_lt_one.trans hu
  -- the quotients `k (u * x) / k x`
  let Ψ : K → K := fun x => (h (p + u * x) - h p) / (h (p + x) - h p)
  have hx₁ {x : K} (hx : ρ < v x) (hx' : v (u * x) < ρ₂) : v x < v (u * x) ∧ β < v (u * x) := by
    rw [map_mul]
    exact ⟨lt_mul_of_one_lt_left (zero_le.trans_lt hx) hu,
      hu' ▸ mul_comm ρ (v u) ▸ mul_lt_mul_of_pos_left hx hu₀⟩
  have hk {x : K} (hx : ρ < v x) (hx' : v (u * x) < ρ₂) : v (h (p + x) - h p) = g (v x) ∧
      g (v x) ≠ 0 := by
    have h₂ := ((hx₁ hx hx').1.trans hx').trans_le hρ₂'
    exact ⟨H.v_k hx h₂, H.apply_ne_zero hx h₂⟩
  have hk' {x : K} (hx : ρ < v x) (hx' : v (u * x) < ρ₂) :
      v (h (p + u * x) - h p) = g (v (u * x)) :=
    H.v_k (hβ.trans (hx₁ hx hx').2) (hx'.trans_le hρ₂')
  -- their values are not bounded
  have h₂ (η : Γ K) : ∃ x, ρ < v x ∧ v (u * x) < ρ₂ ∧ η < v (Ψ x) := by
    have hgβ : g β ≠ 0 := H.apply_ne_zero hβ (hβ'.trans_le hρ₂')
    obtain ⟨η', hη⟩ := exists_gt η
    have hη' : 0 < η' := zero_le.trans_lt hη
    obtain ⟨γ, hγ, hγ'⟩ := H.exists_lt hh (div_ne_zero hgβ hη'.ne')
    obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hγ.1 ((lt_div_iff₀ hu₀).2 (hu' ▸ hβ')))
    obtain ⟨x, rfl⟩ := exists_v_eq δ
    have hx' : v (u * x) < ρ₂ := by
      rw [map_mul, mul_comm]
      exact (lt_div_iff₀ hu₀).1 (lt_min_iff.1 hδ').2
    refine ⟨x, hδ, hx', hη.trans ?_⟩
    have h₃ : g (v x) < g β / η' :=
      (H.strictMonoOn hh ⟨hδ, (lt_min_iff.1 hδ').1.trans hγ.2⟩ hγ (lt_min_iff.1 hδ').1).trans hγ'
    have h₄ : g β < g (v (u * x)) := H.strictMonoOn hh ⟨hβ, hβ'.trans_le hρ₂'⟩
      ⟨hβ.trans (hx₁ hδ hx').2, hx'.trans_le hρ₂'⟩ (hx₁ hδ hx').2
    simp only [Ψ, map_div₀]
    rw [hk' hδ hx', (hk hδ hx').1, lt_div_iff₀ (pos_iff_ne_zero.2 (hk hδ hx').2), mul_comm]
    exact ((lt_div_iff₀ hη').1 h₃).trans h₄
  -- so all leading terms of large value are obtained
  obtain ⟨η₀, h₃⟩ := exists_top (L := L) (P := fun z => ∃ x, ρ < v x ∧ v (u * x) < ρ₂ ∧
    v (z - Ψ x) < v z) (by fun_prop) 0
  have h₄ : ∀ z, v (z - 0) ∈ Ioi η₀ → ∃ x, ρ < v x ∧ v (u * x) < ρ₂ ∧ v (z - Ψ x) < v z := by
    refine h₃.resolve_right fun h₃ => ?_
    obtain ⟨x, hx, hx', h₄⟩ := h₂ η₀
    exact h₃ (Ψ x) (by simpa using h₄) ⟨x, hx, hx', by simpa using zero_le.trans_lt h₄⟩
  obtain ⟨η, hη⟩ := exists_gt η₀
  obtain ⟨δ, hδ⟩ := exists_eventually (L := L) (p := 0) (γ := η) (P := fun z δ =>
      ∃ x, v x = δ ∧ ρ < v x ∧ v (u * x) < ρ₂ ∧ v (z - Ψ x) < v z) (by fun_prop) (by
    filter_upwards [eventually_gen_eq] with z hz
    obtain ⟨x, hx⟩ := h₄ z (hz ▸ hη)
    exact ⟨v x, x, rfl, hx⟩)
  -- two generic elements with the same value of `v x`
  obtain ⟨z, ⟨x, rfl, hx, hx', hxz⟩, hz⟩ := (hδ.and eventually_gen_eq).exists
  obtain ⟨z', ⟨y, hyx, hy, hy', hyz⟩, hz', hzz⟩ :=
    (hδ.and (eventually_gen_eq.and (eventually_gen_ge z))).exists
  rw [sub_zero] at hz hz'
  have hx₀ : x ≠ 0 := (Valuation.pos_iff v).1 (zero_le.trans_lt hx)
  have h₅ := h₁ (y / x) (u * x) x (by rw [map_div₀, hyx, div_self (zero_le.trans_lt hx).ne'])
    (hβ.trans (hx₁ hx hx').2) hx' hx ((hx₁ hx hx').1.trans hx')
  rw [div_mul_cancel₀ _ hx₀, show y / x * (u * x) = u * y by field_simp] at h₅
  have hkx := (Valuation.ne_zero_iff v).1 ((hk hx hx').1 ▸ (hk hx hx').2)
  have h₆ : v (Ψ y - Ψ x) < v (Ψ x) :=
    v_div_sub_div_lt hkx (by rw [(hk hy hy').1, hyx, (hk hx hx').1]) h₅
  have h₈ : v (Ψ x) = η := by
    rw [← hz, ← sub_sub_cancel z (Ψ x)]
    exact Valuation.map_sub_eq_of_lt_left v hxz
  refine hzz.not_gt (v_sub_lt (hyz.trans_eq hz') (v_sub_lt (h₆.trans_eq h₈) ?_))
  rw [v_sub_comm]
  exact hxz.trans_eq hz

end IsUniform

/-- **Locally constant functions.** A definable function that is locally constant outside a finite
set takes only finitely many values. -/
theorem finite_range [Ample K] (hsat : IsSat L K) (hh : Def[L, K] h)
    (hfin : {x | ¬ ∃ δ ≠ 0, Const h x δ}.Finite) : (range h).Finite := by
  by_contra hinf
  obtain ⟨p, γ, h₁⟩ := exists_eventually_not_const hsat hh hinf
  have hγ : γ ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := h₁.exists
    exact hx fun y hy => absurd hy not_lt_zero
  obtain ⟨q, ρ, ρ₁, g, H⟩ := exists_isUniform hh h₁
    ((eventually_gen_notMem hγ hfin).mono fun x hx => not_not.1 hx)
  exact H.false hh

end P0070
