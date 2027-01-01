module

public import Formalized.P0070.Generic

/-!
# Locally constant functions that change distances in a uniform way

Let `h : K → K` be a definable function. Suppose that `h` is locally constant at the generic points
of a closed ball of radius `γ₀`, but not constant on almost all open balls of radius `γ₀` in this
ball. We show that near some point `p` the function `h` has the following form
(`P0070.exists_isUniform`): there are radii `ρ < ρ₁` and a function `g` such that

* `h` is constant on the open balls of radius `ρ`, but not on larger balls;
* `v (h y - h x) = g (v (y - x))` if `v (y - x) > ρ`, for all `x` and `y` in the open ball with
  centre `p` and radius `ρ₁`.

Then `g` is strictly increasing between `ρ` and `ρ₁` (`P0070.IsUniform.strictMonoOn`), and it takes
arbitrarily small values `≠ 0` near `ρ` (`P0070.IsUniform.exists_lt`).
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u

namespace P0070

variable {L : Language} {K : Type u} [Field K] [ValField K] [L.Structure K] [CMin L K]
  {h : K → K} {p : K} {ρ ρ₁ γ γ' : Γ K} {g : Γ K → Γ K}

/-- On the open ball with centre `p` and radius `ρ₁`, the function `h` is constant on the open balls
of radius `ρ`, but not on larger balls, and the distance of `h y` and `h x` is `g (v (y - x))` if
the distance of `y` and `x` is larger than `ρ`. -/
structure IsUniform (h : K → K) (p : K) (ρ ρ₁ : Γ K) (g : Γ K → Γ K) : Prop where
  ne_zero : ρ ≠ 0
  lt : ρ < ρ₁
  const : ∀ x, v (x - p) < ρ₁ → Const h x ρ
  not_const : ∀ x, v (x - p) < ρ₁ → ∀ δ, ρ < δ → ¬ Const h x δ
  eq : ∀ x y, v (x - p) < ρ₁ → v (y - p) < ρ₁ → ρ < v (y - x) → v (h y - h x) = g (v (y - x))

/-- Suppose that `h` is locally constant at the generic points of a closed ball of radius `γ`, but
not constant on almost all open balls of radius `γ` in this ball. Then `h` changes distances in a
uniform way near some point. -/
theorem exists_isUniform [Ample K] (hh : Def[L, K] h) (h₁ : ∀ᶠ x in gen p γ, ¬ Const h x γ)
    (h₂ : ∀ᶠ x in gen p γ, ∃ δ ≠ 0, Const h x δ) : ∃ p ρ ρ₁ g, IsUniform h p ρ ρ₁ g := by
  -- the radius `ρ`
  obtain ⟨δ₁, hδ₁⟩ := exists_eventually (L := L) (P := fun x δ => δ ≠ 0 ∧ Const h x δ)
    (by fun_prop) h₂
  have hJ {α β : Γ K} (hαβ : α ≤ β) (hβ : ∀ᶠ x in gen p γ, Const h x β) :
      ∀ᶠ x in gen p γ, Const h x α := hβ.mono fun x hx => hx.mono hαβ
  have hγ : ¬ ∀ᶠ x in gen p γ, Const h x γ := fun h₃ =>
    let ⟨_, h₄, h₅⟩ := (h₃.and h₁).exists
    h₅ h₄
  obtain ⟨ρ, hρ⟩ := exists_isLUB (L := L) (T := fun δ => ∀ᶠ x in gen p γ, Const h x δ)
    (by fun_prop) hJ (hδ₁.mono fun x hx => hx.2) hγ
  have hρ₀ : ρ ≠ 0 := fun h₃ => hδ₁.exists.elim fun x hx => hx.1 <| nonpos_iff_eq_zero.1 <|
    h₃ ▸ hρ.1 (hδ₁.mono fun x hx => hx.2)
  have hρ₁ : ∀ᶠ x in gen p γ, Const h x ρ := by
    have h₃ : ∀ᶠ x in gen p γ, ∀ δ, δ < ρ → Const h x δ := by
      refine eventually_forall (L := L) (by fun_prop) fun δ => ?_
      by_cases hδ : δ < ρ
      · obtain ⟨δ', hδ', h₄⟩ := (lt_isLUB_iff hρ).1 hδ
        exact (hJ h₄.le hδ').mono fun x hx _ => hx
      · exact .of_forall fun x hx => absurd hx hδ
    refine h₃.mono fun x hx y hy => ?_
    obtain ⟨δ, hδ, hδ'⟩ := exists_between hy
    exact hx δ hδ' y hδ
  have hργ : ρ < γ := lt_of_le_of_ne (hρ.2 fun δ hδ => le_of_not_gt fun h₃ => hγ (hJ h₃.le hδ))
    fun h₃ => hγ (h₃ ▸ hρ₁)
  have hρ₂ : ∀ᶠ x in gen p γ, ∀ δ, ρ < δ → ¬ Const h x δ := by
    refine eventually_forall (L := L) (by fun_prop) fun δ => ?_
    by_cases hδ : ρ < δ
    · exact ((not_eventually_iff (L := L) (by fun_prop)).1 fun h₃ => hδ.not_ge (hρ.1 h₃)).mono
        fun x hx _ => hx
    · exact .of_forall fun x hx => absurd hx hδ
  -- the graph of the function `g`
  let G : Γ K → Γ K → Prop := fun γ' δ =>
    ∀ᶠ x in gen p γ, ∀ᶠ y in gen x γ', v (h y - h x) = δ
  have hG : Def[L, K] fun z : Γ K × Γ K => G z.1 z.2 := by fun_prop
  have hG₁ (γ' : Γ K) : ∃ δ, G γ' δ :=
    exists_eventually (L := L) (by fun_prop) (.of_forall fun x =>
      exists_eventually (L := L) (by fun_prop) (.of_forall fun y => ⟨_, rfl⟩))
  have hG₂ {γ' δ δ' : Γ K} (h₃ : G γ' δ) (h₄ : G γ' δ') : δ = δ' := by
    obtain ⟨x, h₅, h₆⟩ := (Eventually.and h₃ h₄).exists
    obtain ⟨y, h₇, h₈⟩ := (h₅.and h₆).exists
    exact h₇.symm.trans h₈
  have hG₃ : ∀ᶠ x in gen p γ, ∀ γ', ∀ᶠ y in gen x γ', G γ' (v (h y - h x)) := by
    refine eventually_forall (L := L) (by fun_prop) fun γ' => ?_
    obtain ⟨δ, hδ⟩ := hG₁ γ'
    filter_upwards [hδ] with x hx
    filter_upwards [hx] with y hy
    rwa [hy]
  -- the radius `ρ₁`
  obtain ⟨ρ₂, hρ₂'⟩ := exists_eventually (L := L) (p := p) (γ := γ) (P := fun x ρ' => ρ < ρ' ∧
      ∀ y, ρ < v (y - x) → v (y - x) < ρ' → G (v (y - x)) (v (h y - h x))) (by fun_prop) (by
    filter_upwards [hG₃] with x hx
    obtain ⟨ρ', hρ', h₃⟩ := exists_right (L := L) (P := fun y => G (v (y - x)) (v (h y - h x)))
      (by fun_prop) x ρ
    refine ⟨ρ', hρ', fun y hy hy' => ?_⟩
    rcases h₃ with h₃ | h₃
    · exact h₃ y ⟨hy, hy'⟩
    · obtain ⟨δ, hδ, hδ'⟩ := exists_between hρ'
      obtain ⟨z, hz, hz'⟩ := ((hx δ).and eventually_gen_eq).exists
      subst hz'
      exact absurd hz (h₃ z ⟨hδ, hδ'⟩))
  obtain ⟨q, hq⟩ := (eventually_gen_ball (hρ₁.and (hρ₂.and hρ₂'))).exists
  choose g hg using hG₁
  have h₀ : ρ < ρ₂ := (hq q (by simpa using zero_le.trans_lt hργ)).2.2.1
  refine ⟨q, ρ, min ρ₂ γ, g, hρ₀, lt_min h₀ hργ, fun x hx => (hq x (lt_min_iff.1 hx).2).1,
    fun x hx => (hq x (lt_min_iff.1 hx).2).2.1, fun x y hx hy hxy => ?_⟩
  exact hG₂ ((hq x (lt_min_iff.1 hx).2).2.2.2 y hxy
    (v_sub_lt (lt_min_iff.1 hy).1 (v_sub_comm x q ▸ (lt_min_iff.1 hx).1))) (hg _)

namespace IsUniform

variable (H : IsUniform h p ρ ρ₁ g)
include H

theorem pos : 0 < ρ₁ := zero_le.trans_lt H.lt

theorem le_of_lt (h₁ : ρ < γ) (h₂ : γ < γ') (h₃ : γ' < ρ₁) : g γ ≤ g γ' := by
  obtain ⟨y, rfl⟩ := exists_v_sub_eq p γ
  obtain ⟨z, rfl⟩ := exists_v_sub_eq p γ'
  have h₀ : v (p - p) < ρ₁ := by simpa using H.pos
  have h₄ : v (z - y) = v (z - p) := by
    rw [v_sub_comm z y, v_sub_comm z p]
    exact v_sub_eq_of_lt (v_sub_comm z p ▸ h₂)
  have h₅ := H.eq p y h₀ (h₂.trans h₃) h₁
  have h₆ := H.eq p z h₀ h₃ (h₁.trans h₂)
  have h₇ := H.eq y z (h₂.trans h₃) h₃ (h₄ ▸ h₁.trans h₂)
  rw [← h₅, ← sub_sub_sub_cancel_left (h p) (h y) (h z)]
  exact (Valuation.map_sub v _ _).trans (max_le h₆.le (h₇.trans (congrArg g h₄)).le)

theorem apply_ne_zero (h₁ : ρ < γ) (h₂ : γ < ρ₁) : g γ ≠ 0 := by
  intro h₃
  have h₀ : v (p - p) < ρ₁ := by simpa using H.pos
  refine H.not_const p h₀ γ h₁ fun y hy => ?_
  obtain ⟨z, rfl⟩ := exists_v_sub_eq p γ
  have h₄ : v (z - y) = v (z - p) := by
    rw [v_sub_comm z y, v_sub_comm z p]
    exact v_sub_eq_of_lt (v_sub_comm z p ▸ hy)
  have h₅ := H.eq p z h₀ h₂ h₁
  have h₆ := H.eq y z (hy.trans h₂) h₂ (h₄ ▸ h₁)
  rw [h₃, Valuation.zero_iff, sub_eq_zero] at h₅
  rw [h₄, h₃, Valuation.zero_iff, sub_eq_zero] at h₆
  rw [← h₅, h₆]

variable [Ample K]

/-- The function `h` maps the generic points of the closed ball with centre `p` and radius `γ` to
generic points of the closed ball with centre `h p` and radius `g γ`. -/
theorem tendsto (hh : Def[L, K] h) (h₁ : ρ < γ) (h₂ : γ < ρ₁) :
    Tendsto h (gen p γ) (gen (h p) (g γ)) := by
  have h₀ : v (p - p) < ρ₁ := by simpa using H.pos
  rw [tendsto_iff_eventually]
  intro P hP
  obtain ⟨A, hA, hP⟩ := eventually_gen.1 hP
  have h₃ : ∀ a ∈ A, ∀ᶠ x in gen p γ, g γ ≤ v (h x - a) := by
    intro a _
    by_contra h₃
    have h₄ := (not_eventually_iff (L := L) (by fun_prop)).1 h₃
    obtain ⟨x, hx, hx'⟩ := (h₄.and eventually_gen_eq).exists
    obtain ⟨y, hy, hy', hxy⟩ := (h₄.and (eventually_gen_eq.and (eventually_gen_ge x))).exists
    have h₅ : v (y - x) = γ := (v_sub_le hy'.le (v_sub_comm x p ▸ hx'.le)).antisymm hxy
    have h₆ := H.eq x y (hx' ▸ h₂) (hy' ▸ h₂) (h₅ ▸ h₁)
    rw [h₅] at h₆
    exact (v_sub_lt (not_le.1 hy) (v_sub_comm a (h x) ▸ not_le.1 hx)).ne h₆
  filter_upwards [(eventually_all_finite hA).2 h₃, eventually_gen_eq] with x hx hx'
  exact hP _ (hx' ▸ H.eq p x h₀ (hx' ▸ h₂) (hx' ▸ h₁)).le hx

/-- Generic points of the closed ball with centre `h p` and radius `g γ` are values of `h` at points
with the distance `γ` from `p`. -/
theorem eventually_exists (hh : Def[L, K] h) (h₁ : ρ < γ) (h₂ : γ < ρ₁) :
    ∀ᶠ z in gen (h p) (g γ), ∃ x, v (x - p) = γ ∧ h x = z := by
  by_contra h₃
  have h₄ := (H.tendsto hh h₁ h₂).eventually ((not_eventually_iff (L := L) (by fun_prop)).1 h₃)
  obtain ⟨x, hx, hx'⟩ := (h₄.and eventually_gen_eq).exists
  exact hx ⟨x, hx', rfl⟩

/-- The function `g` is strictly increasing. -/
theorem strictMonoOn (hh : Def[L, K] h) : StrictMonoOn g (Ioo ρ ρ₁) := by
  intro γ h₁ γ' h₂ h₃
  refine lt_of_le_of_ne (H.le_of_lt h₁.1 h₃ h₂.2) fun h₄ => ?_
  have h₅ := H.eventually_exists hh h₁.1 h₁.2
  rw [h₄] at h₅
  obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, hxy⟩ := (h₅.and (H.eventually_exists hh h₂.1 h₂.2)).exists
  have h₆ : v (y - x) = γ' := by
    rw [← hy, v_sub_comm y x, v_sub_comm y p]
    exact v_sub_eq_of_lt (by rwa [hx, v_sub_comm p y, hy])
  have h₇ := H.eq x y (hx ▸ h₁.2) (hy ▸ h₂.2) (h₆ ▸ h₂.1)
  rw [hxy, sub_self, map_zero, h₆] at h₇
  exact H.apply_ne_zero h₂.1 h₂.2 h₇.symm

/-- The function `g` takes arbitrarily small values. -/
theorem exists_lt (hh : Def[L, K] h) {ε : Γ K} (hε : ε ≠ 0) : ∃ γ ∈ Ioo ρ ρ₁, g γ < ε := by
  by_contra! hno
  -- the function `h` takes infinitely many values on the ball with radius `ρ₁`
  have hinf : {z | ∃ x, v (x - p) < ρ₁ ∧ h x = z}.Infinite := by
    obtain ⟨γ, h₁, h₂⟩ := exists_between H.lt
    exact infinite_of_eventually_gen (H.apply_ne_zero h₁ h₂)
      ((H.eventually_exists hh h₁ h₂).mono fun z ⟨x, hx, hxz⟩ => ⟨x, hx ▸ h₂, hxz⟩)
  obtain ⟨_, ⟨x, hx, rfl⟩, η, hη, hz⟩ := exists_ball (L := L) (by fun_prop) hinf
  -- points near `h x` are values of `h` on the closed ball with centre `x` and radius `ρ`
  refine infinite_of_ball (p := h x) (γ := min η ε)
    (by rcases min_choice η ε with h₁ | h₁ <;> rw [h₁] <;> assumption) (fun z hz' => ?_)
    (finite_values (L := L) hh x ρ)
  obtain ⟨y, hy, rfl⟩ := hz z (lt_min_iff.1 hz').1
  refine ⟨y, not_lt.1 fun h₁ => ?_, H.const y hy, rfl⟩
  have h₂ := H.eq x y hx hy h₁
  exact (h₂ ▸ hno _ ⟨h₁, v_sub_lt hy (v_sub_comm x p ▸ hx)⟩).not_gt (lt_min_iff.1 hz').2

end IsUniform

end P0070
