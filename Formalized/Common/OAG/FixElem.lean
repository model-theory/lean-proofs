module

public import Formalized.Common.OAG.FixClass
import Mathlib.Tactic

/-!
# Fixing one more element of the group

Let `G` be an ordered abelian group that is an `ℵ₁`-monster model, and `D` its divisible hull. Let
`α₀` be an automorphism that is controlled over the element `γ` of `G`, for the countable subspaces
`A₀ ≤ A` of `D` (`OAG.IsControlled`). Then there is an automorphism that agrees with `α₀` on `A` and
fixes `γ` (`OAG.IsControlled.exists_fix`).

By `OAG.IsControlled.exists_fix_classes` there is an automorphism `α` that agrees with `α₀` on `A`
and fixes the classes of all elements of `ℚ γ` in `D ⧸ G`. We look at the largest convex subspace
`C` such that `γ` is not in `A + C`, and correct `α` with `OAG.IsMonster.exists_fix_elem`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OAG

universe u

variable {D : Type u} [AddCommGroup D] [LinearOrder D] [IsOrderedAddMonoid D] [Module ℚ D]
  [IsStrictOrderedModule ℚ D] {G : AddSubgroup D}

/-! ### Cores -/

theorem core_le_core {u v : D} (hu : u ≠ 0) (h : |u| ≤ |v|) : core u ≤ core v := by
  have hv : v ≠ 0 := by
    rintro rfl
    rw [abs_zero] at h
    exact hu (abs_nonpos_iff.1 h)
  exact le_core hv (isConvex_core hu) fun h' => self_notMem_core hu (isConvex_core hu h h')

theorem core_sub_eq {v v' : D} (hv : v ≠ 0) (hv' : v' ∈ core v) : core (v - v') = core v := by
  have h₁ : v - v' ∉ core v := fun h => self_notMem_core hv <| by
    have := add_mem h hv'
    rwa [sub_add_cancel] at this
  have h₀ : v - v' ≠ 0 := fun h => h₁ (h ▸ zero_mem _)
  refine le_antisymm (le_core hv (isConvex_core h₀) fun h => ?_) (le_core h₀ (isConvex_core hv) h₁)
  have h₂ : hull v ≤ core (v - v') := (isConvex_core h₀).hull_le_iff.2 h
  exact self_notMem_core h₀ (sub_mem h (h₂ ((core_lt_hull hv).le hv')))

theorem isLocal_mem_sup {A : Submodule ℚ D} {v : D} (hv : v ∉ A) :
    IsLocal fun C : Submodule ℚ D => v ∈ A ⊔ C where
  mono _ _ h hC := sup_le_sup_left h A hC
  bot := by rwa [sup_bot_eq]
  exists_mem C hC hP := by
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hP
    exact ⟨c, hc, Submodule.mem_sup.2 ⟨a, ha, c, self_mem_hull c, rfl⟩⟩

namespace IsControlled

variable {A₀ A : Submodule ℚ D} {γ : D} {α₀ : autGroup G}

/-- **Fixing one more element.** If the automorphism `α₀` is controlled over `γ` for the subspaces
`A₀ ≤ A`, then there is an automorphism that agrees with `α₀` on `A` and fixes `γ`. -/
theorem exists_fix (h : IsControlled G A₀ A γ α₀) (hG : IsMonster G) :
    ∃ β : autGroup G, (∀ a ∈ A, β a = α₀ a) ∧ β γ = γ := by
  have := h.countable
  have := h.countable_left
  obtain ⟨α, hα, hαZ⟩ := h.exists_fix_classes hG
  have hα₀ (a : D) (ha : a ∈ A₀) : α a = a := (hα a (h.le ha)).trans (h.apply_eq a ha)
  -- the case that `γ` is in `A`
  by_cases hγA : γ ∈ A
  · obtain ⟨σ, -, h₂, h₃, -⟩ := h.exists_move 0 (zero_mem A₀) γ hγA
    rw [h₂] at h₃
    exact ⟨α, hα, hα₀ γ h₃⟩
  -- the classes of the elements of `A + ℚ γ`
  have hαY {y : D ⧸ G} (hy : y ∈ modG G A₀ ⊔ modG G (ℚ ∙ γ)) : autGroup.quot α y = y :=
    quot_eq_of_mem_sup hα₀ hαZ hy
  have hAY (a : D) (ha : a ∈ A) : (a : D ⧸ G) ∈ modG G A ⊔ modG G (ℚ ∙ γ) :=
    AddSubgroup.mem_sup_left (mk_mem_modG ha)
  have hY : modG G A₀ ⊔ modG G (ℚ ∙ γ) ≤ modG G A ⊔ modG G (ℚ ∙ γ) :=
    sup_le_sup_right (modG_mono h.le) _
  have hqY {a : D} (ha : a ∈ A₀) (q : ℚ) :
      ((q • (γ - a) : D) : D ⧸ G) ∈ modG G A₀ ⊔ modG G (ℚ ∙ γ) := by
    rw [smul_sub, sub_eq_neg_add, QuotientAddGroup.mk_add]
    exact add_mem (AddSubgroup.mem_sup_left (mk_mem_modG (neg_mem (A₀.smul_mem q ha))))
      (AddSubgroup.mem_sup_right (mk_mem_modG
        (Submodule.smul_mem _ q (Submodule.mem_span_singleton_self γ))))
  -- the largest convex subspace `C` such that `γ` is not in `A + C`
  have hloc := isLocal_mem_sup hγA
  obtain ⟨C, hCdef⟩ : ∃ C, C = largest fun C : Submodule ℚ D => γ ∈ A ⊔ C := ⟨_, rfl⟩
  have hC : IsConvex C := hCdef ▸ hloc.isConvex_largest
  have hγC : γ ∉ A ⊔ C := hCdef ▸ hloc.not_largest
  have hγa {a : D} (ha : a ∈ A) : γ - a ≠ 0 := fun h => hγA (sub_eq_zero.1 h ▸ ha)
  have hγaC {a : D} (ha : a ∈ A) : γ - a ∉ A ⊔ C := fun h' => hγC <| by
    rw [← add_sub_cancel a γ]
    exact add_mem (Submodule.mem_sup_left ha) h'
  have hCle {a : D} (ha : a ∈ A) : C ≤ core (γ - a) :=
    le_core (hγa ha) hC fun h' => hγaC ha (Submodule.mem_sup_right h')
  have hone {a : D} (ha : a ∈ A) : ∃ a' ∈ A₀, |γ - a'| ≤ |γ - a| := by
    obtain ⟨σ, -, -, h₃, h₄⟩ := h.exists_rel (zero_mem A₀) ha
      (r := fun v v' => |γ - v| ≤ |γ - v'|) (fun _ _ => le_total _ _) fun σ _ h₂ v v' hv => by
        have := (autGroup.abs_le_abs_iff σ).2 hv
        rwa [map_sub, map_sub, h₂] at this
    exact ⟨_, h₃, h₄⟩
  by_cases hL : ∃ a ∈ A, core (γ - a) = C
  swap
  · -- first case: `C` is not of the form `core (γ - a)`
    push Not at hL
    have hlt {a : D} (ha : a ∈ A₀) : C < core (γ - a) :=
      lt_of_le_of_ne (hCle (h.le ha)) (hL a (h.le ha)).symm
    have hex {K : Submodule ℚ D} (hK : IsConvex K) (hCK : C < K) : ∃ a' ∈ A₀, γ - a' ∈ K := by
      obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 (hloc.of_lt hK (hCdef ▸ hCK))
      obtain ⟨a', ha', h₂⟩ := hone ha
      have h₃ : γ - a = c := by rw [← hac, add_sub_cancel_left]
      exact ⟨a', ha', hK h₂ (h₃ ▸ hc)⟩
    have hconv : IsConvex (⨅ a : A₀, core (γ - a)) :=
      .iInf fun a => isConvex_core (hγa (h.le a.2))
    have hCeq : C = ⨅ a : A₀, core (γ - a) := by
      refine le_antisymm (le_iInf fun a => (hlt a.2).le) ?_
      by_contra hcon
      obtain ⟨a', ha', h₁⟩ := hex hconv (hC.lt_of_not_le hconv hcon)
      exact self_notMem_core (hγa (h.le ha')) ((Submodule.mem_iInf _).1 h₁ ⟨a', ha'⟩)
    have hstab {a : D} (ha : a ∈ A₀) : α ∈ autGroup.stabilizer G (core (γ - a)) := by
      obtain ⟨a', ha', h₁⟩ := hex (isConvex_core (hγa (h.le ha))) (hlt ha)
      have h₂ : (γ - a) - (γ - a') = a' - a := by abel
      rw [← core_sub_eq (hγa (h.le ha)) h₁, h₂]
      exact autGroup.mem_stabilizer_core α (hα₀ _ (sub_mem ha' ha))
    have hCb : IsBasic G C := by
      rw [hCeq]
      exact isBasic_iInf fun a => hG.isBasic_core _
    have hαC : α ∈ autGroup.stabilizer G C := by
      rw [hCeq]
      exact autGroup.mem_stabilizer_iInf α fun a : A₀ => hstab a.2
    have hd : α γ - γ ∈ C := by
      rw [hCeq, Submodule.mem_iInf]
      intro a
      obtain ⟨a', ha', h₁⟩ := hex (isConvex_core (hγa (h.le a.2))) (hlt a.2)
      have : α γ - γ = α (γ - a') - (γ - a') := by
        rw [map_sub, hα₀ a' ha']
        abel
      rw [this]
      exact sub_mem (((autGroup.mem_stabilizer α).1 (hstab a.2) _).2 h₁) h₁
    have hq (q : ℚ) : ((q • γ : D) : D ⧸ G) ∈ modG G A₀ ⊔ modG G (ℚ ∙ γ) := by
      simpa using hqY (zero_mem A₀) q
    obtain ⟨β, hβ, -, hβγ⟩ := hG.exists_fix_elem (hG.isTall hCb) (hG.isTall hCb) le_rfl hαC hαC hAY
      (fun _ _ h => h) (fun _ _ h => h) (fun q => hY (hq q)) (fun q => hαY (hq q)) hγC hd
      fun h => absurd h hγC
    exact ⟨β, fun a ha => (hβ a ha).trans (hα a ha), hβγ⟩
  -- second case: `C` is the core of `γ - a₀` for an element `a₀` of `A₀`
  obtain ⟨a₁, ha₁, ha₁C⟩ := hL
  obtain ⟨a₀, ha₀, h₁⟩ := hone ha₁
  have hcore : core (γ - a₀) = C :=
    le_antisymm ((core_le_core (hγa (h.le ha₀)) h₁).trans_eq ha₁C) (hCle (h.le ha₀))
  obtain ⟨γ', hγ'⟩ : ∃ γ', γ' = γ - a₀ := ⟨_, rfl⟩
  have hγ'₀ : γ' ≠ 0 := hγ' ▸ hγa (h.le ha₀)
  have hγ'C : γ' ∉ A ⊔ C := hγ' ▸ hγaC (h.le ha₀)
  have hq (q : ℚ) : ((q • γ' : D) : D ⧸ G) ∈ modG G A₀ ⊔ modG G (ℚ ∙ γ) := hγ' ▸ hqY ha₀ q
  rw [← hγ'] at hcore
  suffices ∃ β : autGroup G, (∀ a ∈ A, β a = α a) ∧
      (∀ y ∈ modG G A ⊔ modG G (ℚ ∙ γ), autGroup.quot β y = autGroup.quot α y) ∧ β γ' = γ' by
    obtain ⟨β, hβ, -, hβγ⟩ := this
    refine ⟨β, fun a ha => (hβ a ha).trans (hα a ha), ?_⟩
    have h₂ : γ = a₀ + γ' := by rw [hγ', add_sub_cancel]
    rw [h₂, map_add, hβ a₀ (h.le ha₀), hα₀ a₀ ha₀, hβγ]
  have hCσ (σ : autGroup G) (hσa : σ a₀ = a₀) (hσγ : σ γ = γ) : σ ∈ autGroup.stabilizer G C := by
    rw [← hcore]
    exact autGroup.mem_stabilizer_core σ (by rw [hγ', map_sub, hσa, hσγ])
  obtain ⟨C₁, C₂, hC₁, hC₂, hC₁C, hCC₂, hαC₁, hαC₂, hAC, hYC, hout⟩ :=
    h.exists_spaces hG le_rfl hα₀ hαZ ha₀ hC hCσ (C' := fun m => core ((α ^ m) γ'))
      (fun m => hG.isBasic_core _) fun m v => by rw [autGroup.mem_core_iff, hcore]
  by_cases hC₂C : C₂ = C
  · rw [hC₂C] at hC₂ hαC₂ hout
    refine hG.exists_fix_elem (hG.isTall hC₂) (hG.isTall hC₂) le_rfl hαC₂ hαC₂ hAY
      (fun _ _ h => h) (fun _ _ h => h) (fun q => hY (hq q)) (fun q => hαY (hq q)) hγ'C ?_
      fun h => absurd h hγ'C
    rcases hout γ' (hcore ▸ self_notMem_core hγ'₀) with ⟨y, hy, hy₀, hCy, hγy⟩ | ⟨a, ha, haC, hγa⟩
    · have h₂ : core γ' = height G y :=
        le_antisymm (hcore.trans_le hCy) (le_core hγ'₀ (isConvex_height y) hγy)
      have h₃ := hG.sub_mem_height hγ'₀ h₂ (autGroup.mem_stabilizer_height α (hαY hy))
        (self_mem_hull γ')
      rwa [← h₂, hcore] at h₃
    · have ha₀ : a ≠ 0 := fun h => haC (h ▸ zero_mem C)
      have h₂ : core a = core γ' := le_antisymm (le_core hγ'₀ (isConvex_core ha₀) hγa)
        (le_core ha₀ (isConvex_core hγ'₀) (hcore ▸ haC))
      have h₃ := autGroup.sub_mem_core α ha₀ (hα₀ a ha)
        ((mem_iff_core_lt hγ'₀ (isConvex_hull a)).2 (h₂ ▸ core_lt_hull ha₀))
      rwa [h₂, hcore] at h₃
  · have hγC₂ : γ' ∈ C₂ := (mem_iff_core_lt hγ'₀ hC₂.isConvex).2
      (hcore.trans_lt (lt_of_le_of_ne hCC₂ (Ne.symm hC₂C)))
    exact hG.exists_fix_elem (hG.isTall hC₁) (hG.isTall hC₂) (hC₁C.trans hCC₂) hαC₁ hαC₂ hAY hAC hYC
      (fun q => hY (hq q)) (fun q => hαY (hq q)) (fun h => hγ'C (sup_le_sup_left hC₁C A h))
      (sub_mem (((autGroup.mem_stabilizer α).1 hαC₂ _).2 hγC₂) hγC₂) fun _ => hγC₂

end IsControlled

end OAG
