module

public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# P0086: intersections of many subgroups

Let `R` be a normal subgroup of the group `G`, and let `(U j)`, for `j ∈ ℤ`, be a family of
subgroups with a bounded finite index such that `U j ⊔ R = ⊤` for all `j`. Under a finiteness
condition we show that for every number `r` there is a set `J` with `r` elements such that the
intersection of the groups `U j`, for `j ∈ J`, still generates `G` together with `R`
(`P0086.Tame.exists_finset_inf_sup_eq_top`).
-/

@[expose] public section

open Filter

namespace P0086.Tame

/-- Dedekind's law for a normal subgroup `N` of `X`. -/
theorem inf_sup_eq_of_le {G : Type*} [Group G] {X U N : Subgroup G} [N.Normal] (h : N ≤ X) :
    (X ⊓ U) ⊔ N = X ⊓ (U ⊔ N) := by
  refine le_antisymm (sup_le (le_inf inf_le_left (inf_le_right.trans le_sup_left))
    (le_inf h le_sup_right)) ?_
  rintro x ⟨hx, hx'⟩
  obtain ⟨u, hu, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx'
  refine Subgroup.mem_sup_of_normal_right.2 ⟨u, ⟨?_, hu⟩, n, hn, rfl⟩
  have h1 := X.mul_mem hx (X.inv_mem (h hn))
  rwa [mul_inv_cancel_right] at h1

/-- **Intersections of many subgroups.** Let `R` be a normal subgroup of `G`, and let `𝒩` be a
family of normal subgroups of `G` that lie in `R`, such that `𝒩` is closed under intersections of
two members. Let `(U j)`, for `j ∈ ℤ`, be subgroups with `U j ⊔ R = ⊤` of a bounded finite index
such that every `U j` contains a member of `𝒩`, and such that for every `N ∈ 𝒩` there are only
finitely many groups `U j ⊔ N`. Then for every `r` there are `r` members of the family whose
intersection `X` satisfies `X ⊔ R = ⊤`. -/
theorem exists_finset_inf_sup_eq_top {G : Type*} [Group G] {R : Subgroup G}
    {𝒩 : Set (Subgroup G)} (hnormal : ∀ N ∈ 𝒩, N.Normal) (hle : ∀ N ∈ 𝒩, N ≤ R)
    (hinf : ∀ N ∈ 𝒩, ∀ N' ∈ 𝒩, N ⊓ N' ∈ 𝒩) {U : ℤ → Subgroup G} (hU : ∀ j, U j ⊔ R = ⊤) {D : ℕ}
    (hD0 : ∀ j, (U j).index ≠ 0) (hD : ∀ j, (U j).index ≤ D) (hN : ∀ j, ∃ N ∈ 𝒩, N ≤ U j)
    (hfin : ∀ N ∈ 𝒩, (Set.range fun j => U j ⊔ N).Finite) (r : ℕ) :
    ∃ J : Finset ℤ, J.card = r ∧ J.inf U ⊔ R = ⊤ := by
  let 𝒟 : Ultrafilter ℤ := hyperfilter ℤ
  -- the limits of the groups `U j ⊔ N`
  have hlim (N : Subgroup G) (h : N ∈ 𝒩) : ∃ Y, ∀ᶠ j in (𝒟 : Filter ℤ), U j ⊔ N = Y := by
    obtain ⟨Y, -, hY⟩ := (𝒟.eventually_exists_mem_iff (P := fun Y j => U j ⊔ N = Y) (hfin N h)).1
      (Eventually.of_forall fun j => ⟨U j ⊔ N, ⟨j, rfl⟩, rfl⟩)
    exact ⟨Y, hY⟩
  choose! Y hY using hlim
  have hYindex (N : Subgroup G) (h : N ∈ 𝒩) : (Y N).index ≠ 0 ∧ (Y N).index ≤ D := by
    obtain ⟨j, hj⟩ := (hY N h).exists
    have h1 : U j ≤ Y N := hj ▸ le_sup_left
    exact ⟨fun h0 => hD0 j (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le h1)),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (hD0 j)) (Subgroup.index_dvd_of_le h1)).trans (hD j)⟩
  have hYmono {N N' : Subgroup G} (h : N ∈ 𝒩) (h' : N' ∈ 𝒩) (hNN' : N' ≤ N) : Y N' ≤ Y N := by
    obtain ⟨j, hj, hj'⟩ := ((hY N h).and (hY N' h')).exists
    rw [← hj, ← hj']
    exact sup_le_sup_left hNN' _
  -- a member `N₀` for which the index of the limit is maximal
  obtain ⟨N₀, hN₀, hmax⟩ : ∃ N₀ ∈ 𝒩, ∀ N ∈ 𝒩, (Y N).index ≤ (Y N₀).index := by
    obtain ⟨N₁, hN₁, -⟩ := hN 0
    have h1 : ((fun N => (Y N).index) '' 𝒩).Finite :=
      (Set.finite_le_nat D).subset (by rintro _ ⟨N, h, rfl⟩; exact (hYindex N h).2)
    obtain ⟨_, ⟨N₀, hN₀, rfl⟩, h2⟩ := h1.exists_maximal ⟨_, N₁, hN₁, rfl⟩
    exact ⟨N₀, hN₀, fun N h => not_lt.1 fun hlt => hlt.not_ge (h2 ⟨N, h, rfl⟩ hlt.le)⟩
  have hYeq (N : Subgroup G) (h : N ∈ 𝒩) (hNN₀ : N ≤ N₀) : Y N = Y N₀ := by
    have h1 := hYmono hN₀ h hNN₀
    have h2 := Subgroup.relIndex_mul_index h1
    have h3 : (Y N).relIndex (Y N₀) = 1 := by
      have h4 := hmax N h
      rw [← h2] at h4
      have h5 : (Y N).relIndex (Y N₀) ≠ 0 := fun h0 => (hYindex N h).1 (by rw [← h2, h0, zero_mul])
      have h6 := Nat.pos_of_ne_zero (hYindex N₀ hN₀).1
      by_contra h7
      have h8 : 2 ≤ (Y N).relIndex (Y N₀) := by omega
      have h9 := Nat.mul_le_mul_right (Y N₀).index h8
      omega
    exact le_antisymm h1 (Subgroup.relIndex_eq_one.1 h3)
  -- the construction of `J`
  suffices H : ∀ r : ℕ, ∃ J : Finset ℤ, J.card = r ∧ (Y N₀ ⊓ J.inf U) ⊔ R = ⊤ by
    obtain ⟨J, hJ, h⟩ := H r
    exact ⟨J, hJ, top_le_iff.1 (h.symm.le.trans (sup_le_sup_right inf_le_right _))⟩
  intro r
  induction r with
  | zero =>
    refine ⟨∅, rfl, ?_⟩
    obtain ⟨j, hj⟩ := (hY N₀ hN₀).exists
    rw [Finset.inf_empty, inf_top_eq, ← hj, sup_assoc, sup_eq_right.2 (hle N₀ hN₀), hU]
  | succ r ih =>
    obtain ⟨J, hJ, h⟩ := ih
    -- a member `N` of the family that lies in the intersection
    obtain ⟨N, hN', hNJ⟩ : ∃ N ∈ 𝒩, N ≤ N₀ ∧ N ≤ J.inf U := by
      clear h hJ
      induction J using Finset.induction_on with
      | empty => exact ⟨N₀, hN₀, le_rfl, le_top⟩
      | insert j J _ ih =>
        obtain ⟨N, hN₁, h1, h2⟩ := ih
        obtain ⟨N', hN₂, h3⟩ := hN j
        exact ⟨N ⊓ N', hinf N hN₁ N' hN₂, inf_le_left.trans h1, by
          rw [Finset.inf_insert]
          exact le_inf (inf_le_right.trans h3) (inf_le_left.trans h2)⟩
    have := hnormal N hN'
    have hNX : N ≤ Y N₀ ⊓ J.inf U := by
      refine le_inf ?_ hNJ.2
      obtain ⟨j, hj⟩ := (hY N hN').exists
      rw [← hYeq N hN' hNJ.1, ← hj]
      exact le_sup_right
    obtain ⟨j, hj, hjJ⟩ : ∃ j, U j ⊔ N = Y N₀ ∧ j ∉ J := by
      have h1 : ∀ᶠ j in (𝒟 : Filter ℤ), j ∉ J :=
        Filter.Tendsto.eventually_mem (f := id) (l₁ := (𝒟 : Filter ℤ)) tendsto_id
          (hyperfilter_le_cofinite (Set.Finite.compl_mem_cofinite J.finite_toSet))
      obtain ⟨j, hj, hj'⟩ := ((hY N hN').and h1).exists
      exact ⟨j, hj.trans (hYeq N hN' hNJ.1), hj'⟩
    refine ⟨insert j J, by rw [Finset.card_insert_of_notMem hjJ, hJ], ?_⟩
    have h1 : (Y N₀ ⊓ J.inf U ⊓ U j) ⊔ N = Y N₀ ⊓ J.inf U := by
      rw [inf_sup_eq_of_le hNX, hj]
      exact inf_eq_left.2 inf_le_left
    rw [Finset.inf_insert, inf_comm (U j), ← inf_assoc]
    have h2 : (Y N₀ ⊓ J.inf U ⊓ U j) ⊔ N ⊔ R = ⊤ := by rw [h1, h]
    rwa [sup_assoc, sup_eq_right.2 (hle N hN')] at h2

end P0086.Tame
