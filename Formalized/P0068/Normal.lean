module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Minimal

/-!
# Elements that lie in no proper normal subgroup of a family

Let `𝒩` be a family of normal subgroups of a group `G` that is closed under finite intersections and
under products. Suppose that no proper member of `𝒩` has a commutative quotient, that `𝒩` satisfies
the descending chain condition, and that every proper member of `𝒩` is contained in a maximal one.
Then some element of `G` lies in no proper member of `𝒩`
(`P0068.exists_forall_mem_imp_eq_top`).

The reason is that the maximal proper members `A` behave like maximal ideals: if `A`, `B` and `C`
are different, then `(A ∩ B)C = G`. For otherwise `A ∩ B ⊆ C`, and because of `AC = BC = G` the
quotient `G/C` is commutative. So, by the chain condition, there are only finitely many maximal
proper members, and an element outside of all of them is found as in the Chinese remainder theorem.
-/

@[expose] public section

namespace P0068

open scoped commutatorElement

variable {G : Type*} [Group G] {𝒩 : Set (Subgroup G)}

/-- If `AC = G` and `BC = G`, and if `(A ∩ B)C` is equal to `G` as soon as it contains all
commutators, then `(A ∩ B)C = G`. -/
theorem inf_sup_eq_top {A B C : Subgroup G} [A.Normal] [B.Normal] [C.Normal] (hA : A ⊔ C = ⊤)
    (hB : B ⊔ C = ⊤) (h : (∀ x y : G, ⁅x, y⁆ ∈ A ⊓ B ⊔ C) → A ⊓ B ⊔ C = ⊤) : A ⊓ B ⊔ C = ⊤ := by
  refine h fun x y => ?_
  obtain ⟨a, ha, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hA ▸ Subgroup.mem_top x)
  obtain ⟨b, hb, d, hd, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hB ▸ Subgroup.mem_top y)
  have h₁ : ⁅a, b⁆ ∈ A ⊓ B :=
    Subgroup.commutator_le_inf A B (Subgroup.commutator_mem_commutator ha hb)
  have h₂ : (⁅a, b⁆)⁻¹ * ⁅a * c, b * d⁆ ∈ C := by
    rw [← QuotientGroup.eq]
    have hc' : ((a * c : G) : G ⧸ C) = a := by rw [QuotientGroup.mk_mul_of_mem _ hc]
    have hd' : ((b * d : G) : G ⧸ C) = b := by rw [QuotientGroup.mk_mul_of_mem _ hd]
    change ((QuotientGroup.mk' C) ⁅a, b⁆) = (QuotientGroup.mk' C) ⁅a * c, b * d⁆
    rw [map_commutatorElement, map_commutatorElement]
    change ⁅(a : G ⧸ C), (b : G ⧸ C)⁆ = ⁅((a * c : G) : G ⧸ C), ((b * d : G) : G ⧸ C)⁆
    rw [hc', hd']
  have h₃ := Subgroup.mul_mem_sup h₁ h₂
  rwa [mul_inv_cancel_left] at h₃

/-- Two different maximal proper members of `𝒩` generate `G`. -/
theorem sup_eq_top_of_maximal (hsup : ∀ A ∈ 𝒩, ∀ B ∈ 𝒩, A ⊔ B ∈ 𝒩) {A B : Subgroup G}
    (hA : Maximal (fun N => N ∈ 𝒩 ∧ N ≠ ⊤) A) (hB : Maximal (fun N => N ∈ 𝒩 ∧ N ≠ ⊤) B)
    (h : A ≠ B) : A ⊔ B = ⊤ := by
  by_contra hne
  have h₀ : A ⊔ B ∈ 𝒩 ∧ A ⊔ B ≠ ⊤ := ⟨hsup _ hA.prop.1 _ hB.prop.1, hne⟩
  have h₁ : B ≤ A := le_sup_right.trans (hA.le_of_ge h₀ le_sup_left)
  have h₂ : A ≤ B := le_sup_left.trans (hB.le_of_ge h₀ le_sup_right)
  exact h (le_antisymm h₂ h₁)

/-- **Elements outside of all proper members.** Let `𝒩` be a family of normal subgroups of `G` that
is closed under finite intersections and products. Suppose that no proper member of `𝒩` contains all
commutators, that every nonempty part of `𝒩` has a minimal member, and that every proper member of
`𝒩` is contained in a maximal one. Then some `x` in `G` lies in no proper member of `𝒩`. -/
theorem exists_forall_mem_imp_eq_top (hnormal : ∀ N ∈ 𝒩, N.Normal) (htop : ⊤ ∈ 𝒩)
    (hinf : ∀ A ∈ 𝒩, ∀ B ∈ 𝒩, A ⊓ B ∈ 𝒩) (hsup : ∀ A ∈ 𝒩, ∀ B ∈ 𝒩, A ⊔ B ∈ 𝒩)
    (hcomm : ∀ N ∈ 𝒩, (∀ x y : G, ⁅x, y⁆ ∈ N) → N = ⊤) (hwf : WellFoundedLT 𝒩)
    (hmax : ∀ N ∈ 𝒩, N ≠ ⊤ → ∃ A, Maximal (fun N => N ∈ 𝒩 ∧ N ≠ ⊤) A ∧ N ≤ A) :
    ∃ x : G, ∀ N ∈ 𝒩, x ∈ N → N = ⊤ := by
  classical
  -- finite intersections of maximal proper members
  have hF (F : Finset (Subgroup G)) (h : ∀ A ∈ F, Maximal (fun N => N ∈ 𝒩 ∧ N ≠ ⊤) A) :
      F.inf id ∈ 𝒩 := by
    induction F using Finset.induction_on with
    | empty => simpa using htop
    | insert A F _ ih =>
      rw [Finset.inf_insert]
      exact hinf _ (h A (Finset.mem_insert_self A F)).prop.1 _
        (ih fun B hB => h B (Finset.mem_insert_of_mem hB))
  -- the Chinese remainder theorem
  have hcrt (F : Finset (Subgroup G)) (h : ∀ A ∈ F, Maximal (fun N => N ∈ 𝒩 ∧ N ≠ ⊤) A)
      {C : Subgroup G} (hC : Maximal (fun N => N ∈ 𝒩 ∧ N ≠ ⊤) C) (hCF : C ∉ F) :
      F.inf id ⊔ C = ⊤ := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert A F _ ih =>
      have hA := h A (Finset.mem_insert_self A F)
      have hF' := hF F fun B hB => h B (Finset.mem_insert_of_mem hB)
      have := hnormal _ hA.prop.1
      have := hnormal _ hF'
      have := hnormal _ hC.prop.1
      rw [Finset.inf_insert]
      refine inf_sup_eq_top (A := A) (B := F.inf id) ?_ ?_ (hcomm _ ?_)
      · exact sup_eq_top_of_maximal hsup hA hC fun h => hCF (h ▸ Finset.mem_insert_self A F)
      · exact ih (fun B hB => h B (Finset.mem_insert_of_mem hB))
          fun h => hCF (Finset.mem_insert_of_mem h)
      · exact hsup _ (hinf _ hA.prop.1 _ hF') _ hC.prop.1
  -- an element outside of finitely many maximal proper members
  have hx (F : Finset (Subgroup G)) (h : ∀ A ∈ F, Maximal (fun N => N ∈ 𝒩 ∧ N ≠ ⊤) A) :
      ∃ x : G, ∀ A ∈ F, x ∉ A := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert A F hAF ih =>
      have hA := h A (Finset.mem_insert_self A F)
      have h' : ∀ B ∈ F, Maximal (fun N => N ∈ 𝒩 ∧ N ≠ ⊤) B :=
        fun B hB => h B (Finset.mem_insert_of_mem hB)
      obtain ⟨x, hx⟩ := ih h'
      by_cases hxA : x ∈ A
      · have h₁ : ¬ F.inf id ≤ A := fun hle => hA.prop.2 <| by
          rw [← hcrt F h' hA hAF, sup_eq_right.2 hle]
        obtain ⟨y, hy, hyA⟩ := Set.not_subset.1 h₁
        refine ⟨x * y, fun B hB hxy => ?_⟩
        rcases Finset.mem_insert.1 hB with rfl | hB
        · exact hyA ((Subgroup.mul_mem_cancel_left _ hxA).1 hxy)
        · have hyB : y ∈ B := (Finset.inf_le hB : F.inf id ≤ id B) hy
          exact hx B hB ((Subgroup.mul_mem_cancel_right _ hyB).1 hxy)
      · refine ⟨x, fun B hB => ?_⟩
        rcases Finset.mem_insert.1 hB with rfl | hB
        exacts [hxA, hx B hB]
  -- by the chain condition there are only finitely many maximal proper members
  obtain ⟨⟨_, _⟩, ⟨F, hF₁, rfl⟩, hmin⟩ := hwf.has_min
    {N : 𝒩 | ∃ F : Finset (Subgroup G), (∀ A ∈ F, Maximal (fun N => N ∈ 𝒩 ∧ N ≠ ⊤) A) ∧
      N.1 = F.inf id} ⟨⟨⊤, htop⟩, ∅, by simp, by simp⟩
  have hall {A : Subgroup G} (hA : Maximal (fun N => N ∈ 𝒩 ∧ N ≠ ⊤) A) : A ∈ F := by
    by_contra hAF
    have h' : ∀ B ∈ insert A F, Maximal (fun N => N ∈ 𝒩 ∧ N ≠ ⊤) B := by
      simpa using ⟨hA, hF₁⟩
    refine hmin ⟨_, hF _ h'⟩ ⟨_, h', rfl⟩ (lt_of_le_of_ne ?_ fun h => ?_)
    · exact Finset.inf_mono (f := id) (Finset.subset_insert A F)
    · have h₁ : F.inf id ≤ A := by
        have h₂ : (insert A F).inf id = F.inf id := congrArg Subtype.val h
        rw [← h₂]
        exact Finset.inf_le (Finset.mem_insert_self A F)
      exact hA.prop.2 (by rw [← hcrt F hF₁ hA hAF, sup_eq_right.2 h₁])
  obtain ⟨x, hx⟩ := hx F hF₁
  refine ⟨x, fun N hN hxN => ?_⟩
  by_contra hne
  obtain ⟨A, hA, hNA⟩ := hmax N hN hne
  exact hx A (hall hA) (hNA hxN)

end P0068
