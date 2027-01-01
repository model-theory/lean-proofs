module

public import Formalized.P0110.IsoOn

/-!
# P0110: free amalgams, and gluing of structures

* `P0110.PLS.δ_union_of_not_rel`: if no element of `X \ Y` is related to an element of `Y \ X`, then
  `δ (X ∪ Y) + δ (X ∩ Y) = δ X + δ Y`.
* `P0110.PLS.free_amalgam`: if two structures in `𝒦` have a common strong subset and there are no
  other relations between them, then their union belongs to `𝒦`, and both are strong in it.
* `P0110.PLS.exists_glue`: structures whose images in a set `Y` agree on the common parts are glued
  to one structure on `Y`.
* `P0110.PLS.exists_amalgam`: the free amalgam of two structures in `𝒦` over an isomorphism between
  strong subsets, on a given set.
-/

@[expose] public section

universe u

namespace P0110

open Finset

namespace PLS

section Free

variable {Ω : Type*} [DecidableEq Ω] {S : PLS Ω} {B C X Y : Finset Ω}

/-- The predimension is modular for two sets without relations between the differences. -/
theorem δ_union_of_not_rel (h : ∀ x ∈ X, x ∉ Y → ∀ y ∈ Y, y ∉ X → ¬ S.Rel x y) :
    S.δ (X ∪ Y) + S.δ (X ∩ Y) = S.δ X + S.δ Y := by
  have hI : cross S.I X Y = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ hxy
    rw [mem_cross] at hxy
    exact h x hxy.1.1.1 hxy.1.1.2 y hxy.1.2.1 hxy.1.2.2 (hxy.2.elim .inl fun h => .inr (.inl h))
  have hR : cross S.R X Y = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ hxy
    rw [mem_cross] at hxy
    exact h x hxy.1.1.1 hxy.1.1.2 y hxy.1.2.1 hxy.1.2.2 (.inr (.inr hxy.2))
  have hT : S.tris (X ∪ Y) \ (S.tris X ∪ S.tris Y) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨p, q, l⟩ ht
    simp only [mem_sdiff, mem_union, mem_tris] at ht
    have h₁ : ∀ x ∈ X, x ∉ Y → ∀ y ∈ Y, S.Rel x y → y ∈ X := fun x hx hx' y hy hr =>
      by_contra fun hy' => h x hx hx' y hy hy' hr
    have h₂ : ∀ x ∈ X, ∀ y ∈ Y, y ∉ X → S.Rel x y → x ∈ Y := fun x hx y hy hy' hr =>
      by_contra fun hx' => h x hx hx' y hy hy' hr
    have a₁ : S.Rel p q := .inr (.inr (.inl ht.1.2.1))
    have a₂ : S.Rel q p := .inr (.inr (.inr ht.1.2.1))
    have a₃ : S.Rel p l := .inl ht.1.2.2.1
    have a₄ : S.Rel l p := .inr (.inl ht.1.2.2.1)
    have a₅ : S.Rel q l := .inl ht.1.2.2.2
    have a₆ : S.Rel l q := .inr (.inl ht.1.2.2.2)
    grind
  have := crossing (S := S) X Y
  rw [hI, hR, hT] at this
  simpa using this

theorem closedIn_union_left (hC : S.ClosedIn C (B ∩ C))
    (hrel : ∀ x ∈ B, x ∉ C → ∀ y ∈ C, y ∉ B → ¬ S.Rel x y) : S.ClosedIn ↑(B ∪ C) B := by
  have h : ∀ x ∈ B, ∀ y ∈ C, y ∉ B → S.Rel x y → x ∈ B ∩ C := fun x hx y hy hy' hr =>
    mem_inter.2 ⟨hx, by_contra fun hx' => hrel x hx hx' y hy hy' hr⟩
  refine ⟨by simp, fun l hl u hu v hv huv ha hul hvl => ?_, fun u hu l hl l' hl' hll hul hul' => ?_⟩
  · by_contra hlB
    have hlC : l ∈ C := (mem_union.1 (mem_coe.1 hl)).resolve_left hlB
    exact hlB (mem_inter.1 (hC.line l hlC u (h u hu l hlC hlB (.inl hul)) v
      (h v hv l hlC hlB (.inl hvl)) huv ha hul hvl)).1
  · by_contra huB
    have huC : u ∈ C := (mem_union.1 (mem_coe.1 hu)).resolve_left huB
    exact huB (mem_inter.1 (hC.point u huC l (h l hl u huC huB (.inr (.inl hul))) l'
      (h l' hl' u huC huB (.inr (.inl hul'))) hll hul hul')).1

/-- **The free amalgam.** Let `B` and `C` be structures in `𝒦` whose intersection is strong in both
of them, and suppose that related elements of `B ∪ C` lie both in `B` or both in `C`. Then `B ∪ C`
belongs to `𝒦`, and `B` and `C` are strong in it. -/
theorem free_amalgam (hB : S.InK B) (hC : S.InK C) (sB : S.StrongIn B (B ∩ C))
    (sC : S.StrongIn C (B ∩ C))
    (hrel : ∀ x ∈ B ∪ C, ∀ y ∈ B ∪ C, S.Rel x y → (x ∈ B ∧ y ∈ B) ∨ (x ∈ C ∧ y ∈ C)) :
    S.InK (B ∪ C) ∧ S.StrongIn ↑(B ∪ C) B ∧ S.StrongIn ↑(B ∪ C) C ∧
      S.δ (B ∪ C) + S.δ (B ∩ C) = S.δ B + S.δ C := by
  have h₁ : ∀ x ∈ B, x ∉ C → ∀ y ∈ C, y ∉ B → ¬ S.Rel x y := by
    intro x hx hx' y hy hy' hr
    have := hrel x (mem_union_left _ hx) y (mem_union_right _ hy) hr
    tauto
  have h₂ : ∀ x ∈ C, x ∉ B → ∀ y ∈ B, y ∉ C → ¬ S.Rel x y := by
    intro x hx hx' y hy hy' hr
    have := hrel x (mem_union_right _ hx) y (mem_union_left _ hy) hr
    tauto
  have cB : S.ClosedIn ↑(B ∪ C) B := closedIn_union_left sC.1 h₁
  have cC : S.ClosedIn ↑(B ∪ C) C := by
    rw [union_comm]
    exact closedIn_union_left (by rw [inter_comm]; exact sB.1) h₂
  -- the predimension is modular
  have hmod : ∀ X ⊆ B ∪ C, S.δ X + S.δ (X ∩ B ∩ C) = S.δ (X ∩ B) + S.δ (X ∩ C) := by
    intro X hX
    have h := δ_union_of_not_rel (S := S) (X := X ∩ B) (Y := X ∩ C) (by
      intro x hx hx' y hy hy'
      rw [mem_inter] at hx hx' hy hy'
      exact h₁ x hx.2 (fun h => hx' ⟨hx.1, h⟩) y hy.2 fun h => hy' ⟨hy.1, h⟩)
    rwa [← inter_union_distrib_left, inter_eq_left.2 hX, ← inter_inter_distrib_left,
      ← inter_assoc] at h
  have g₁ : ∀ X, S.ClosedIn ↑(B ∪ C) X → ¬ X ⊆ B → S.δ (X ∩ B) < S.δ X := by
    intro X hX h
    have hXU : X ⊆ B ∪ C := coe_subset.1 hX.subset
    obtain ⟨x, hx, hxB⟩ := not_subset.1 h
    have hg := hC.good.gain sC (hX.inter_right cC.subset) fun h' =>
      hxB (mem_inter.1 (h' (mem_inter.2 ⟨hx, (mem_union.1 (hXU hx)).resolve_left hxB⟩))).1
    rw [show X ∩ C ∩ (B ∩ C) = X ∩ B ∩ C by grind] at hg
    have := hmod X hXU
    omega
  have g₂ : ∀ X, S.ClosedIn ↑(B ∪ C) X → ¬ X ⊆ C → S.δ (X ∩ C) < S.δ X := by
    intro X hX h
    have hXU : X ⊆ B ∪ C := coe_subset.1 hX.subset
    obtain ⟨x, hx, hxC⟩ := not_subset.1 h
    have hg := hB.good.gain sB (hX.inter_right cB.subset) fun h' =>
      hxC (mem_inter.1 (h' (mem_inter.2 ⟨hx, (mem_union.1 (hXU hx)).resolve_right hxC⟩))).2
    rw [show X ∩ B ∩ (B ∩ C) = X ∩ B ∩ C by grind] at hg
    have := hmod X hXU
    omega
  have hU : B ∪ C ∪ C = B ∪ C := by rw [union_assoc, union_self]
  have key := inK_of_cover (S := S) (U₁ := B) (U₂ := C) (U₃ := C) (by rwa [hU]) (by rwa [hU])
    (by rwa [hU]) hB hC hC (by rwa [hU]) (by rwa [hU]) (by rwa [hU])
  rw [hU] at key
  exact ⟨key.1, key.2.1, key.2.2.1, δ_union_of_not_rel h₁⟩

end Free

/-- **Gluing.** Let `S r` be structures on types `X r`, and let `f r` be maps into a type `Y` that
are injective on subsets `V r`. If the structures agree on the common elements of the images, then
there is a structure on `Y` such that every `f r` is an isomorphism from `V r` onto its image, and
such that any two related elements lie in one of the images. -/
theorem exists_glue {ι : Type*} {X : ι → Type*} {Y : Type*} (S : ∀ r, PLS (X r))
    (V : ∀ r, Set (X r)) (f : ∀ r, X r → Y) (hinj : ∀ r, Set.InjOn (f r) (V r))
    (hkind : ∀ r t, ∀ y ∈ V r, ∀ y' ∈ V t, f r y = f t y' → (S r).kind y = (S t).kind y')
    (hI : ∀ r t, ∀ y ∈ V r, ∀ z ∈ V r, ∀ y' ∈ V t, ∀ z' ∈ V t, f r y = f t y' → f r z = f t z' →
      (S r).I y z → (S t).I y' z')
    (hR : ∀ r t, ∀ y ∈ V r, ∀ z ∈ V r, ∀ y' ∈ V t, ∀ z' ∈ V t, f r y = f t y' → f r z = f t z' →
      (S r).R y z → (S t).R y' z') :
    ∃ S' : PLS Y, (∀ r, IsoOn (S r) S' (f r) (V r)) ∧
      ∀ x y, S'.Rel x y → ∃ r, x ∈ f r '' V r ∧ y ∈ f r '' V r := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : Y → Kind, ∀ r, ∀ y ∈ V r, k (f r y) = (S r).kind y := by
    refine ⟨fun y => if h : ∃ r, ∃ x ∈ V r, f r x = y then (S h.choose).kind h.choose_spec.choose
      else .p, fun r y hy => ?_⟩
    have h : ∃ t, ∃ x ∈ V t, f t x = f r y := ⟨r, y, hy, rfl⟩
    simp only [h, ↓reduceDIte]
    exact hkind _ _ _ h.choose_spec.choose_spec.1 _ hy h.choose_spec.choose_spec.2
  let S' : PLS Y :=
    { kind := k
      I := fun u l => ∃ r, ∃ y ∈ V r, ∃ z ∈ V r, f r y = u ∧ f r z = l ∧ (S r).I y z
      R := fun u v => ∃ r, ∃ y ∈ V r, ∃ z ∈ V r, f r y = u ∧ f r z = v ∧ (S r).R y z
      I_left := by
        rintro _ _ ⟨r, y, hy, z, hz, rfl, rfl, h⟩
        rw [hk r y hy]
        exact (S r).I_left h
      I_right := by
        rintro _ _ ⟨r, y, hy, z, hz, rfl, rfl, h⟩
        rw [hk r z hz]
        exact (S r).I_right h
      R_left := by
        rintro _ _ ⟨r, y, hy, z, hz, rfl, rfl, h⟩
        rw [hk r y hy]
        exact (S r).R_left h
      R_right := by
        rintro _ _ ⟨r, y, hy, z, hz, rfl, rfl, h⟩
        rw [hk r z hz]
        exact (S r).R_right h }
  refine ⟨S', fun r => ⟨hinj r, hk r,
    fun y hy z hz => ⟨?_, fun h => ⟨r, y, hy, z, hz, rfl, rfl, h⟩⟩,
    fun y hy z hz => ⟨?_, fun h => ⟨r, y, hy, z, hz, rfl, rfl, h⟩⟩⟩, ?_⟩
  · rintro ⟨t, y', hy', z', hz', e, e', h⟩
    exact hI t r y' hy' z' hz' y hy z hz e e' h
  · rintro ⟨t, y', hy', z', hz', e, e', h⟩
    exact hR t r y' hy' z' hz' y hy z hz e e' h
  · rintro x y (h | h | h | h) <;> obtain ⟨r, y', hy', z', hz', rfl, rfl, -⟩ := h
    exacts [⟨r, ⟨y', hy', rfl⟩, z', hz', rfl⟩, ⟨r, ⟨z', hz', rfl⟩, y', hy', rfl⟩,
      ⟨r, ⟨y', hy', rfl⟩, z', hz', rfl⟩, ⟨r, ⟨z', hz', rfl⟩, y', hy', rfl⟩]

/-- **Free amalgams of two structures.** Let `U₁` and `U₂` be structures in `𝒦`, and let `g` be an
isomorphism from a strong subset `A` of `U₁` onto a strong subset of `U₂`. Let `f₁` and `f₂` be
injective maps of `U₁` and `U₂` into a type `Y` whose images overlap exactly as `g` says. Then there
is a structure on `Y` for which `f₁` and `f₂` are isomorphisms onto strong subsets of the union of
the images, and this union is a structure in `𝒦` without any other relations. -/
theorem exists_amalgam {X₁ X₂ : Type u} {Y : Type*} [DecidableEq X₂] [DecidableEq Y]
    {S₁ : PLS X₁} {S₂ : PLS X₂} {U₁ A : Finset X₁} {U₂ : Finset X₂} {g : X₁ → X₂}
    (k₁ : S₁.InK U₁) (k₂ : S₂.InK U₂) (hA : S₁.StrongIn U₁ A) (hg : IsoOn S₁ S₂ g A)
    (hA' : S₂.StrongIn U₂ (A.image g)) {f₁ : X₁ → Y} {f₂ : X₂ → Y} (i₁ : Set.InjOn f₁ U₁)
    (i₂ : Set.InjOn f₂ U₂) (hf : ∀ x ∈ A, f₁ x = f₂ (g x))
    (hf' : ∀ x ∈ U₁, ∀ y ∈ U₂, f₁ x = f₂ y → x ∈ A) :
    ∃ T : PLS Y, IsoOn S₁ T f₁ U₁ ∧ IsoOn S₂ T f₂ U₂ ∧ T.InK (U₁.image f₁ ∪ U₂.image f₂) ∧
      T.StrongIn ↑(U₁.image f₁ ∪ U₂.image f₂) (U₁.image f₁) ∧
      T.StrongIn ↑(U₁.image f₁ ∪ U₂.image f₂) (U₂.image f₂) ∧
      T.δ (U₁.image f₁ ∪ U₂.image f₂) + S₁.δ A = S₁.δ U₁ + S₂.δ U₂ ∧
      ∀ x y, T.Rel x y → (x ∈ U₁.image f₁ ∧ y ∈ U₁.image f₁) ∨
        (x ∈ U₂.image f₂ ∧ y ∈ U₂.image f₂) := by
  have hAU : A ⊆ U₁ := coe_subset.1 hA.subset
  have hgU : ∀ x ∈ A, g x ∈ U₂ := fun x hx => hA'.subset (mem_coe.2 (mem_image_of_mem g hx))
  -- the common elements
  have key : ∀ x ∈ U₁, ∀ y ∈ U₂, f₁ x = f₂ y → x ∈ A ∧ g x = y := fun x hx y hy h =>
    ⟨hf' x hx y hy h, i₂ (hgU x (hf' x hx y hy h)) hy ((hf x (hf' x hx y hy h)).symm.trans h)⟩
  obtain ⟨T, hT, hrel⟩ := exists_glue (ι := Bool) (X := fun r => bif r then X₂ else X₁) (Y := Y)
    (fun r => match r with
      | false => S₁
      | true => S₂)
    (fun r => match r with
      | false => (U₁ : Set X₁)
      | true => (U₂ : Set X₂))
    (fun r => match r with
      | false => f₁
      | true => f₂)
    (by rintro (_ | _); exacts [i₁, i₂])
    (by
      rintro (_ | _) (_ | _) y hy y' hy' h
      · rw [i₁ hy hy' h]
      · obtain ⟨h₁, rfl⟩ := key y hy y' hy' h
        exact (hg.kind y h₁).symm
      · obtain ⟨h₁, rfl⟩ := key y' hy' y hy h.symm
        exact hg.kind y' h₁
      · rw [i₂ hy hy' h])
    (by
      rintro (_ | _) (_ | _) y hy z hz y' hy' z' hz' h h'
      · rw [i₁ hy hy' h, i₁ hz hz' h']
        exact id
      · obtain ⟨h₁, rfl⟩ := key y hy y' hy' h
        obtain ⟨h₂, rfl⟩ := key z hz z' hz' h'
        exact (hg.inc y h₁ z h₂).2
      · obtain ⟨h₁, rfl⟩ := key y' hy' y hy h.symm
        obtain ⟨h₂, rfl⟩ := key z' hz' z hz h'.symm
        exact (hg.inc y' h₁ z' h₂).1
      · rw [i₂ hy hy' h, i₂ hz hz' h']
        exact id)
    (by
      rintro (_ | _) (_ | _) y hy z hz y' hy' z' hz' h h'
      · rw [i₁ hy hy' h, i₁ hz hz' h']
        exact id
      · obtain ⟨h₁, rfl⟩ := key y hy y' hy' h
        obtain ⟨h₂, rfl⟩ := key z hz z' hz' h'
        exact (hg.adj y h₁ z h₂).2
      · obtain ⟨h₁, rfl⟩ := key y' hy' y hy h.symm
        obtain ⟨h₂, rfl⟩ := key z' hz' z hz h'.symm
        exact (hg.adj y' h₁ z' h₂).1
      · rw [i₂ hy hy' h, i₂ hz hz' h']
        exact id)
  have h₁ : IsoOn S₁ T f₁ U₁ := hT false
  have h₂ : IsoOn S₂ T f₂ U₂ := hT true
  have hrel' : ∀ x y, T.Rel x y → (x ∈ U₁.image f₁ ∧ y ∈ U₁.image f₁) ∨
      (x ∈ U₂.image f₂ ∧ y ∈ U₂.image f₂) := by
    intro x y h
    obtain ⟨_ | _, ⟨x', hx, rfl⟩, y', hy, rfl⟩ := hrel x y h
    exacts [.inl ⟨mem_image_of_mem f₁ hx, mem_image_of_mem f₁ hy⟩,
      .inr ⟨mem_image_of_mem f₂ hx, mem_image_of_mem f₂ hy⟩]
  have hA₁ : U₁.image f₁ ∩ U₂.image f₂ = A.image f₁ := by
    ext y
    simp only [mem_inter, mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, z, hz, h⟩
      exact ⟨x, hf' x hx z hz h.symm, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hAU hx, rfl⟩, g x, hgU x hx, (hf x hx).symm⟩
  have hA₂ : A.image f₁ = (A.image g).image f₂ := by
    rw [image_image]
    exact image_congr fun x hx => hf x hx
  have s₁ : T.StrongIn ↑(U₁.image f₁) (U₁.image f₁ ∩ U₂.image f₂) := by
    rw [hA₁, coe_image]
    exact (h₁.strongIn_image subset_rfl hA.subset).2 hA
  have s₂ : T.StrongIn ↑(U₂.image f₂) (U₁.image f₁ ∩ U₂.image f₂) := by
    rw [hA₁, hA₂, coe_image]
    exact (h₂.strongIn_image subset_rfl hA'.subset).2 hA'
  obtain ⟨h₃, h₄, h₅, h₆⟩ := free_amalgam ((h₁.inK_image subset_rfl).2 k₁)
    ((h₂.inK_image subset_rfl).2 k₂) s₁ s₂ fun x _ y _ h => hrel' x y h
  rw [hA₁, h₁.δ_image hA.subset, h₁.δ_image subset_rfl, h₂.δ_image subset_rfl] at h₆
  exact ⟨T, h₁, h₂, h₃, h₄, h₅, h₆, hrel'⟩

end PLS

end P0110
