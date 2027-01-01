module

public import Formalized.P0111.Tight

/-!
# P0111: the relative dimension

Let `S` be a good structure on a type `Ω`. For a finite set `F` and an arbitrary set `P` let
`S.relDim F P` be the infimum of the numbers `dim (F ∪ s) - dim s`, where `s` runs over the finite
subsets of `P`.

* `P0111.Str.Free C A B`: the strong sets `A` and `B` are independent over `C`, and there are no
  edges between `A \ C` and `B \ C`.
* `P0111.Str.Free.relDim_eq`: if `A` and `B` are free over `C` and `F` is a finite subset of `B`,
  then `F` has the same relative dimension over `A` and over `C`.
* `P0111.Str.Free.relDim_union_le`: if `A` and `B` are free over `C`, then the relative dimension of
  a finite set over `A ∪ B` is so small that the differences to the relative dimension over `C` add
  up.
* `P0111.Str.Good.ind_of_relDim`: independence can be recognized by relative dimensions.
-/

@[expose] public section

namespace P0111

open Finset

namespace Str

variable {Ω : Type*} [DecidableEq Ω] {S : Str Ω} {F T s t : Finset Ω} {P Q A B C D : Set Ω}

/-! ### The dimension -/

section Dim

variable (hS : S.Good Set.univ)

include hS

omit [DecidableEq Ω] in
theorem Good.hull_eq_self (hT : S.StrongIn Set.univ (T : Set Ω)) : S.hull Set.univ T = T :=
  (coe_subset.1 (hS.hull_subset hT subset_rfl)).antisymm (hS.subset_hull (Set.subset_univ _))

omit [DecidableEq Ω] in
theorem Good.dim_eq_δ (hT : S.StrongIn Set.univ (T : Set Ω)) : S.dim Set.univ T = S.δ T := by
  rw [dim, hS.hull_eq_self hT]

omit [DecidableEq Ω] in
theorem Good.dim_mono_univ (h : s ⊆ t) : S.dim Set.univ s ≤ S.dim Set.univ t :=
  hS.dim_mono (Set.subset_univ _) h

omit [DecidableEq Ω] in
theorem Good.closedIn_hull (F : Finset Ω) : S.ClosedIn Set.univ (S.hull Set.univ F : Set Ω) :=
  (hS.strongIn_hull (Set.subset_univ _)).closed

/-- **Submodularity of the dimension.** -/
theorem Good.dim_union_add_le (h₁ : T ⊆ S.hull Set.univ s) (h₂ : T ⊆ S.hull Set.univ t) :
    S.dim Set.univ (s ∪ t) + S.dim Set.univ T ≤ S.dim Set.univ s + S.dim Set.univ t := by
  obtain ⟨Z, h₃, h₄, h₅⟩ := hS.submodular (hS.closedIn_hull s) (hS.closedIn_hull t)
  have h₆ : S.dim Set.univ (s ∪ t) ≤ S.δ Z := hS.dim_le h₄ (union_subset
    ((hS.subset_hull (Set.subset_univ _)).trans (subset_union_left.trans h₃))
    ((hS.subset_hull (Set.subset_univ _)).trans (subset_union_right.trans h₃)))
  have h₇ : S.dim Set.univ T ≤ S.δ (S.hull Set.univ s ∩ S.hull Set.univ t) := by
    refine hS.dim_le ?_ (subset_inter h₁ h₂)
    rw [coe_inter]
    exact (hS.closedIn_hull s).inter (hS.closedIn_hull t)
  have h₈ := S.loss_nonneg (S.hull Set.univ s) (S.hull Set.univ t)
  unfold dim at *
  linarith

theorem Good.dim_union_sub_anti (F : Finset Ω) (h : s ⊆ t) :
    S.dim Set.univ (F ∪ t) - S.dim Set.univ t ≤ S.dim Set.univ (F ∪ s) - S.dim Set.univ s := by
  have h₁ := hS.dim_union_add_le (T := s) (s := F ∪ s) (t := t)
    (subset_union_right.trans (hS.subset_hull (Set.subset_univ _)))
    (h.trans (hS.subset_hull (Set.subset_univ _)))
  rw [union_assoc, union_eq_right.2 h] at h₁
  linarith

end Dim

/-! ### The relative dimension -/

/-- The **relative dimension** of a finite set `F` over a set `P`. -/
noncomputable def relDim (S : Str Ω) (F : Finset Ω) (P : Set Ω) : ℝ :=
  ⨅ s : {s : Finset Ω // (s : Set Ω) ⊆ P}, (S.dim Set.univ (F ∪ s) - S.dim Set.univ s.1)

section RelDim

variable (hS : S.Good Set.univ)

include hS

theorem Good.bddBelow_relDim (F : Finset Ω) (P : Set Ω) : BddBelow (Set.range
    fun s : {s : Finset Ω // (s : Set Ω) ⊆ P} => S.dim Set.univ (F ∪ s) - S.dim Set.univ s.1) :=
  ⟨0, by
    rintro _ ⟨s, rfl⟩
    exact sub_nonneg.2 (hS.dim_mono_univ subset_union_right)⟩

theorem Good.relDim_le (F : Finset Ω) (hs : (s : Set Ω) ⊆ P) :
    S.relDim F P ≤ S.dim Set.univ (F ∪ s) - S.dim Set.univ s :=
  ciInf_le (hS.bddBelow_relDim F P) ⟨s, hs⟩

omit hS in
theorem le_relDim {r : ℝ} (h : ∀ s : Finset Ω, (s : Set Ω) ⊆ P →
    r ≤ S.dim Set.univ (F ∪ s) - S.dim Set.univ s) : r ≤ S.relDim F P :=
  have : Nonempty {s : Finset Ω // (s : Set Ω) ⊆ P} := ⟨⟨∅, by simp⟩⟩
  le_ciInf fun s => h s.1 s.2

theorem Good.relDim_nonneg (F : Finset Ω) (P : Set Ω) : 0 ≤ S.relDim F P :=
  le_relDim fun _ _ => sub_nonneg.2 (hS.dim_mono_univ subset_union_right)

theorem Good.relDim_anti (F : Finset Ω) (h : P ⊆ Q) : S.relDim F Q ≤ S.relDim F P :=
  le_relDim fun _ hs => hS.relDim_le F (hs.trans h)

/-- The infimum is almost attained by all large finite subsets of `P`. -/
theorem Good.exists_lt_relDim_add (F : Finset Ω) (P : Set Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s : Finset Ω, (s : Set Ω) ⊆ P ∧
      ∀ t, s ⊆ t → S.dim Set.univ (F ∪ t) - S.dim Set.univ t < S.relDim F P + ρ := by
  have : Nonempty {s : Finset Ω // (s : Set Ω) ⊆ P} := ⟨⟨∅, by simp⟩⟩
  obtain ⟨⟨s, hs⟩, h⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (S.relDim F P) hρ)
  exact ⟨s, hs, fun t ht => (hS.dim_union_sub_anti F ht).trans_lt h⟩

/-- Elements of `P` can be omitted. -/
theorem Good.relDim_union_of_subset (F : Finset Ω) (hT : (T : Set Ω) ⊆ P) :
    S.relDim (F ∪ T) P ≤ S.relDim F P := by
  refine le_of_forall_pos_le_add fun ρ hρ => ?_
  obtain ⟨s, hs, h⟩ := hS.exists_lt_relDim_add F P hρ
  have h₁ := hS.relDim_le (F ∪ T) (s := T ∪ s) (P := P) (by
    rw [coe_union]
    exact Set.union_subset hT hs)
  have h₂ := h (T ∪ s) subset_union_right
  rw [← union_assoc, union_assoc F T T, union_self, union_assoc] at h₁
  linarith

/-- **Independence and relative dimension.** Let `A` and `B` be strong. Suppose that the relative
dimensions over `B` and over `A ∩ B` are equal for a cofinal family of finite subsets of `A`. Then
`A` and `B` are independent over `A ∩ B`. -/
theorem Good.ind_of_relDim (hA : S.StrongIn Set.univ A) (hB : S.StrongIn Set.univ B)
    (h : ∀ T : Finset Ω, (T : Set Ω) ⊆ A → ∃ F : Finset Ω, (F : Set Ω) ⊆ A ∧
      T ⊆ S.hull Set.univ F ∧ S.relDim F (A ∩ B) ≤ S.relDim F B) : S.Ind (A ∩ B) A B := by
  refine hS.ind_of_tight (fun ρ hρ T₁ T₂ hT₁ hT₂ => ?_) hA hB
  obtain ⟨F, hFA, hTF, hF⟩ := h T₁ hT₁
  obtain ⟨s, hs, hs'⟩ := hS.exists_lt_relDim_add F (A ∩ B) hρ
  have hU₁ : (S.hull Set.univ (F ∪ s) : Set Ω) ⊆ A := hS.hull_subset hA (by
    rw [coe_union]
    exact Set.union_subset hFA (hs.trans Set.inter_subset_left))
  have hU₂ : (S.hull Set.univ (T₂ ∪ s) : Set Ω) ⊆ B := hS.hull_subset hB (by
    rw [coe_union]
    exact Set.union_subset hT₂ (hs.trans Set.inter_subset_right))
  have hsub : ∀ X : Finset Ω, X ⊆ S.hull Set.univ X := fun X => hS.subset_hull (Set.subset_univ _)
  refine ⟨S.hull Set.univ (F ∪ s), S.hull Set.univ (T₂ ∪ s),
    ⟨hTF.trans (hS.hull_mono (Set.subset_univ _) subset_union_left),
      subset_union_left.trans (hsub _), hU₁, hU₂, hS.closedIn_hull _, hS.closedIn_hull _⟩,
    fun Z hZ hsubZ => ?_⟩
  have h₁ := hs' s subset_rfl
  have h₂ : S.dim Set.univ s ≤ S.δ (S.hull Set.univ (F ∪ s) ∩ S.hull Set.univ (T₂ ∪ s)) := by
    refine hS.dim_le ?_ (subset_inter (subset_union_right.trans (hsub _))
      (subset_union_right.trans (hsub _)))
    rw [coe_inter]
    exact (hS.closedIn_hull _).inter (hS.closedIn_hull _)
  have h₃ := hS.relDim_le F hU₂
  have h₄ : S.dim Set.univ (F ∪ S.hull Set.univ (T₂ ∪ s)) ≤ S.δ Z := by
    refine hS.dim_le hZ (union_subset ?_ (subset_union_right.trans hsubZ))
    exact (subset_union_left.trans (hsub _)).trans (subset_union_left.trans hsubZ)
  have h₅ := hS.dim_eq_δ (T := S.hull Set.univ (T₂ ∪ s)) (hS.strongIn_hull (Set.subset_univ _))
  have h₆ : S.dim Set.univ (F ∪ s) = S.δ (S.hull Set.univ (F ∪ s)) := rfl
  linarith

end RelDim

/-! ### Free sets -/

omit [DecidableEq Ω] in
/-- The strong sets `A` and `B` are **free** over `C`: they are independent, and there are no edges
between `A \ C` and `B \ C`. -/
structure Free (S : Str Ω) (C A B : Set Ω) : Prop extends S.Ind C A B where
  /-- There are no edges. -/
  not_adj : ∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → ¬ S.R x y

namespace Free

omit [DecidableEq Ω]

theorem symm (h : S.Free C A B) : S.Free C B A :=
  ⟨h.toInd.symm, fun x hx hx' y hy hy' hxy => h.not_adj y hy hy' x hx hx' (S.R_symm hxy)⟩

theorem mono_left (hS : S.Good Set.univ) (h : S.Free C A B) (hD : S.StrongIn Set.univ D)
    (hCD : C ⊆ D) (hDA : D ⊆ A) : S.Free C D B :=
  ⟨h.toInd.mono_left hS hD hCD hDA, fun x hx hx' y hy hy' =>
    h.not_adj x (hDA hx) hx' y hy fun hyA => hy' (hCD (h.inter ▸ ⟨hyA, hy⟩))⟩

theorem mono_right (hS : S.Good Set.univ) (h : S.Free C A B) (hD : S.StrongIn Set.univ D)
    (hCD : C ⊆ D) (hDB : D ⊆ B) : S.Free C A D :=
  (h.symm.mono_left hS hD hCD hDB).symm

variable [DecidableEq Ω]

/-- The predimension is additive for free sets. -/
theorem δ_add (h : S.Free C A B) {Z : Finset Ω} (hZ : (Z : Set Ω) ⊆ A ∪ B) :
    S.δ Z + S.δ (cut Z C) = S.δ (cut Z A) + S.δ (cut Z B) := by
  have h₁ : cut Z A ∪ cut Z B = Z := by
    ext x
    rw [mem_union, mem_cut, mem_cut, ← and_or_left]
    exact ⟨And.left, fun hx => ⟨hx, hZ (mem_coe.2 hx)⟩⟩
  have h₂ : cut Z A ∩ cut Z B = cut Z C := by
    ext x
    rw [mem_inter, mem_cut, mem_cut, mem_cut, ← h.inter]
    exact ⟨fun hx => ⟨hx.1.1, hx.1.2, hx.2.2⟩, fun hx => ⟨⟨hx.1, hx.2.1⟩, hx.1, hx.2.2⟩⟩
  have hX : ∀ x ∈ cut Z A \ cut Z B, x ∈ A ∧ x ∉ B := fun x hx => by
    obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
    exact ⟨(mem_cut.1 hx).2, fun hB => hx' (mem_cut.2 ⟨(mem_cut.1 hx).1, hB⟩)⟩
  have hY : ∀ x ∈ cut Z B \ cut Z A, x ∈ B ∧ x ∉ A := fun x hx => by
    obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
    exact ⟨(mem_cut.1 hx).2, fun hA => hx' (mem_cut.2 ⟨(mem_cut.1 hx).1, hA⟩)⟩
  -- there are no relations between the two parts
  have i₁ : ∀ x ∈ cut Z A \ cut Z B, ∀ l ∈ cut Z B \ cut Z A, ¬ S.I x l := fun x hx l hl hxl =>
    (h.inc x (.inl (hX x hx).1) l (.inr (hY l hl).1) hxl).elim (fun h => (hY l hl).2 h.2)
      fun h => (hX x hx).2 h.1
  have i₂ : ∀ x ∈ cut Z B \ cut Z A, ∀ l ∈ cut Z A \ cut Z B, ¬ S.I x l := fun x hx l hl hxl =>
    (h.inc x (.inr (hY x hx).1) l (.inl (hX l hl).1) hxl).elim (fun h => (hY x hx).2 h.1)
      fun h => (hX l hl).2 h.2
  have e₁ : S.incs (cut Z A \ cut Z B) (cut Z B \ cut Z A) = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun l hl => inc_eq_zero (i₁ x hx l hl)
  have e₂ : S.incs (cut Z B \ cut Z A) (cut Z A \ cut Z B) = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun l hl => inc_eq_zero (i₂ x hx l hl)
  have e₃ : ∑ x ∈ cut Z A \ cut Z B, ∑ y ∈ cut Z B \ cut Z A,
      S.price (cut Z A ∪ cut Z B) x y = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right
      (h.not_adj x (hX x hx).1 (hX x hx).2 y (hY y hy).1 (hY y hy).2)
  have d₁ : ∀ Y : Finset Ω, S.discs (cut Z A \ cut Z B) Y (cut Z B \ cut Z A) = 0 := fun Y =>
    sum_eq_zero fun x hx => sum_eq_zero fun y _ => by
      split_ifs
      · exact sum_eq_zero fun l hl => ite_eq_right fun h => i₁ x hx l hl h.1
      · rfl
  have d₂ : ∀ Y : Finset Ω, S.discs (cut Z B \ cut Z A) Y (cut Z A \ cut Z B) = 0 := fun Y =>
    sum_eq_zero fun x hx => sum_eq_zero fun y _ => by
      split_ifs
      · exact sum_eq_zero fun l hl => ite_eq_right fun h => i₂ x hx l hl h.1
      · rfl
  have key := δ_union_add_δ_inter (S := S) (cut Z A) (cut Z B)
  rw [e₁, e₂, e₃, d₁, d₁, d₂, d₂, h₁, h₂] at key
  linarith

variable (hS : S.Good Set.univ)

include hS

/-- A finite subset of `B` has the same relative dimension over `A` and over `C`, if `A` and `B` are
free over `C`. -/
theorem relDim_eq (h : S.Free C A B) (hF : (F : Set Ω) ⊆ B) : S.relDim F A = S.relDim F C := by
  refine (hS.relDim_anti F h.subset_left).antisymm (le_relDim fun s hs => ?_)
  set Z := S.hull Set.univ (F ∪ s) with hZ
  have hZs : S.StrongIn Set.univ (Z : Set Ω) := hS.strongIn_hull (Set.subset_univ _)
  have hsub : F ∪ s ⊆ Z := hS.subset_hull (Set.subset_univ _)
  have hZAB : (Z : Set Ω) ⊆ A ∪ B := hS.hull_subset h.union (by
    rw [coe_union]
    exact Set.union_subset (hF.trans Set.subset_union_right) (hs.trans Set.subset_union_left))
  have hst : ∀ D : Set Ω, S.StrongIn Set.univ D → S.StrongIn Set.univ (cut Z D : Set Ω) :=
    fun D hD => by
      rw [coe_cut]
      exact hZs.inter hD
  -- replace `s` by a larger set
  have h₁ : s ⊆ cut Z A := subset_cut (subset_union_right.trans hsub) hs
  refine le_trans ?_ (hS.dim_union_sub_anti F h₁)
  have h₂ : S.δ Z ≤ S.dim Set.univ (F ∪ cut Z A) := hS.dim_mono_univ (union_subset_union_right h₁)
  have h₃ := hS.dim_eq_δ (hst A h.left)
  have h₄ := h.δ_add hZAB
  have h₅ : S.dim Set.univ (F ∪ cut Z C) ≤ S.δ (cut Z B) := by
    refine hS.dim_le (hst B h.right).closed (union_subset ?_ fun x hx => ?_)
    · exact subset_cut (subset_union_left.trans hsub) hF
    · exact mem_cut.2 ⟨(mem_cut.1 hx).1, h.subset_right (mem_cut.1 hx).2⟩
  have h₆ := hS.dim_eq_δ (hst C h.base)
  have h₇ := hS.relDim_le F (coe_cut_subset Z C)
  linarith

/-- **Differences add up.** Let `A` and `B` be free over `C`, and let `F` be a finite set. The
relative dimension of `F` drops from `C` to `A ∪ B` at least by the sum of the amounts by which it
drops from `C` to `A` and from `C` to `B`. -/
theorem relDim_union_le (h : S.Free C A B) (F : Finset Ω) :
    S.relDim F (A ∪ B) + S.relDim F C ≤ S.relDim F A + S.relDim F B := by
  refine le_of_forall_pos_le_add fun ρ hρ => ?_
  have hρ3 : 0 < ρ / 3 := by linarith
  obtain ⟨p, hp, hp'⟩ := hS.exists_lt_relDim_add F A hρ3
  obtain ⟨q, hq, hq'⟩ := hS.exists_lt_relDim_add F B hρ3
  obtain ⟨t, ht, ht'⟩ := hS.exists_lt_relDim_add q C hρ3
  have h₁ := hS.relDim_le F (s := p ∪ t ∪ q) (P := A ∪ B) (by
    rw [coe_union, coe_union]
    exact Set.union_subset_union (Set.union_subset hp (ht.trans h.subset_left)) hq)
  have hsub : ∀ X : Finset Ω, X ⊆ S.hull Set.univ X := fun X => hS.subset_hull (Set.subset_univ _)
  have h₂ := hS.dim_union_add_le (T := F ∪ t) (s := F ∪ (p ∪ t)) (t := F ∪ (q ∪ t))
    ((union_subset_union_right subset_union_right).trans (hsub _))
    ((union_subset_union_right subset_union_right).trans (hsub _))
  have e₁ : F ∪ (p ∪ t) ∪ (F ∪ (q ∪ t)) = F ∪ (p ∪ t ∪ q) := by
    ext x
    simp only [mem_union]
    tauto
  rw [e₁] at h₂
  have h₃ := hp' (p ∪ t) subset_union_left
  have h₄ := hq' (q ∪ t) subset_union_left
  have h₅ := ht' t subset_rfl
  have h₆ := hS.relDim_le F ht
  have h₇ := hS.relDim_le q (s := p ∪ t) (P := A) (by
    rw [coe_union]
    exact Set.union_subset hp (ht.trans h.subset_left))
  rw [h.relDim_eq hS hq, union_comm q (p ∪ t)] at h₇
  linarith

end Free

end Str

end P0111
