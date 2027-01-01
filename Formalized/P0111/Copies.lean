module

public import Formalized.P0111.Independent

/-!
# P0111: no formula has the tree property

Let a row of a tree be given (`P0111.Row`), and let `A`, `B` and `D` be as in
`Formalized.P0111.Independent`. We glue the whole structure and a copy of `A` over `D`, with an edge
between a point `z` of the copy of `A` and `σ j w` if and only if there is an edge between `z` and
`w`, for `w` in `B \ D`. These edges are fully supported by `D`, and so the result is good. The
copies of `A ∪ B` in it for the maps `σ j` are strong. By richness a finite strong part of the glued
structure is realized over the finite strong part of the given structure that it contains. The image
of `x` satisfies the relation `φ` with all conjugates `σ j y`. This is a contradiction
(`P0111.Row.false`). Hence `φ` does not have the tree property (`P0111.Rich.not_tree`).
-/

@[expose] public section

namespace P0111

open Finset Str

variable {S : Str ℕ} {α β : Type} [Fintype α] [Fintype β] {φ : (α → ℕ) → (β → ℕ) → Prop} {k : ℕ}

/-- Automorphisms map strong sets to strong sets. -/
theorem strongIn_image_perm {D A : Set ℕ} {g : Equiv.Perm ℕ} (hg : g ∈ S.autFix D) :
    S.StrongIn Set.univ (g '' A) ↔ S.StrongIn Set.univ A := by
  have := (isoOn_of_mem_autFix hg Set.univ).strongIn_image subset_rfl (Set.subset_univ A)
  rwa [Set.image_univ, g.range_eq_univ] at this

namespace Row

theorem mem_cases (hS : Rich S) (r : Row S φ k) {z : ℕ} (hz : z ∈ r.A ∪ r.B) :
    (z ∈ r.A ∧ z ∉ r.D) ∨ z ∈ r.B := by
  rcases hz with h | h
  · by_cases hD : z ∈ r.D
    exacts [.inr (r.D_subset_B hS hD), .inl ⟨h, hD⟩]
  · exact .inr h

/-- The maps `σ j` preserve every relation that is invariant under automorphisms. -/
theorem σ_iff (r : Row S φ k) {P : ℕ → ℕ → Prop}
    (hP : ∀ g ∈ S.autFix ∅, ∀ z w, P (g z) (g w) ↔ P z w) (j : Fin k) {z w : ℕ} (hz : z ∈ r.B)
    (hw : w ∈ r.B) : P (r.σ j z) (r.σ j w) ↔ P z w := by
  obtain ⟨g, hg, h⟩ := r.iso j {z, w}
    (by rw [coe_pair]; exact Set.insert_subset hz (Set.singleton_subset_iff.2 hw))
  rw [← h z (by simp), ← h w (by simp), hP g hg]

theorem σ_injOn (r : Row S φ k) (j : Fin k) : Set.InjOn (r.σ j) r.B := fun _ hz _ hw h =>
  (r.σ_iff (P := fun z w => z = w) (fun g _ _ _ => g.injective.eq_iff) j hz hw).1 h

/-- The image of `B` under the maps `σ j` is strong. -/
theorem strongIn_σ_image (hS : Rich S) (r : Row S φ k) (j : Fin k) :
    S.StrongIn Set.univ (r.σ j '' r.B) := by
  have h : r.σ j '' r.B = ⋃ m, r.σ j '' (r.R m : Set ℕ) := Set.image_iUnion
  rw [h]
  refine strongIn_iUnion (fun m m' hm => Set.image_mono (coe_subset.2
    (monotone_hull hS r.monotone_y hm))) fun m => ?_
  obtain ⟨g, hg, hgσ⟩ := r.iso j (r.R m) (r.R_subset m)
  rw [← Set.image_congr fun z hz => hgσ z (mem_coe.1 hz)]
  exact (strongIn_image_perm hg).2 (hS.good.strongIn_hull (Set.subset_univ _))

open scoped Classical in
/-- The map of `A ∪ B` into the glued structure that belongs to `σ j`. -/
noncomputable def toGlued (r : Row S φ k) (j : Fin k) (z : ℕ) : ℕ ⊕ ℕ :=
  if z ∈ r.A ∧ z ∉ r.D then .inr z else .inl (r.σ j z)

theorem toGlued_of_mem_A (r : Row S φ k) (j : Fin k) {z : ℕ} (h : z ∈ r.A) (h' : z ∉ r.D) :
    r.toGlued j z = .inr z := ite_eq_left ⟨h, h'⟩

theorem toGlued_of_mem_B (hS : Rich S) (r : Row S φ k) (j : Fin k) {z : ℕ} (h : z ∈ r.B) :
    r.toGlued j z = .inl (r.σ j z) := ite_eq_right fun h' => h'.2 (r.mem_D_of_mem hS h'.1 h)

theorem toGlued_of_mem_D (hS : Rich S) (r : Row S φ k) (j : Fin k) {z : ℕ} (h : z ∈ r.D) :
    r.toGlued j z = .inl z := by
  rw [r.toGlued_of_mem_B hS j (r.D_subset_B hS h), r.fix j z h]

/-- On `A` the maps do not depend on `j`. -/
theorem toGlued_congr (hS : Rich S) (r : Row S φ k) (i j : Fin k) {z : ℕ} (h : z ∈ r.A) :
    r.toGlued i z = r.toGlued j z := by
  by_cases hD : z ∈ r.D
  · rw [r.toGlued_of_mem_D hS i hD, r.toGlued_of_mem_D hS j hD]
  · rw [r.toGlued_of_mem_A i h hD, r.toGlued_of_mem_A j h hD]

/-- The images of the maps meet only in the images of the same elements. -/
theorem eq_of_toGlued_eq (hS : Rich S) (r : Row S φ k) {i j : Fin k} {z w : ℕ}
    (hz : z ∈ r.A ∪ r.B) (hw : w ∈ r.A ∪ r.B) (h : r.toGlued i z = r.toGlued j w) : z = w := by
  rcases r.mem_cases hS hz with hz | hz <;> rcases r.mem_cases hS hw with hw | hw
  · rw [r.toGlued_of_mem_A i hz.1 hz.2, r.toGlued_of_mem_A j hw.1 hw.2] at h
    exact Sum.inr_injective h
  · rw [r.toGlued_of_mem_A i hz.1 hz.2, r.toGlued_of_mem_B hS j hw] at h
    cases h
  · rw [r.toGlued_of_mem_B hS i hz, r.toGlued_of_mem_A j hw.1 hw.2] at h
    cases h
  · rw [r.toGlued_of_mem_B hS i hz, r.toGlued_of_mem_B hS j hw] at h
    have h := Sum.inl_injective h
    by_cases hij : i = j
    · subst hij
      exact r.σ_injOn i hz hw h
    · exact r.sep i j hij z hz w hw h

theorem of_inl_eq_toGlued (hS : Rich S) (r : Row S φ k) {j : Fin k} {z w : ℕ}
    (hw : w ∈ r.A ∪ r.B) (h : .inl z = r.toGlued j w) : w ∈ r.B ∧ z = r.σ j w := by
  rcases r.mem_cases hS hw with hw | hw
  · rw [r.toGlued_of_mem_A j hw.1 hw.2] at h
    cases h
  · rw [r.toGlued_of_mem_B hS j hw] at h
    exact ⟨hw, Sum.inl_injective h⟩

/-- **The glued structure.** The whole structure and copies of `A ∪ B` for all maps `σ j` are parts
of one structure on `ℕ ⊕ ℕ`, which has no other relations. -/
theorem exists_str (hS : Rich S) (r : Row S φ k) : ∃ T : Str (ℕ ⊕ ℕ), IsoOn S T Sum.inl Set.univ ∧
    (∀ j, IsoOn S T (r.toGlued j) (r.A ∪ r.B)) ∧
    (∀ z w, T.I z w → (z ∈ Set.range Sum.inl ∧ w ∈ Set.range Sum.inl) ∨
      ∃ j, ∃ z' ∈ r.A ∪ r.B, ∃ w' ∈ r.A ∪ r.B, r.toGlued j z' = z ∧ r.toGlued j w' = w) ∧
    ∀ z w, T.R z w → (z ∈ Set.range Sum.inl ∧ w ∈ Set.range Sum.inl) ∨
      ∃ j, ∃ z' ∈ r.A ∪ r.B, ∃ w' ∈ r.A ∪ r.B, r.toGlued j z' = z ∧ r.toGlued j w' = w := by
  let V : Option (Fin k) → Set ℕ := fun i => i.elim Set.univ fun _ => r.A ∪ r.B
  let g : Option (Fin k) → ℕ → ℕ ⊕ ℕ := fun i => i.elim Sum.inl fun j => r.toGlued j
  -- invariant relations agree on common elements
  have hrel : ∀ P : ℕ → ℕ → Prop, (∀ h ∈ S.autFix ∅, ∀ z w, P (h z) (h w) ↔ P z w) →
      ∀ i i', ∀ y ∈ V i, ∀ z ∈ V i, ∀ y' ∈ V i', ∀ z' ∈ V i', g i y = g i' y' → g i z = g i' z' →
        P y z → P y' z' := by
    rintro P hP (_ | i) (_ | i') y hy z hz y' hy' z' hz' e₁ e₂ h
    · rwa [← Sum.inl_injective e₁, ← Sum.inl_injective e₂]
    · obtain ⟨k₁, rfl⟩ := r.of_inl_eq_toGlued hS hy' e₁
      obtain ⟨k₂, rfl⟩ := r.of_inl_eq_toGlued hS hz' e₂
      exact (r.σ_iff hP i' k₁ k₂).1 h
    · obtain ⟨k₁, rfl⟩ := r.of_inl_eq_toGlued hS hy e₁.symm
      obtain ⟨k₂, rfl⟩ := r.of_inl_eq_toGlued hS hz e₂.symm
      exact (r.σ_iff hP i k₁ k₂).2 h
    · rwa [← r.eq_of_toGlued_eq hS hy hy' e₁, ← r.eq_of_toGlued_eq hS hz hz' e₂]
  obtain ⟨T, h₁, h₂, h₃⟩ := exists_glue (fun _ => S) V g
    (by
      rintro (_ | j) y hy z hz h
      exacts [Sum.inl_injective h, r.eq_of_toGlued_eq hS hy hz h])
    (fun i i' y hy y' hy' h => (hrel (fun z _ => S.lev y = S.lev z)
      (fun h hh z _ => by rw [hh.1 z]) i i' y hy y hy y' hy' y' hy' h h rfl))
    (hrel S.I fun h hh => hh.2.1) (hrel S.R fun h hh => hh.2.2.1)
  refine ⟨T, h₁ none, fun j => h₁ (some j), fun z w h => ?_, fun z w h => ?_⟩
  · obtain ⟨_ | j, ⟨z', hz', rfl⟩, w', hw', rfl⟩ := h₂ z w h
    exacts [.inl ⟨⟨z', rfl⟩, w', rfl⟩, .inr ⟨j, z', hz', w', hw', rfl, rfl⟩]
  · obtain ⟨_ | j, ⟨z', hz', rfl⟩, w', hw', rfl⟩ := h₃ z w h
    exacts [.inl ⟨⟨z', rfl⟩, w', rfl⟩, .inr ⟨j, z', hz', w', hw', rfl, rfl⟩]

/-- **Strong copies.** A subset of the glued structure is good, and the whole structure and the
copies of `A ∪ B` are strong in it. -/
theorem exists_glued (hS : Rich S) (r : Row S φ k) (j₀ : Fin k) :
    ∃ (T : Str (ℕ ⊕ ℕ)) (V : Set (ℕ ⊕ ℕ)), T.Good V ∧ IsoOn S T Sum.inl Set.univ ∧
      T.StrongIn V (Set.range Sum.inl) ∧ (∀ j, IsoOn S T (r.toGlued j) (r.A ∪ r.B)) ∧
      ∀ j, T.StrongIn V (r.toGlued j '' (r.A ∪ r.B)) := by
  obtain ⟨T, h₀, hp, hI, hR⟩ := r.exists_str hS
  set A₁ : Set (ℕ ⊕ ℕ) := r.toGlued j₀ '' r.A with hA₁
  set A₂ : Set (ℕ ⊕ ℕ) := Set.range Sum.inl with hA₂
  have hA₂' : A₂ = Sum.inl '' (Set.univ : Set ℕ) := Set.image_univ.symm
  have hAA : ∀ j, r.toGlued j '' r.A = A₁ := fun j =>
    Set.image_congr fun z hz => r.toGlued_congr hS j j₀ hz
  have hDA := r.D_subset_A hS
  -- the intersection of the two parts
  have hinter : A₁ ∩ A₂ = Sum.inl '' r.D := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, z, hz⟩
      by_cases hD : w ∈ r.D
      · exact ⟨w, hD, (r.toGlued_of_mem_D hS j₀ hD).symm⟩
      · rw [r.toGlued_of_mem_A j₀ hw hD] at hz
        cases hz
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hDA hw, r.toGlued_of_mem_D hS j₀ hw⟩, w, rfl⟩
  have hinter' : A₁ ∩ A₂ = r.toGlued j₀ '' r.D := by
    rw [hinter]
    exact Set.image_congr fun z hz => (r.toGlued_of_mem_D hS j₀ hz).symm
  have hG : T.Glued A₁ A₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((hp j₀).good_image Set.subset_union_left).2 (hS.good.mono (r.strongIn_A hS).closed)
    · rw [hA₂']
      exact (h₀.good_image subset_rfl).2 hS.good
    · rw [hinter']
      exact ((hp j₀).strongIn_image Set.subset_union_left hDA).2
        ((r.strongIn_D hS).mono (r.strongIn_A hS).closed hDA)
    · rw [hinter, hA₂']
      exact (h₀.strongIn_image subset_rfl (Set.subset_univ _)).2 (r.strongIn_D hS)
    · intro x _ l _ hxl
      obtain ⟨hx, hl⟩ | ⟨j, z, hz, w, hw, rfl, rfl⟩ := hI x l hxl
      · exact .inr ⟨hx, hl⟩
      have h := ((hp j).inc z hz w hw).1 hxl
      have hmem : ∀ {z}, z ∈ r.A → r.toGlued j z ∈ A₁ := fun hz => hAA j ▸ Set.mem_image_of_mem _ hz
      have hmem' : ∀ {z}, z ∈ r.B → r.toGlued j z ∈ A₂ := fun hz =>
        ⟨_, (r.toGlued_of_mem_B hS j hz).symm⟩
      rcases r.mem_cases hS hz with hz | hz <;> rcases r.mem_cases hS hw with hw | hw
      · exact .inl ⟨hmem hz.1, hmem hw.1⟩
      · exact .inl ⟨hmem hz.1,
          hmem (hDA (((r.mem_D_of_inc hS h).1 hz.1 hw).resolve_left hz.2))⟩
      · exact .inl ⟨hmem (hDA (((r.mem_D_of_inc hS h).2 hz hw.1).resolve_right hw.2)), hmem hw.1⟩
      · exact .inr ⟨hmem' hz, hmem' hw⟩
    · intro x _ hx' y _ hy' hxy i hi
      obtain ⟨hx, -⟩ | ⟨j, z, hz, w, hw, rfl, rfl⟩ := hR x y hxy
      · exact absurd hx hx'
      have h := ((hp j).adj z hz w hw).1 hxy
      have hz₁ : z ∈ r.A ∧ z ∉ r.D := (r.mem_cases hS hz).resolve_right fun hz =>
        hx' ⟨_, (r.toGlued_of_mem_B hS j hz).symm⟩
      have hwA : w ∉ r.A := fun hw => hy' (hAA j ▸ Set.mem_image_of_mem _ hw)
      obtain ⟨l, hl, h₁, h₂, h₃⟩ := r.fullySupported hS hz₁.1 hz₁.2 (hw.resolve_left hwA)
        (fun h => hwA (hDA h)) h i hi
      have hl' : l ∈ r.A ∪ r.B := .inl (hDA hl)
      refine ⟨r.toGlued j l, ?_, ((hp j).lev l hl').trans h₁, ((hp j).inc z hz l hl').2 h₂,
        ((hp j).inc w hw l hl').2 h₃⟩
      rw [hinter, r.toGlued_of_mem_D hS j hl]
      exact Set.mem_image_of_mem _ hl
  refine ⟨T, A₁ ∪ A₂, hG.good, h₀, hG.strongIn_right, hp, fun j => ?_⟩
  have himage : r.toGlued j '' (r.A ∪ r.B) = A₁ ∪ Sum.inl '' (r.σ j '' r.B) := by
    rw [Set.image_union, hAA, Set.image_image]
    exact congrArg (A₁ ∪ ·) (Set.image_congr fun z hz => r.toGlued_of_mem_B hS j hz)
  rw [himage]
  refine hG.strongIn_union ?_ ?_
  · rw [hA₂']
    exact (h₀.strongIn_image subset_rfl (Set.subset_univ _)).2 (r.strongIn_σ_image hS j)
  · rw [hinter]
    refine Set.image_mono fun z hz => ⟨z, r.D_subset_B hS hz, r.fix j z hz⟩

/-- There is no row for a relation that is invariant under automorphisms. -/
theorem false (hS : Rich S) (hφ : ∀ σ ∈ S.autFix ∅, ∀ x y, φ x y → φ (σ ∘ x) (σ ∘ y))
    (r : Row S φ k) : False := by
  classical
  -- there is at least one map
  obtain ⟨j₀, -⟩ : ∃ j : Fin k, ¬ φ r.x (r.σ j ∘ r.y) := by
    by_contra! h
    exact r.not_common ⟨r.x, r.lev_x, h⟩
  obtain ⟨T, V, hV, h₀, hr, hp, hs⟩ := r.exists_glued hS j₀
  have huniv : ∀ X : Finset ℕ, (X : Set ℕ) ⊆ Set.univ := fun X => Set.subset_univ _
  -- the hull of `x` and `y` lies in `A ∪ B`
  set H : Finset ℕ := S.hull Set.univ (vals r.x ∪ vals r.y) with hHdef
  have hxH : vals r.x ⊆ H := subset_union_left.trans (hS.good.subset_hull (huniv _))
  have hyH : vals r.y ⊆ H := subset_union_right.trans (hS.good.subset_hull (huniv _))
  have hHs : S.StrongIn Set.univ (H : Set ℕ) := hS.good.strongIn_hull (huniv _)
  have hAB := r.strongIn_union hS
  have hxA : (vals r.x : Set ℕ) ⊆ r.A := fun z hz => mem_hulls.2 ⟨0, hS.good.subset_hull (huniv _)
    (mem_union_left _ hz)⟩
  have hyB : (vals r.y : Set ℕ) ⊆ r.B := fun z hz => mem_hulls.2 ⟨0, hS.good.subset_hull (huniv _)
    (mem_union_right _ hz)⟩
  have hHAB : (H : Set ℕ) ⊆ r.A ∪ r.B := hS.good.hull_subset hAB (by
    rw [coe_union]
    exact Set.union_subset_union hxA hyB)
  -- a finite strong set `W` that contains all copies of `x` and `y`
  let W₀ : Finset (ℕ ⊕ ℕ) := univ.biUnion fun j => (vals r.x ∪ vals r.y).image (r.toGlued j)
  have hW₀ : ∀ j, ∀ z ∈ vals r.x ∪ vals r.y, r.toGlued j z ∈ W₀ := fun j z hz =>
    mem_biUnion.2 ⟨j, mem_univ j, mem_image_of_mem _ hz⟩
  have hW₀V : (W₀ : Set (ℕ ⊕ ℕ)) ⊆ V := by
    intro w hw
    obtain ⟨j, -, hw⟩ := mem_biUnion.1 (mem_coe.1 hw)
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
    exact (hs j).subset (Set.mem_image_of_mem _
      (hHAB (mem_coe.2 (hS.good.subset_hull (huniv _) hz))))
  set W := T.hull V W₀ with hW
  have hWs : T.StrongIn V (W : Set (ℕ ⊕ ℕ)) := hV.strongIn_hull hW₀V
  have hWW : W₀ ⊆ W := hV.subset_hull hW₀V
  -- it is realized in `S` over its intersection with the image of `S`
  set C : Set ℕ := Sum.inl ⁻¹' (W : Set (ℕ ⊕ ℕ)) with hC
  have hCW : Sum.inl '' C = (W : Set (ℕ ⊕ ℕ)) ∩ Set.range Sum.inl :=
    Set.image_preimage_eq_inter_range
  have hCV : T.StrongIn V (Sum.inl '' C) := hCW ▸ hWs.inter hr
  have hCs : S.StrongIn Set.univ C := by
    refine (h₀.strongIn_image subset_rfl (Set.subset_univ _)).1 ?_
    rw [Set.image_univ]
    exact hCV.mono hr.closed (Set.image_subset_range _ _)
  have hiso : IsoOn T S (Sum.elim id id) (Sum.inl '' C) :=
    (h₀.mono (Set.subset_univ C)).of_comp (IsoOn.refl S C)
  obtain ⟨h, h₁, h₂, h₃⟩ := hS.extend' (hV.mono hWs.closed)
    (hCV.mono hWs.closed (hCW ▸ Set.inter_subset_left)) hiso (by
      rw [Set.image_image]
      simpa using hCs)
  have hinl : ∀ z, Sum.inl z ∈ W → h (.inl z) = z := fun z hz => h₂ _ ⟨z, hz, rfl⟩
  refine r.not_common ⟨fun i => h (r.toGlued j₀ (r.x i)), fun i => ?_, fun j => ?_⟩
  · have hi : r.x i ∈ vals r.x := mem_vals.2 ⟨i, rfl⟩
    rw [h₁.lev _ (mem_coe.2 (hWW (hW₀ j₀ _ (mem_union_left _ hi)))),
      (hp j₀).lev _ (.inl (hxA hi)), r.lev_x]
  · -- the copy of the hull `H`
    have hHj : T.StrongIn V (r.toGlued j '' H) := by
      refine (hs j).trans (((hp j).strongIn_image subset_rfl hHAB).2 (hHs.mono hAB.closed hHAB))
    have hHW : r.toGlued j '' H ⊆ W := by
      -- the part of `H` whose copy lies in `W` is strong
      have h₄ : T.StrongIn V (r.toGlued j '' {z | z ∈ H ∧ r.toGlued j z ∈ W}) := by
        convert hHj.inter hWs using 1
        ext w
        constructor
        · rintro ⟨z, ⟨h₁, h₂⟩, rfl⟩
          exact ⟨⟨z, h₁, rfl⟩, h₂⟩
        · rintro ⟨⟨z, h₁, rfl⟩, h₂⟩
          exact ⟨z, ⟨h₁, h₂⟩, rfl⟩
      have hsub : {z | z ∈ H ∧ r.toGlued j z ∈ W} ⊆ r.A ∪ r.B := fun z hz => hHAB (mem_coe.2 hz.1)
      have h₅ : S.StrongIn Set.univ {z | z ∈ H ∧ r.toGlued j z ∈ W} :=
        hAB.trans (((hp j).strongIn_image subset_rfl hsub).1
          (h₄.mono (hs j).closed (Set.image_mono hsub)))
      have h₆ := hS.good.hull_subset h₅ (X := vals r.x ∪ vals r.y) fun z hz =>
        ⟨hS.good.subset_hull (huniv _) hz, hWW (hW₀ j z hz)⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (h₆ hz).2
    have hcomp : IsoOn S S (h ∘ r.toGlued j) (H : Set ℕ) :=
      h₁.comp ((hp j).mono hHAB) fun z hz => hHW (Set.mem_image_of_mem _ hz)
    have himage : S.StrongIn Set.univ ((h ∘ r.toGlued j) '' H) := by
      rw [Set.image_comp]
      exact h₃.trans ((h₁.strongIn_image subset_rfl hHW).2 (hHj.mono hWs.closed hHW))
    obtain ⟨g, hg, hgH⟩ := hS.exists_aut hHs hcomp himage
    have key := hφ g hg _ _ r.rel
    have e₁ : g ∘ r.x = fun i => h (r.toGlued j₀ (r.x i)) := funext fun i => by
      have hi : r.x i ∈ vals r.x := mem_vals.2 ⟨i, rfl⟩
      rw [Function.comp_apply, hgH _ (hxH hi), Function.comp_apply,
        r.toGlued_congr hS j j₀ (hxA hi)]
    have e₂ : g ∘ r.y = r.σ j ∘ r.y := funext fun i => by
      have hi : r.y i ∈ vals r.y := mem_vals.2 ⟨i, rfl⟩
      have h₇ := r.toGlued_of_mem_B hS j (hyB hi)
      rw [Function.comp_apply, hgH _ (hyH hi), Function.comp_apply, h₇]
      exact hinl _ (h₇ ▸ hWW (hW₀ j _ (mem_union_right _ hi)))
    rwa [e₁, e₂] at key

end Row

/-- **No tree property.** An invariant relation between finite tuples of points of a rich structure
does not have the tree property. -/
theorem Rich.not_tree (hS : Rich S) (hφ : ∀ σ ∈ S.autFix ∅, ∀ x y, φ x y → φ (σ ∘ x) (σ ∘ y))
    {b : List ℕ → β → ℕ} (hb : ∀ s i, S.lev (b s i) = 0)
    (h₁ : ∀ (s : List ℕ) (I : Finset ℕ), #I = k →
      ¬ ∃ x : α → ℕ, (∀ i, S.lev (x i) = 0) ∧ ∀ i ∈ I, φ x (b (s ++ [i])))
    (h₂ : ∀ s : List ℕ, ∃ x : α → ℕ, (∀ i, S.lev (x i) = 0) ∧
      ∀ t, t <+: s → t ≠ [] → φ x (b t)) : False :=
  (hS.exists_row hφ hb h₁ h₂).elim fun r => r.false hS hφ

end P0111
