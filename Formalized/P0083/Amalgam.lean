module

public import Formalized.Common.AECSuperstable
public import Formalized.P0083.Independence

/-!
# P0083: non-forking amalgamation

Let `𝒟` be data, and let `E₁` and `E₂` be two extensions of `𝒟`. The extension `E₁.sum E₂` has the
new marks, rows and columns of both. The structures given by `E₁` and `E₂` are strong substructures
of the structure given by `E₁.sum E₂`, and their intersection is the structure given by `𝒟`. The
new rows of `E₁` select marks of `𝒟` only. So every element of the first structure is independent
from the second one over `𝒟` (`P0083.indep_of_disjoint`), and conversely. This is the free amalgam
of the paper on P0083.

It follows that the independence relation `P0083.indep Λ` has non-forking amalgamation
(`P0083.nonforkingAmalgamation`).
-/

@[expose] public section

universe u

namespace P0083

open FirstOrder FirstOrder.Language Cardinal

variable {Λ : Type u} [HasKinds Λ]

namespace Data

variable {𝒟 𝒩 : Data Λ}

/-! ### The free amalgam of two extensions -/

/-- The free amalgam of two extensions: the new marks, rows and columns of both. -/
abbrev Ext.sum (E₁ E₂ : 𝒟.Ext) : 𝒟.Ext where
  A := E₁.A ⊕ E₂.A
  kind := Sum.elim E₁.kind E₂.kind
  X := E₁.X ⊕ E₂.X
  S := Sum.elim E₁.S E₂.S
  injOn := by
    rintro (x | x)
    · exact E₁.injOn x
    · exact E₂.injOn x
  I := E₁.I ⊕ E₂.I
  mark := Sum.elim (fun i => Sum.map id .inl (E₁.mark i)) (fun i => Sum.map id .inr (E₂.mark i))
  idx := Sum.elim E₁.idx E₂.idx
  D := Sum.elim (fun i => (E₁.D i).map (.sumMap (.refl _) .inl))
    (fun i => (E₂.D i).map (.sumMap (.refl _) .inr))
  exists_col := by
    rintro (a | a) u
    · obtain ⟨i, h1, h2⟩ := E₁.exists_col a u
      exact ⟨.inl i, by simp [h1], h2⟩
    · obtain ⟨i, h1, h2⟩ := E₂.exists_col a u
      exact ⟨.inr i, by simp [h1], h2⟩

/-- The inclusion of the first extension in the free amalgam. -/
def Ext.sumInl (E₁ E₂ : 𝒟.Ext) : Hom E₁.toData (E₁.sum E₂).toData :=
  Hom.ofPlain (.sumMap (.refl _) .inl) (.sumMap (.refl _) .inl) (.sumMap (.refl _) .inl)
    (by rintro (a | a) <;> rfl) (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)
    (by rintro (x | x) <;> simp [Set.image_image])
    (by rintro (i | i) <;> simp [Finset.map_map]; rfl)

/-- The inclusion of the second extension in the free amalgam. -/
def Ext.sumInr (E₁ E₂ : 𝒟.Ext) : Hom E₂.toData (E₁.sum E₂).toData :=
  Hom.ofPlain (.sumMap (.refl _) .inr) (.sumMap (.refl _) .inr) (.sumMap (.refl _) .inr)
    (by rintro (a | a) <;> rfl) (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)
    (by rintro (x | x) <;> simp [Set.image_image])
    (by rintro (i | i) <;> simp [Finset.map_map]; rfl)

theorem Ext.sumInl_isPlain (E₁ E₂ : 𝒟.Ext) : (E₁.sumInl E₂).IsPlain := Hom.ofPlain_isPlain ..

theorem Ext.sumInr_isPlain (E₁ E₂ : 𝒟.Ext) : (E₁.sumInr E₂).IsPlain := Hom.ofPlain_isPlain ..

end Data

/-! ### Independence in the free amalgam -/

section
variable [DecidableEq Λ] {𝒟 𝒩 : Data Λ}

/-- Let `h` and `h'` be plain morphisms of two extensions `E` and `E'` of `𝒟` into `𝒩`, and suppose
that the images of the new elements of `E` are not in the image of `h'`. Then every element in the
image of `h` is independent from the image of `h'` over `𝒟`. -/
theorem indep_of_disjoint [Infinite Λ] (h𝒩 : #𝒩.X ≤ #Λ) {E E' : 𝒟.Ext} {h : Data.Hom E.toData 𝒩}
    {h' : Data.Hom E'.toData 𝒩} (hh : h.IsPlain) (hh' : h'.IsPlain)
    (hA : ∀ a, h.fA a ∈ Set.range h'.fA → a ∈ Set.range E.inl.fA)
    (hX : ∀ x, h.fX x ∈ Set.range h'.fX → x ∈ Set.range E.inl.fX)
    (hI : ∀ i, h.fI i ∈ Set.range h'.fI → i ∈ Set.range E.inl.fI) (c : E.toData.El) :
    Indep (h.toEmb.comp E.inl.toEmb).toHom.range h'.toEmb.toHom.range (h.toEmb c) := by
  set B := (h.toEmb.comp E.inl.toEmb).toHom.range with hB
  have hs : Strong h.toEmb.toHom.range := hh.strong h𝒩
  have hN : FrameOn (⊤ : (Lang Λ).Substructure 𝒩.El) := hs.frameOn_top
  have hmem {y} (hy : y ∈ E.inl.toEmb.toHom.range) : h.toEmb y ∈ B := by
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, rfl⟩
  -- the common elements are in `𝒟`
  have h1 (y : E.toData.El) (hy : h.toEmb y ∈ h'.toEmb.toHom.range) : h.toEmb y ∈ B := by
    refine hmem ?_
    rcases y with a | x | i | ⟨x, a, k⟩
    · exact E.inl.mark_mem_range.2 (hA a (h'.mark_mem_range.1 hy))
    · exact E.inl.row_mem_range.2 (hX x (h'.row_mem_range.1 hy))
    · exact E.inl.col_mem_range.2 (hI i (h'.col_mem_range.1 hy))
    · obtain ⟨h2, h3⟩ := h'.rd_mem_range.1 hy
      exact E.inl.rd_mem_range.2 ⟨hX x h2, hA a h3⟩
  -- the rows of the first extension are independent from the second one
  have h2 (y : E.toData.El) (hy : Is Λ .row y) : RowInd B h'.toEmb.toHom.range (h.toEmb y) := by
    refine ⟨h1 y, fun hn b hb ν hν hsel => ?_⟩
    obtain ⟨x, rfl⟩ := Data.El.is_row_iff.1 hy
    obtain ⟨z, rfl⟩ := hb
    obtain ⟨a, rfl, -⟩ := Data.El.is_mark_iff.1 ((is_map_iff h'.toEmb).1 hν)
    have h3 := (h'.sel_iff hh'.mem_range (fun h3 => hn (h'.row_mem_range.2 h3)) a).1 hsel
    rw [hh.S_eq] at h3
    obtain ⟨b, hb, h4⟩ := h3
    obtain ⟨a₀, rfl⟩ : b ∈ Set.range E.inl.fA := by
      rcases x with x | x
      · obtain ⟨a₀, -, rfl⟩ := hb
        exact ⟨a₀, rfl⟩
      · obtain ⟨a₀, -, rfl⟩ := hb
        exact ⟨a₀, rfl⟩
    exact ⟨.mark a₀, congrArg Data.El.mark h4⟩
  refine ⟨fun ν _ h3 => ?_, fun h3 => ?_, ?_⟩
  · rw [← map_markOf] at h3 ⊢
    exact h1 _ h3
  · rw [← map_rowOf] at h3 ⊢
    exact h2 _ ((is_map_iff h.toEmb).1 h3)
  · rintro _ ⟨t, rfl⟩ a w hc ht
    refine ⟨h1 c, fun y hy => ?_⟩
    obtain rfl : h.toEmb (markOf Λ c) = a := by rw [map_markOf]; exact hc.2
    have hc' : IsCol Λ c (markOf Λ c) w := (isCol_map_iff h.toEmb).1 hc
    have ht' : IsCol Λ (E.inl.toEmb t) (markOf Λ c) w := (isCol_map_iff h.toEmb).1 ht
    have hy' : y ∈ h.toEmb '' dif Λ c (E.inl.toEmb t) := by
      rw [← dif_map h.toEmb hs hc' ht']
      exact hy
    obtain ⟨x, hx, rfl⟩ := hy'
    exact h2 x (is_row_of_mem_dif Data.frameOn_top hx)

/-- The two inclusions agree on `𝒟`. -/
theorem sumInl_inl_eq (E₁ E₂ : 𝒟.Ext) (y : 𝒟.El) :
    (E₁.sumInl E₂).toEmb (E₁.inl.toEmb y) = (E₁.sumInr E₂).toEmb (E₂.inl.toEmb y) := by
  rcases y with a | x | i | ⟨x, a, k⟩
  · rfl
  · rfl
  · rfl
  · rw [E₁.inl_isPlain.toEmb_rd, E₂.inl_isPlain.toEmb_rd, (E₁.sumInl_isPlain E₂).toEmb_rd,
      (E₁.sumInr_isPlain E₂).toEmb_rd]
    rfl

/-- **Non-forking amalgamation.** -/
theorem nonforkingAmalgamation [Infinite Λ] : (indep Λ).NonforkingAmalgamation := by
  intro M N₁ N₂ i₁ i₂ c₁ c₂ hi₁ hi₂
  obtain ⟨𝒟, -, ⟨ψ⟩⟩ := exists_data M.card_eq.le M.mem
  obtain ⟨E₁, φ₁, hφ₁⟩ := exists_ext N₁.card_eq.le (i₁.comp ψ.toEmbedding) (strong_comp_equiv hi₁ ψ)
  obtain ⟨E₂, φ₂, hφ₂⟩ := exists_ext N₂.card_eq.le (i₂.comp ψ.toEmbedding) (strong_comp_equiv hi₂ ψ)
  have hE₁ : #E₁.toData.El ≤ #Λ := (mk_congr φ₁.toEquiv).trans_le N₁.card_eq.le
  have hE₂ : #E₂.toData.El ≤ #Λ := (mk_congr φ₂.toEquiv).trans_le N₂.card_eq.le
  have hE : #(E₁.sum E₂).toData.El ≤ #Λ := by
    have hl {α β : Type u} (h : #(α ⊕ β) ≤ #Λ) : #β ≤ #Λ :=
      (mk_le_of_injective Sum.inr_injective).trans h
    have hl' {α β : Type u} (h : #(α ⊕ β) ≤ #Λ) : #α ≤ #Λ :=
      (mk_le_of_injective Sum.inl_injective).trans h
    exact Data.card_El_le
      (card_sum_le (hl' (Data.card_A_le hE₁)) (card_sum_le (hl (Data.card_A_le hE₁))
        (hl (Data.card_A_le hE₂))))
      (card_sum_le (hl' (Data.card_X_le hE₁)) (card_sum_le (hl (Data.card_X_le hE₁))
        (hl (Data.card_X_le hE₂))))
      (card_sum_le (hl' (Data.card_I_le hE₁)) (card_sum_le (hl (Data.card_I_le hE₁))
        (hl (Data.card_I_le hE₂))))
  have hX := Data.card_X_le hE
  let f₁ := (E₁.sumInl E₂).toEmb.comp φ₁.symm.toEmbedding
  let f₂ := (E₁.sumInr E₂).toEmb.comp φ₂.symm.toEmbedding
  have hf₁ (y) : f₁ (i₁ (ψ y)) = (E₁.sumInl E₂).toEmb (E₁.inl.toEmb y) := by
    rw [show i₁ (ψ y) = φ₁ (E₁.inl.toEmb y) from (hφ₁ y).symm]
    exact congrArg (E₁.sumInl E₂).toEmb (φ₁.symm_apply_apply _)
  have hf₂ (y) : f₂ (i₂ (ψ y)) = (E₁.sumInr E₂).toEmb (E₂.inl.toEmb y) := by
    rw [show i₂ (ψ y) = φ₂ (E₂.inl.toEmb y) from (hφ₂ y).symm]
    exact congrArg (E₁.sumInr E₂).toEmb (φ₂.symm_apply_apply _)
  have hr₁ : (f₁.comp i₁).toHom.range = ((E₁.sumInl E₂).toEmb.comp E₁.inl.toEmb).toHom.range := by
    ext p
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨y, rfl⟩ := ψ.surjective m
      exact ⟨y, (hf₁ y).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨ψ y, hf₁ y⟩
  have hr₂ : (f₂.comp i₂).toHom.range = ((E₁.sumInr E₂).toEmb.comp E₂.inl.toEmb).toHom.range := by
    ext p
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨y, rfl⟩ := ψ.surjective m
      exact ⟨y, (hf₂ y).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨ψ y, hf₂ y⟩
  refine ⟨⟨(E₁.sum E₂).toData.El, Data.mem_El hX, hE.antisymm ?_⟩, f₁, f₂,
    strong_comp_equiv ((E₁.sumInl_isPlain E₂).strong hX) _,
    strong_comp_equiv ((E₁.sumInr_isPlain E₂).strong hX) _, fun m => ?_, ?_, ?_⟩
  · rw [← N₁.card_eq]
    exact mk_le_of_injective f₁.injective
  · obtain ⟨y, rfl⟩ := ψ.surjective m
    rw [hf₁, hf₂]
    exact sumInl_inl_eq E₁ E₂ y
  · rw [hr₁, range_comp_equiv]
    refine indep_of_disjoint hX (E₁.sumInl_isPlain E₂) (E₁.sumInr_isPlain E₂) ?_ ?_ ?_ (φ₁.symm c₁)
    all_goals
      rintro (a | a) ⟨b | b, h⟩
      · exact ⟨a, rfl⟩
      · exact ⟨a, rfl⟩
      · exact (Sum.inl_ne_inr h).elim
      · exact (Sum.inr_ne_inl (Sum.inr_injective h)).elim
  · rw [hr₂, range_comp_equiv]
    refine indep_of_disjoint hX (E₁.sumInr_isPlain E₂) (E₁.sumInl_isPlain E₂) ?_ ?_ ?_ (φ₂.symm c₂)
    all_goals
      rintro (a | a) ⟨b | b, h⟩
      · exact ⟨a, rfl⟩
      · exact ⟨a, rfl⟩
      · exact (Sum.inl_ne_inr h).elim
      · exact (Sum.inl_ne_inr (Sum.inr_injective h)).elim

end

end P0083
