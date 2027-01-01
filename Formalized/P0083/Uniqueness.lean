module

public import Formalized.P0083.Independence
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fintype

/-!
# P0083: uniqueness

Suppose that `|Λ| ^ μ = |Λ|`, where `μ` is the number of kinds. We prove that the independence
relation `P0083.indep Λ` has uniqueness (`P0083.uniqueness`): if two types over `M` do not fork over
`B` and have the same restriction to `B`, then they are equal.

Let `𝒟` be data for `M`. Both types are realized in the universal extension `V 𝒟`, by elements `c₁`
and `c₂`. By amalgamation there are strong embeddings `k₁` and `k₂` of `V 𝒟` into one model that
agree on `B` and satisfy `k₁ c₁ = k₂ c₂` (`P0083.AgreeOn`). We look for a strong embedding of `V 𝒟`
into itself that fixes `M` and maps `c₁` to `c₂`. The candidates are the maps `P0083.selfHom`: they
permute the copies of the new marks, of the new rows and of the new columns, and change the readings
at the new marks.

The main point is `P0083.AgreeOn.row_eq`: if `k₁` and `k₂` map two new rows to the same element, and
the rows are independent from `M` over `B`, then they select the same marks of `M`. So a permutation
of the copies maps one row to the other. The same holds for the marks, and an element of `V 𝒟` is
determined by its mark, its row and a finite amount of information, which we adjust case by case.
-/

@[expose] public noncomputable section

universe u

namespace P0083

open FirstOrder FirstOrder.Language Cardinal
open scoped symmDiff

variable {Λ : Type u} [HasKinds Λ]

/-! ### Self-embeddings of `V 𝒟` over `𝒟` -/

section
variable (𝒟 : Data Λ) (τA : Equiv.Perm Λ) (τX : 𝒟.Selector → Equiv.Perm Λ) (τI : Equiv.Perm Λ)

/-- The permutation of the marks of `V 𝒟` that is given by a permutation of the copies. -/
def permA : Equiv.Perm (V 𝒟).toData.A :=
  Equiv.sumCongr (.refl _) (Equiv.prodCongr (.refl (Kind Λ)) τA)

/-- The permutation of the rows of `V 𝒟` that is given by permutations of the copies. -/
def permX : Equiv.Perm (V 𝒟).toData.X :=
  Equiv.sumCongr (.refl _) (Equiv.prodShear (.refl _) τX)

variable {𝒟}

theorem permA_swap (ν : Kind Λ) (ξ₁ ξ₂ : Λ) [DecidableEq Λ] :
    permA 𝒟 (Equiv.swap ξ₁ ξ₂) (.inr (ν, ξ₁)) = .inr (ν, ξ₂) :=
  congrArg (fun ξ => (.inr (ν, ξ) : (V 𝒟).toData.A)) (Equiv.swap_apply_left ξ₁ ξ₂)

theorem permX_swap (S : 𝒟.Selector) (ξ₁ ξ₂ : Λ) [DecidableEq Λ] :
    permX 𝒟 (fun _ => Equiv.swap ξ₁ ξ₂) (.inr (S, ξ₁)) = .inr (S, ξ₂) :=
  congrArg (fun ξ => (.inr (S, ξ) : (V 𝒟).toData.X)) (Equiv.swap_apply_left ξ₁ ξ₂)

/-- The permutations respect the sets of selected marks, because every row of `V 𝒟` selects marks of
`𝒟` only. -/
theorem mem_S_perm (x : (V 𝒟).toData.X) (a : (V 𝒟).toData.A) :
    permA 𝒟 τA a ∈ (V 𝒟).toData.S (permX 𝒟 τX x) ↔ a ∈ (V 𝒟).toData.S x := by
  rcases x with x | x <;> rcases a with a | a
  · exact Iff.rfl
  · exact ⟨fun ⟨_, _, h⟩ => (Sum.inl_ne_inr h).elim, fun ⟨_, _, h⟩ => (Sum.inl_ne_inr h).elim⟩
  · exact Iff.rfl
  · exact ⟨fun ⟨_, _, h⟩ => (Sum.inl_ne_inr h).elim, fun ⟨_, _, h⟩ => (Sum.inl_ne_inr h).elim⟩

theorem mem_map_inl_perm (D : Finset 𝒟.X) (x : (V 𝒟).toData.X) :
    permX 𝒟 τX x ∈ D.map (.inl : 𝒟.X ↪ (V 𝒟).toData.X) ↔
      x ∈ D.map (.inl : 𝒟.X ↪ (V 𝒟).toData.X) := by
  simp only [Finset.mem_map, Function.Embedding.inl_apply]
  rcases x with x | x
  · exact Iff.rfl
  · exact ⟨fun ⟨_, _, h⟩ => (Sum.inl_ne_inr h).elim, fun ⟨_, _, h⟩ => (Sum.inl_ne_inr h).elim⟩

/-- The permutations do not change the values at the columns of `𝒟`. -/
theorem base_permX (x : (V 𝒟).toData.X) (i : 𝒟.I) :
    (V 𝒟).toData.base (permX 𝒟 τX x) (.inl i) ↔ (V 𝒟).toData.base x (.inl i) := by
  have h1 := mem_S_perm 1 τX x (.inl (𝒟.mark i))
  have h2 := mem_map_inl_perm τX (𝒟.D i) x
  change Xor (permA 𝒟 1 (.inl (𝒟.mark i)) ∈ (V 𝒟).toData.S (permX 𝒟 τX x))
      (permX 𝒟 τX x ∈ (𝒟.D i).map (.inl : 𝒟.X ↪ (V 𝒟).toData.X)) ↔
    Xor (.inl (𝒟.mark i) ∈ (V 𝒟).toData.S x) (x ∈ (𝒟.D i).map (.inl : 𝒟.X ↪ (V 𝒟).toData.X))
  rw [h1, h2]

variable (g : (V 𝒟).toData.X → Kind Λ × Λ → Finset Λ) (hg : ∀ p u, {x | gam (g x p) u}.Finite)

/-- The change of the readings, which is trivial at the marks of `𝒟`. -/
def changeOf (x : (V 𝒟).toData.X) : (V 𝒟).toData.A → Finset Λ :=
  Sum.elim (fun _ => ∅) (g x)

include hg in
theorem finite_changeOf (a : (V 𝒟).toData.A) (w : Λ) :
    {x | gam (changeOf g x a) w}.Finite := by
  rcases a with a | p
  · simp [changeOf, not_gam_empty]
  · exact hg p w

variable [DecidableEq Λ]

open scoped Classical in
/-- The map on the columns of `V 𝒟`: it changes the support according to the change of the
readings. -/
def mapI : (V 𝒟).toData.I → (V 𝒟).toData.I
  | .inl i => .inl i
  | .inr (a, w, D, ξ) => .inr (permA 𝒟 τA a, w,
      (D ∆ (finite_changeOf g hg a w).toFinset).map (permX 𝒟 τX).toEmbedding, τI ξ)

theorem mapI_injective : Function.Injective (mapI τA τX τI g hg) := by
  classical
  rintro (i | ⟨a, w, D, ξ⟩) (i' | ⟨a', w', D', ξ'⟩) h
  · simpa [mapI] using h
  · simp [mapI] at h
  · simp [mapI] at h
  · simp only [mapI, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, rfl, h2, h3⟩ := h
    obtain rfl := (permA 𝒟 τA).injective h1
    obtain rfl := τI.injective h3
    have h4 := Finset.map_injective _ h2
    rw [symmDiff_left_inj] at h4
    rw [h4]

/-- The image of a new column, described by the rows in its support. -/
theorem mapI_inr {a : (V 𝒟).toData.A} {w : Λ} {D D' : Finset (V 𝒟).toData.X} {ξ : Λ}
    (h : ∀ x, permX 𝒟 τX x ∈ D' ↔ Xor (x ∈ D) (gam (changeOf g x a) w)) :
    mapI τA τX τI g hg (.inr (a, w, D, ξ)) = .inr (permA 𝒟 τA a, w, D', τI ξ) := by
  classical
  have : (D ∆ (finite_changeOf g hg a w).toFinset).map (permX 𝒟 τX).toEmbedding = D' := by
    ext y
    obtain ⟨x, rfl⟩ := (permX 𝒟 τX).surjective y
    rw [h, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_symmDiff]
    simp [Xor]
  rw [← this]
  rfl

/-- A self-embedding of `V 𝒟` over `𝒟`: permutations of the copies, and a change `g` of the
readings at the new marks. -/
def selfHom : Data.Hom (V 𝒟).toData (V 𝒟).toData where
  fA := (permA 𝒟 τA).toEmbedding
  fX := (permX 𝒟 τX).toEmbedding
  fI := ⟨mapI τA τX τI g hg, mapI_injective τA τX τI g hg⟩
  g := changeOf g
  kind_eq := by rintro (a | p) <;> rfl
  mark_eq := by rintro (i | ⟨a, w, D, ξ⟩) <;> rfl
  idx_eq := by rintro (i | ⟨a, w, D, ξ⟩) <;> rfl
  base_eq x i := by
    classical
    rcases i with i | ⟨a, w, D, ξ⟩
    · have h1 := base_permX τX x i
      have h2 : ¬ gam (changeOf g x (.inl (𝒟.mark i))) (𝒟.idx i) := not_gam_empty _
      change (V 𝒟).toData.base x (.inl i) ↔ Xor ((V 𝒟).toData.base (permX 𝒟 τX x) (.inl i))
        (gam (changeOf g x (.inl (𝒟.mark i))) (𝒟.idx i))
      rw [h1]
      grind
    · have h1 := mem_S_perm τA τX x a
      have h2 : permX 𝒟 τX x ∈ (D ∆ (finite_changeOf g hg a w).toFinset).map
          (permX 𝒟 τX).toEmbedding ↔ Xor (x ∈ D) (gam (changeOf g x a) w) := by
        rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_symmDiff]
        simp [Xor]
      change Xor (a ∈ (V 𝒟).toData.S x) (x ∈ D) ↔
        Xor (Xor (permA 𝒟 τA a ∈ (V 𝒟).toData.S (permX 𝒟 τX x))
          (permX 𝒟 τX x ∈ (D ∆ (finite_changeOf g hg a w).toFinset).map
          (permX 𝒟 τX).toEmbedding)) (gam (changeOf g x a) w)
      rw [h1, h2]
      grind

theorem selfHom_rd (x : (V 𝒟).toData.X) (a : (V 𝒟).toData.A) (k : Finset Λ) :
    (selfHom τA τX τI g hg).toEmb (.rd x a k) =
      .rd (permX 𝒟 τX x) (permA 𝒟 τA a) (k ∆ changeOf g x a) := rfl

theorem selfHom_col (i : (V 𝒟).toData.I) :
    (selfHom τA τX τI g hg).toEmb (.col i) = .col (mapI τA τX τI g hg i) := rfl

/-- The self-embeddings are the identity on `𝒟`. -/
theorem selfHom_inl (y : 𝒟.El) :
    (selfHom τA τX τI g hg).toEmb ((V 𝒟).inl.toEmb y) = (V 𝒟).inl.toEmb y := by
  rcases y with a | x | i | ⟨x, a, k⟩
  · rfl
  · rfl
  · rfl
  · rw [(V 𝒟).inl_isPlain.toEmb_rd]
    exact congrArg (Data.El.rd (𝒟 := (V 𝒟).toData) (.inl x) (.inl a)) (symmDiff_bot k)

/-- The self-embeddings are strong, because they are onto on the rows. -/
theorem strong_selfHom [Infinite Λ] (hΛ : #Λ ^ #(Kind Λ) = #Λ) (h : #𝒟.El ≤ #Λ) :
    Strong (selfHom τA τX τI g hg).toEmb.toHom.range :=
  (selfHom τA τX τI g hg).strong (card_V_X_le hΛ h) fun _ x _ => (permX 𝒟 τX).surjective x

end

/-! ### Two embeddings that agree on `B` -/

section
variable [DecidableEq Λ]

/-- The substructure `𝒟` of `V 𝒟`. -/
abbrev old (𝒟 : Data Λ) : (Lang Λ).Substructure (V 𝒟).toData.El := (V 𝒟).inl.toEmb.toHom.range

/-- Two strong embeddings of `V 𝒟` that agree on a strong substructure `B` of `𝒟`. -/
structure AgreeOn {𝒟 : Data Λ} {W : Type u} [(Lang Λ).Structure W]
    (k₁ k₂ : (V 𝒟).toData.El ↪[Lang Λ] W) (B : (Lang Λ).Substructure (V 𝒟).toData.El) : Prop where
  strong₁ : Strong k₁.toHom.range
  strong₂ : Strong k₂.toHom.range
  strong : Strong B
  le : B ≤ old 𝒟
  eq : ∀ b ∈ B, k₁ b = k₂ b

namespace AgreeOn

variable {𝒟 : Data Λ} {W : Type u} [(Lang Λ).Structure W]
  {k₁ k₂ : (V 𝒟).toData.El ↪[Lang Λ] W} {B : (Lang Λ).Substructure (V 𝒟).toData.El}

theorem symm (h : AgreeOn k₁ k₂ B) : AgreeOn k₂ k₁ B :=
  ⟨h.strong₂, h.strong₁, h.strong, h.le, fun b hb => (h.eq b hb).symm⟩

/-- If `k₁ y₁ = k₂ y₂` and `y₁` is in `B`, then `y₁ = y₂`. -/
theorem eq_of_mem (h : AgreeOn k₁ k₂ B) {y₁ y₂ : (V 𝒟).toData.El} (hk : k₁ y₁ = k₂ y₂)
    (hy : y₁ ∈ B) : y₁ = y₂ :=
  k₂.injective ((h.eq y₁ hy).symm.trans hk)

theorem map_eq (h : AgreeOn k₁ k₂ B) : B.map k₁.toHom = B.map k₂.toHom := by
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, (h.eq b hb).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, h.eq b hb⟩

/-- Suppose that `k₁` and `k₂` map two marks to the same element, and that the marks are in `B` if
they are in `𝒟`. Then the marks are the same mark in `B`, or they are new and have the same kind. -/
theorem mark_eq (h : AgreeOn k₁ k₂ B) {a₁ a₂ : (V 𝒟).toData.A}
    (hk : k₁ (.mark a₁) = k₂ (.mark a₂)) (h₁ : Data.El.mark a₁ ∈ old 𝒟 → Data.El.mark a₁ ∈ B)
    (h₂ : Data.El.mark a₂ ∈ old 𝒟 → Data.El.mark a₂ ∈ B) :
    (∃ a, a₁ = .inl a ∧ a₂ = .inl a ∧ (.mark (.inl a) : (V 𝒟).toData.El) ∈ B) ∨
      ∃ ν ξ₁ ξ₂, a₁ = .inr (ν, ξ₁) ∧ a₂ = .inr (ν, ξ₂) := by
  rcases a₁ with a | ⟨ν₁, ξ₁⟩
  · have h3 := h₁ ((V 𝒟).inl.mark_mem_range.2 ⟨a, rfl⟩)
    exact .inl ⟨a, rfl, (Data.El.mark.inj (h.eq_of_mem hk h3)).symm, h3⟩
  · rcases a₂ with a | ⟨ν₂, ξ₂⟩
    · have h3 := h₂ ((V 𝒟).inl.mark_mem_range.2 ⟨a, rfl⟩)
      exact .inl ⟨a, (Data.El.mark.inj (h.symm.eq_of_mem hk.symm h3)).symm, rfl, h3⟩
    · have h3 : Is Λ (.mark ν₁) (k₁ (.mark (.inr (ν₁, ξ₁)))) := (is_map_iff k₁).2 (by simp)
      rw [hk, is_map_iff] at h3
      obtain rfl : ν₁ = ν₂ := by simpa using h3
      exact .inr ⟨ν₁, ξ₁, ξ₂, rfl, rfl⟩

variable [Infinite Λ]

/-- Suppose that `k₁` and `k₂` map two new rows to the same element, and that the first row is
independent from `𝒟` over `B`. Then every mark that the first row selects is in `B`, and the second
row selects it, too: whether a row selects a mark of `B` can be seen in the images under `k₁` and
`k₂`. -/
theorem sel_of_sel (h : AgreeOn k₁ k₂ B) (hM : Strong (old 𝒟)) {S₁ S₂ : 𝒟.Selector} {ξ₁ ξ₂ : Λ}
    (hk : k₁ (.row (.inr (S₁, ξ₁))) = k₂ (.row (.inr (S₂, ξ₂))))
    (h₁ : RowInd B (old 𝒟) (.row (.inr (S₁, ξ₁)))) : S₁.1 ⊆ S₂.1 := by
  have hnew (S : 𝒟.Selector) (ξ : Λ) : (.inr (S, ξ) : (V 𝒟).toData.X) ∉ Set.range (V 𝒟).inl.fX := by
    simp
  have hsel (S : 𝒟.Selector) (ξ : Λ) (a : 𝒟.A) :
      Sel (old 𝒟) (.row (.inr (S, ξ))) (.mark (.inl a)) ↔ a ∈ S.1 :=
    ((V 𝒟).inl.sel_iff (V 𝒟).inl_isPlain.mem_range (hnew S ξ) a).trans
      (Sum.inl_injective.mem_set_image (s := S.1))
  have hrow (S : 𝒟.Selector) (ξ : Λ) : (.row (.inr (S, ξ)) : (V 𝒟).toData.El) ∉ old 𝒟 := fun h =>
    hnew S ξ ((V 𝒟).inl.row_mem_range.1 h)
  intro a ha
  have hs₁ := (hsel S₁ ξ₁ a).2 ha
  have haM : (.mark (.inl a) : (V 𝒟).toData.El) ∈ old 𝒟 := (V 𝒟).inl.mark_mem_range.2 ⟨a, rfl⟩
  have hν : Is Λ (.mark (𝒟.kind a)) (Data.El.mark (.inl a) : (V 𝒟).toData.El) := by simp
  have haB := h₁.2 (hrow S₁ ξ₁) _ haM _ hν hs₁
  have h3 := (sel_map_iff k₁ h.strong₁ (by simp) hν).2 (hs₁.anti h.le)
  rw [h.map_eq, hk, h.eq _ haB, sel_map_iff k₂ h.strong₂ (by simp) hν] at h3
  exact (hsel S₂ ξ₂ a).1 ((hM.sel_mono h.strong h.le (hrow S₂ ξ₂) (by simp) haB hν).1 h3)

/-- Suppose that `k₁` and `k₂` map two rows to the same element, and that both rows are independent
from `𝒟` over `B`. Then the rows are the same row of `𝒟`, or they are new and select the same
marks. -/
theorem row_eq (h : AgreeOn k₁ k₂ B) (hM : Strong (old 𝒟)) {x₁ x₂ : (V 𝒟).toData.X}
    (hk : k₁ (.row x₁) = k₂ (.row x₂)) (h₁ : RowInd B (old 𝒟) (.row x₁))
    (h₂ : RowInd B (old 𝒟) (.row x₂)) :
    (∃ x, x₁ = .inl x ∧ x₂ = .inl x) ∨ ∃ S ξ₁ ξ₂, x₁ = .inr (S, ξ₁) ∧ x₂ = .inr (S, ξ₂) := by
  rcases x₁ with x | ⟨S₁, ξ₁⟩
  · have h3 := h₁.1 ((V 𝒟).inl.row_mem_range.2 ⟨x, rfl⟩)
    exact .inl ⟨x, rfl, (Data.El.row.inj (h.eq_of_mem hk h3)).symm⟩
  · rcases x₂ with x | ⟨S₂, ξ₂⟩
    · have h3 := h₂.1 ((V 𝒟).inl.row_mem_range.2 ⟨x, rfl⟩)
      exact .inl ⟨x, (Data.El.row.inj (h.symm.eq_of_mem hk.symm h3)).symm, rfl⟩
    · obtain rfl : S₁ = S₂ := Subtype.ext
        ((h.sel_of_sel hM hk h₁).antisymm (h.symm.sel_of_sel hM hk.symm h₂))
      exact .inr ⟨S₁, ξ₁, ξ₂, rfl, rfl⟩

end AgreeOn

/-! ### The four cases -/

/-- If two injective maps have the same image on the finite sets `F₁` and `F₂`, then a permutation
maps `F₁` onto `F₂`. -/
theorem exists_perm_of_image_eq {α β : Type*} {u₁ u₂ : α → β} (h₁ : Function.Injective u₁)
    (h₂ : Function.Injective u₂) {F₁ F₂ : Finset α} (h : u₁ '' F₁ = u₂ '' F₂) :
    ∃ τ : Equiv.Perm α, ∀ a, τ a ∈ F₂ ↔ a ∈ F₁ := by
  have hc : F₁.card = F₂.card := by
    rw [← Set.ncard_coe_finset F₁, ← Set.ncard_coe_finset F₂, ← Set.ncard_image_of_injective _ h₁,
      h, Set.ncard_image_of_injective _ h₂]
  obtain ⟨τ, rfl⟩ := Equiv.Perm.exists_map_finset_eq F₁ F₂ hc
  exact ⟨τ, fun a => Finset.mem_map' τ.toEmbedding⟩

/-- A column of `M` that is independent from `M` over `B` is in `B`. -/
theorem Indep.mem_of_isCol {N : Type u} [(Lang Λ).Structure N] {B M : (Lang Λ).Substructure N}
    (hB : FrameOn B) (hM : FrameOn M) {c a : N} {u : Λ} (h : Indep B M c) (hc : IsCol Λ c a u)
    (hcM : c ∈ M) : c ∈ B := by
  obtain ⟨ν, hν⟩ := hM.exists_kind_of_isCol hcM hc
  have ha : a ∈ B := by
    have h1 := h.1 ν (by rwa [hc.2]) (markOf_mem hcM)
    rwa [hc.2] at h1
  obtain ⟨t, ht, ht'⟩ := hB.exists_col a ha ν hν u
  exact (h.2.2 t ht a u hc ht').1 hcM

namespace AgreeOn

variable {𝒟 : Data Λ} {W : Type u} [(Lang Λ).Structure W]
  {k₁ k₂ : (V 𝒟).toData.El ↪[Lang Λ] W} {B : (Lang Λ).Substructure (V 𝒟).toData.El}

/-- A permutation of the copies maps the mark `a₁` to the mark `a₂`. -/
theorem exists_permA (h : AgreeOn k₁ k₂ B) {a₁ a₂ : (V 𝒟).toData.A}
    (hk : k₁ (.mark a₁) = k₂ (.mark a₂)) (h₁ : Data.El.mark a₁ ∈ old 𝒟 → Data.El.mark a₁ ∈ B)
    (h₂ : Data.El.mark a₂ ∈ old 𝒟 → Data.El.mark a₂ ∈ B) : ∃ τA, permA 𝒟 τA a₁ = a₂ := by
  rcases h.mark_eq hk h₁ h₂ with ⟨a, rfl, rfl, -⟩ | ⟨ν, ξ₁, ξ₂, rfl, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap ξ₁ ξ₂, permA_swap ν ξ₁ ξ₂⟩

variable [Infinite Λ]

/-- Permutations of the copies map the row `x₁` to the row `x₂`. -/
theorem exists_permX (h : AgreeOn k₁ k₂ B) (hM : Strong (old 𝒟)) {x₁ x₂ : (V 𝒟).toData.X}
    (hk : k₁ (.row x₁) = k₂ (.row x₂)) (h₁ : RowInd B (old 𝒟) (.row x₁))
    (h₂ : RowInd B (old 𝒟) (.row x₂)) : ∃ τX, permX 𝒟 τX x₁ = x₂ := by
  rcases h.row_eq hM hk h₁ h₂ with ⟨x, rfl, rfl⟩ | ⟨S, ξ₁, ξ₂, rfl, rfl⟩
  · exact ⟨fun _ => 1, rfl⟩
  · exact ⟨fun _ => Equiv.swap ξ₁ ξ₂, permX_swap S ξ₁ ξ₂⟩

/-- Suppose that every row in `E₁` corresponds to a row in `E₂`, that is, `k₁` and `k₂` map them to
the same element, and that all rows in `E₁` and `E₂` are independent from `𝒟` over `B`. Then the
rows of `𝒟` in `E₁` are in `E₂`, and the new rows in `E₁` correspond to new rows in `E₂` that select
the same marks. -/
theorem mem_of_image_subset (h : AgreeOn k₁ k₂ B) (hM : Strong (old 𝒟))
    {E₁ E₂ : Set (V 𝒟).toData.X} (hE : k₁ '' (.row '' E₁) ⊆ k₂ '' (.row '' E₂))
    (h₁ : ∀ x ∈ E₁, RowInd B (old 𝒟) (.row x)) (h₂ : ∀ x ∈ E₂, RowInd B (old 𝒟) (.row x)) :
    (∀ x, .inl x ∈ E₁ → .inl x ∈ E₂) ∧ ∀ S ξ, .inr (S, ξ) ∈ E₁ →
      ∃ ξ', .inr (S, ξ') ∈ E₂ ∧ k₂ (.row (.inr (S, ξ'))) = k₁ (.row (.inr (S, ξ))) := by
  have key : ∀ x ∈ E₁, ∃ x' ∈ E₂, k₁ (.row x) = k₂ (.row x') := by
    intro x hx
    obtain ⟨_, ⟨x', hx', rfl⟩, h3⟩ := hE ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x', hx', h3.symm⟩
  refine ⟨fun x hx => ?_, fun S ξ hx => ?_⟩
  · obtain ⟨x', hx', h3⟩ := key _ hx
    rcases h.row_eq hM h3 (h₁ _ hx) (h₂ _ hx') with ⟨y, h4, rfl⟩ | ⟨S, ξ₁, ξ₂, h4, -⟩
    · exact h4 ▸ hx'
    · exact (Sum.inl_ne_inr h4).elim
  · obtain ⟨x', hx', h3⟩ := key _ hx
    rcases h.row_eq hM h3 (h₁ _ hx) (h₂ _ hx') with ⟨y, h4, -⟩ | ⟨S', ξ₁, ξ₂, h4, rfl⟩
    · exact (Sum.inr_ne_inl h4).elim
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective h4)
      exact ⟨ξ₂, hx', h3.symm⟩

/-- Suppose that `k₁` and `k₂` map two finite sets of rows to the same set, and that all these rows
are independent from `𝒟` over `B`. Then a permutation of the copies maps one set onto the other. -/
theorem exists_permX_finset (h : AgreeOn k₁ k₂ B) (hM : Strong (old 𝒟))
    {E₁ E₂ : Finset (V 𝒟).toData.X} (hE : k₁ '' (.row '' (E₁ : Set (V 𝒟).toData.X)) =
      k₂ '' (.row '' (E₂ : Set (V 𝒟).toData.X)))
    (h₁ : ∀ x ∈ E₁, RowInd B (old 𝒟) (.row x)) (h₂ : ∀ x ∈ E₂, RowInd B (old 𝒟) (.row x)) :
    ∃ τX, ∀ x, permX 𝒟 τX x ∈ E₂ ↔ x ∈ E₁ := by
  classical
  obtain ⟨h3, h4⟩ := h.mem_of_image_subset hM hE.subset h₁ h₂
  obtain ⟨h5, h6⟩ := h.symm.mem_of_image_subset hM hE.superset h₂ h₁
  have hinj (S : 𝒟.Selector) : Function.Injective fun ξ : Λ => (.inr (S, ξ) : (V 𝒟).toData.X) :=
    fun ξ ξ' h => congrArg Prod.snd (Sum.inr_injective h)
  have hpre (E : Finset (V 𝒟).toData.X) (S : 𝒟.Selector) (ξ : Λ) :
      ξ ∈ E.preimage _ (hinj S).injOn ↔ .inr (S, ξ) ∈ E := Finset.mem_preimage
  have hinj' (k : (V 𝒟).toData.El ↪[Lang Λ] W) (S : 𝒟.Selector) :
      Function.Injective fun ξ : Λ => k (.row (.inr (S, ξ))) :=
    fun ξ ξ' h => hinj S (Data.El.row.inj (k.injective h))
  have key (S : 𝒟.Selector) : ∃ τ : Equiv.Perm Λ, ∀ ξ, .inr (S, τ ξ) ∈ E₂ ↔ .inr (S, ξ) ∈ E₁ := by
    obtain ⟨τ, hτ⟩ := exists_perm_of_image_eq (hinj' k₁ S) (hinj' k₂ S)
      (F₁ := E₁.preimage _ (hinj S).injOn) (F₂ := E₂.preimage _ (hinj S).injOn) (by
        ext y
        constructor
        · rintro ⟨ξ, hξ, rfl⟩
          obtain ⟨ξ', h7, h8⟩ := h4 S ξ ((hpre E₁ S ξ).1 hξ)
          exact ⟨ξ', (hpre E₂ S ξ').2 h7, h8⟩
        · rintro ⟨ξ, hξ, rfl⟩
          obtain ⟨ξ', h7, h8⟩ := h6 S ξ ((hpre E₂ S ξ).1 hξ)
          exact ⟨ξ', (hpre E₁ S ξ').2 h7, h8⟩)
    exact ⟨τ, fun ξ => (hpre E₂ S (τ ξ)).symm.trans ((hτ ξ).trans (hpre E₁ S ξ))⟩
  choose τX hτ using key
  refine ⟨τX, ?_⟩
  rintro (x | ⟨S, ξ⟩)
  · exact ⟨h5 x, h3 x⟩
  · exact hτ S ξ

/-- The case of a reading. If its mark is in `B`, then the values at the columns of `B` determine
it. If its mark is new, then we change the readings at this mark and this row. -/
theorem exists_selfHom_rd (h : AgreeOn k₁ k₂ B) (hM : Strong (old 𝒟)) {x₁ x₂ : (V 𝒟).toData.X}
    {a₁ a₂ : (V 𝒟).toData.A} {g₁ g₂ : Finset Λ} (hk : k₁ (.rd x₁ a₁ g₁) = k₂ (.rd x₂ a₂ g₂))
    (h₁ : Indep B (old 𝒟) (.rd x₁ a₁ g₁)) (h₂ : Indep B (old 𝒟) (.rd x₂ a₂ g₂)) :
    ∃ τA τX τI g hg, (selfHom (𝒟 := 𝒟) τA τX τI g hg).toEmb (.rd x₁ a₁ g₁) = .rd x₂ a₂ g₂ := by
  classical
  have hka : k₁ (.mark a₁) = k₂ (.mark a₂) := by
    have h3 := congrArg (markOf Λ) hk
    rwa [← map_markOf, ← map_markOf] at h3
  have hkx : k₁ (.row x₁) = k₂ (.row x₂) := by
    have h3 := congrArg (rowOf Λ) hk
    rwa [← map_rowOf, ← map_rowOf] at h3
  obtain ⟨τX, rfl⟩ := h.exists_permX hM hkx (h₁.2.1 (by simp)) (h₂.2.1 (by simp))
  rcases h.mark_eq hka (h₁.1 ((V 𝒟).toData.kind a₁) (by simp))
    (h₂.1 ((V 𝒟).toData.kind a₂) (by simp)) with ⟨a, rfl, rfl, ha⟩ | ⟨ν, ξ₁, ξ₂, rfl, rfl⟩
  · -- the mark is in `B`: compare the values at the columns of `B`
    obtain rfl : g₁ = g₂ := by
      refine gam_injective fun u => ?_
      obtain ⟨t, ht, ht'⟩ := h.strong.frame.exists_col _ ha (𝒟.kind a) (by simp) u
      obtain ⟨t, rfl, hta, rfl⟩ := Data.El.isCol_iff.1 ht'
      obtain ⟨t, rfl⟩ := (V 𝒟).inl.col_mem_range.1 (h.le ht)
      have h3 : Val Λ (Data.El.rd x₁ (.inl a) g₁) (.col ((V 𝒟).inl.fI t)) ↔
          Val Λ (Data.El.rd (permX 𝒟 τX x₁) (.inl a) g₂) (.col ((V 𝒟).inl.fI t)) := by
        rw [← val_map_iff k₁, hk, h.eq _ ht, val_map_iff]
      have h4 := base_permX τX x₁ t
      rw [Data.El.val_rd_col, Data.El.val_rd_col] at h3
      have h5 := Data.El.mark.inj hta
      simp only [Data.Ext.inl_fI, Function.Embedding.inl_apply] at h3 h5 ⊢
      rw [h4] at h3
      grind
    exact ⟨1, τX, 1, fun _ _ => ∅, fun _ _ => by simp [not_gam_empty],
      congrArg (Data.El.rd (𝒟 := (V 𝒟).toData) (permX 𝒟 τX x₁) (.inl a)) (symmDiff_bot g₁)⟩
  · -- the mark is new: change the readings
    refine ⟨Equiv.swap ξ₁ ξ₂, τX, 1,
      fun x p => if x = x₁ ∧ p = (ν, ξ₁) then g₁ ∆ g₂ else ∅, fun p u => ?_, ?_⟩
    · refine (Set.finite_singleton x₁).subset fun x hx => ?_
      by_contra hne
      have h3 : ¬ (x = x₁ ∧ p = (ν, ξ₁)) := fun h => hne h.1
      simp [h3, not_gam_empty] at hx
    · rw [selfHom_rd, permA_swap]
      refine congrArg (Data.El.rd (𝒟 := (V 𝒟).toData) (permX 𝒟 τX x₁) (.inr (ν, ξ₂))) ?_
      change g₁ ∆ (if x₁ = x₁ ∧ (ν, ξ₁) = (ν, ξ₁) then g₁ ∆ g₂ else ∅) = g₂
      simp

/-- The case of a column. If its mark is in `B`, then we compare it with a column `t` of `B`: the
rows at which it differs from `t` are independent from `𝒟` over `B`, so permutations of the copies
map these rows to the right place. If its mark is new, then a change of the readings changes the
support as we like. -/
theorem exists_selfHom_col (h : AgreeOn k₁ k₂ B) (hM : Strong (old 𝒟)) {i₁ i₂ : (V 𝒟).toData.I}
    (hk : k₁ (.col i₁) = k₂ (.col i₂)) (h₁ : Indep B (old 𝒟) (.col i₁))
    (h₂ : Indep B (old 𝒟) (.col i₂)) :
    ∃ τA τX τI g hg, (selfHom (𝒟 := 𝒟) τA τX τI g hg).toEmb (.col i₁) = .col i₂ := by
  classical
  have hka : k₁ (.mark ((V 𝒟).toData.mark i₁)) = k₂ (.mark ((V 𝒟).toData.mark i₂)) := by
    have h3 := congrArg (markOf Λ) hk
    rwa [← map_markOf, ← map_markOf] at h3
  have hu : (V 𝒟).toData.idx i₁ = (V 𝒟).toData.idx i₂ := by
    have h3 : Is Λ (.col ((V 𝒟).toData.idx i₁)) (k₁ (.col i₁)) := (is_map_iff k₁).2 (by simp)
    rw [hk, is_map_iff] at h3
    simpa using h3
  -- if one of the columns is in `𝒟`, then it is in `B`, and the columns are equal
  have hold (h3 : Data.El.col i₁ = Data.El.col i₂) (h4 : Data.El.col i₁ ∈ old 𝒟) :
      ∃ τA τX τI g hg, (selfHom (𝒟 := 𝒟) τA τX τI g hg).toEmb (.col i₁) = .col i₂ := by
    refine ⟨1, fun _ => 1, 1, fun _ _ => ∅, fun _ _ => by simp [not_gam_empty], ?_⟩
    obtain ⟨y, hy⟩ := h4
    rw [← h3, ← hy]
    exact selfHom_inl _ _ _ _ _ y
  have hcol (i : (V 𝒟).toData.I) :
      IsCol Λ (.col i : (V 𝒟).toData.El) (.mark ((V 𝒟).toData.mark i)) ((V 𝒟).toData.idx i) := by
    simp
  by_cases ho₁ : Data.El.col i₁ ∈ old 𝒟
  · exact hold (h.eq_of_mem hk (h₁.mem_of_isCol h.strong.frame hM.frame (hcol i₁) ho₁)) ho₁
  by_cases ho₂ : Data.El.col i₂ ∈ old 𝒟
  · have h3 := h.symm.eq_of_mem hk.symm (h₂.mem_of_isCol h.strong.frame hM.frame (hcol i₂) ho₂)
    exact hold h3.symm (h3 ▸ ho₂)
  rcases i₁ with i | ⟨a₁, u, D₁, ξ₁⟩
  · exact (ho₁ ((V 𝒟).inl.col_mem_range.2 ⟨i, rfl⟩)).elim
  rcases i₂ with i | ⟨a₂, u', D₂, ξ₂⟩
  · exact (ho₂ ((V 𝒟).inl.col_mem_range.2 ⟨i, rfl⟩)).elim
  obtain rfl : u = u' := hu
  rcases h.mark_eq hka (h₁.1 ((V 𝒟).toData.kind a₁) (by simp))
    (h₂.1 ((V 𝒟).toData.kind a₂) (by simp)) with ⟨a, rfl, rfl, ha⟩ | ⟨ν, η₁, η₂, rfl, rfl⟩
  · -- the mark is in `B`: compare the columns with a column of `B`
    obtain ⟨t, ht, ht'⟩ := h.strong.frame.exists_col _ ha (𝒟.kind a) (by simp) u
    obtain ⟨t, rfl, hta, hti⟩ := Data.El.isCol_iff.1 ht'
    obtain ⟨t, rfl⟩ := (V 𝒟).inl.col_mem_range.1 (h.le ht)
    let Dt : Finset (V 𝒟).toData.X := (𝒟.D t).map .inl
    have hdif (D : Finset (V 𝒟).toData.X) (ξ : Λ) :
        dif Λ (Data.El.col (.inr (.inl a, u, D, ξ)) : (V 𝒟).toData.El) (.col ((V 𝒟).inl.fI t)) =
          .row '' ((D ∆ Dt : Finset (V 𝒟).toData.X) : Set (V 𝒟).toData.X) := by
      rw [Data.dif_col (𝒟 := (V 𝒟).toData) (i := .inr (.inl a, u, D, ξ))
        (t := (V 𝒟).inl.fI t) (Data.El.mark.inj hta) hti]
      congr 1
      ext x
      simp only [Finset.mem_coe, Finset.mem_symmDiff]
      exact Iff.rfl
    have hR₁ := (h₁.2.2 _ ht _ u (hcol _) ht').2
    have hR₂ := (h₂.2.2 _ ht _ u (hcol _) ht').2
    have hE := (dif_map k₁ h.strong₁ (hcol _) ht').symm.trans
      ((congrArg₂ (dif Λ) hk (h.eq _ ht)).trans (dif_map k₂ h.strong₂ (hcol _) ht'))
    rw [hdif] at hR₁ hR₂
    rw [hdif, hdif] at hE
    obtain ⟨τX, hτ⟩ := h.exists_permX_finset hM hE (fun x hx => hR₁ _ ⟨x, hx, rfl⟩)
      fun x hx => hR₂ _ ⟨x, hx, rfl⟩
    refine ⟨1, τX, Equiv.swap ξ₁ ξ₂, fun _ _ => ∅, fun _ _ => by simp [not_gam_empty], ?_⟩
    rw [selfHom_col]
    refine congrArg Data.El.col ((mapI_inr 1 τX _ _ _ (D' := D₂) fun x => ?_).trans ?_)
    · have h3 := hτ x
      have h4 : permX 𝒟 τX x ∈ Dt ↔ x ∈ Dt := mem_map_inl_perm τX (𝒟.D t) x
      have h5 : ¬ gam (changeOf (𝒟 := 𝒟) (fun _ _ => ∅) x (.inl a)) u := not_gam_empty u
      rw [Finset.mem_symmDiff, Finset.mem_symmDiff] at h3
      grind
    · rw [Equiv.swap_apply_left]
      rfl
  · -- the mark is new: change the readings
    obtain ⟨g₀, hg₀⟩ := exists_gam u
    refine ⟨Equiv.swap η₁ η₂, fun _ => 1, Equiv.swap ξ₁ ξ₂,
      fun x p => if x ∈ D₁ ∆ D₂ ∧ p = (ν, η₁) then g₀ else ∅, fun p w => ?_, ?_⟩
    · refine (D₁ ∆ D₂).finite_toSet.subset fun x hx => ?_
      by_contra hne
      have h3 : ¬ (x ∈ D₁ ∆ D₂ ∧ p = (ν, η₁)) := fun h => hne h.1
      simp [h3, not_gam_empty] at hx
    · rw [selfHom_col]
      refine congrArg Data.El.col ((mapI_inr _ _ _ _ _ (D' := D₂) fun x => ?_).trans ?_)
      · have h3 : permX 𝒟 (fun _ => 1) x = x := by rcases x with x | x <;> rfl
        rw [h3]
        change _ ↔ Xor (x ∈ D₁) (gam (if x ∈ D₁ ∆ D₂ ∧ (ν, η₁) = (ν, η₁) then g₀ else ∅) u)
        have h4 := not_gam_empty u
        by_cases h5 : x ∈ D₁ ∆ D₂
        · simp only [h5, and_self, ite_true]
          rw [Finset.mem_symmDiff] at h5
          grind
        · simp only [h5, false_and, ite_false]
          rw [Finset.mem_symmDiff] at h5
          grind
      · rw [Equiv.swap_apply_left, permA_swap]

/-- **The main step.** Suppose that `k₁ c₁ = k₂ c₂`, and that `c₁` and `c₂` are independent from `𝒟`
over `B`. Then one of the embeddings `selfHom` maps `c₁` to `c₂`. -/
theorem exists_selfHom (h : AgreeOn k₁ k₂ B) (hM : Strong (old 𝒟)) {c₁ c₂ : (V 𝒟).toData.El}
    (hk : k₁ c₁ = k₂ c₂) (h₁ : Indep B (old 𝒟) c₁) (h₂ : Indep B (old 𝒟) c₂) :
    ∃ τA τX τI g hg, (selfHom (𝒟 := 𝒟) τA τX τI g hg).toEmb c₁ = c₂ := by
  have hs (s : Srt Λ) (h3 : Is Λ s c₁) : Is Λ s c₂ := by
    rwa [← is_map_iff k₂, ← hk, is_map_iff]
  have h0 : ∀ (_ : Kind Λ × Λ) (u : Λ), {_x : (V 𝒟).toData.X | gam ∅ u}.Finite := fun _ _ => by
    simp [not_gam_empty]
  rcases c₁ with a₁ | x₁ | i₁ | ⟨x₁, a₁, g₁⟩
  · obtain ⟨a₂, rfl, -⟩ := Data.El.is_mark_iff.1 (hs (.mark ((V 𝒟).toData.kind a₁)) (by simp))
    obtain ⟨τA, rfl⟩ := h.exists_permA hk (h₁.1 ((V 𝒟).toData.kind a₁) (by simp))
      (h₂.1 ((V 𝒟).toData.kind a₂) (by simp))
    exact ⟨τA, fun _ => 1, 1, fun _ _ => ∅, h0, rfl⟩
  · obtain ⟨x₂, rfl⟩ := Data.El.is_row_iff.1 (hs .row (by simp))
    obtain ⟨τX, rfl⟩ := h.exists_permX hM hk (h₁.2.1 (by simp)) (h₂.2.1 (by simp))
    exact ⟨1, τX, 1, fun _ _ => ∅, h0, rfl⟩
  · obtain ⟨i₂, rfl, -⟩ := Data.El.is_col_iff.1 (hs (.col ((V 𝒟).toData.idx i₁)) (by simp))
    exact h.exists_selfHom_col hM hk h₁ h₂
  · obtain ⟨x₂, a₂, g₂, rfl⟩ := Data.El.is_rd_iff.1 (hs .rd (by simp))
    exact h.exists_selfHom_rd hM hk h₁ h₂

end AgreeOn

/-! ### The theorem -/

/-- **Uniqueness.** Two types over `M` that do not fork over `B` and have the same restriction to
`B` are equal. -/
theorem uniqueness [Infinite Λ] (hΛ : #Λ ^ #(Kind Λ) = #Λ) : (indep Λ).Uniqueness := by
  intro M N₁ N₂ f₁ f₂ B c₁ c₂ hf₁ hf₂ hB _ h₁ h₂ hs
  -- both types are realized in `V 𝒟`, where `𝒟` are data for `M`
  obtain ⟨𝒟, -, ⟨ψ⟩⟩ := exists_data M.card_eq.le M.mem
  have h𝒟 : #𝒟.El ≤ #Λ := (mk_congr ψ.toEquiv).trans_le M.card_eq.le
  obtain ⟨F₁, hF₁, hf₁', -⟩ := exists_into_V hΛ h𝒟 (.id 𝒟) Data.Hom.id_isPlain N₁.card_eq.le
    (f₁.comp ψ.toEmbedding) (strong_comp_equiv hf₁ ψ)
  obtain ⟨F₂, hF₂, hf₂', -⟩ := exists_into_V hΛ h𝒟 (.id 𝒟) Data.Hom.id_isPlain N₂.card_eq.le
    (f₂.comp ψ.toEmbedding) (strong_comp_equiv hf₂ ψ)
  simp only [Data.Hom.toEmb_id] at hf₁' hf₂'
  -- the images of `B` and `M` in `V 𝒟`
  let ι : M ↪[Lang Λ] (V 𝒟).toData.El := (V 𝒟).inl.toEmb.comp ψ.symm.toEmbedding
  have hι : Strong ι.toHom.range := strong_comp_equiv (strong_inl_V hΛ h𝒟) ψ.symm
  have hιψ (y) : ι (ψ y) = (V 𝒟).inl.toEmb y :=
    congrArg (V 𝒟).inl.toEmb (ψ.symm_apply_apply y)
  have hMr : ι.toHom.range = old 𝒟 := range_comp_equiv _ _
  have key {N : (aec Λ).Model #Λ} {f : M ↪[Lang Λ] N} {F : N ↪[Lang Λ] (V 𝒟).toData.El} {c : N}
      (hF : Strong F.toHom.range) (hf : ∀ y, F (f (ψ y)) = (V 𝒟).inl.toEmb y)
      (h : Indep (B.map f.toHom) f.toHom.range c) : Indep (B.map ι.toHom) (old 𝒟) (F c) := by
    have h3 : F.comp f = ι := by
      ext m
      obtain ⟨y, rfl⟩ := ψ.surjective m
      exact (hf y).trans (hιψ y).symm
    have h4 := (indep_map_iff F hF N.mem.1 c).2 h
    rwa [Substructure.map_map, ← Hom.range_comp, ← Embedding.comp_toHom, h3, hMr] at h4
  -- embeddings of `V 𝒟` that agree on `B` and identify the two elements
  obtain ⟨W, k₁, k₂, hk₁, hk₂, hk, hc⟩ :
      (aec Λ).SameType #Λ (fun b : B => F₁ (f₁ b)) (F₁ c₁) (fun b : B => F₂ (f₂ b)) (F₂ c₂) :=
    AEC.SameType.comp (V₁ := modelV hΛ h𝒟) (V₂ := modelV hΛ h𝒟) (amalgamation hΛ) hF₁ hF₂ hs
  have hag : AgreeOn k₁ k₂ (B.map ι.toHom) :=
    { strong₁ := hk₁
      strong₂ := hk₂
      strong := (AEC.strong_map_iff (K := aec Λ) hι).2 hB
      le := by
        rintro _ ⟨b, -, rfl⟩
        rw [← hMr]
        exact ⟨b, rfl⟩
      eq := by
        rintro _ ⟨b, hb, rfl⟩
        obtain ⟨y, rfl⟩ := ψ.surjective b
        exact (congrArg k₁ ((hιψ y).trans (hf₁' y).symm)).trans ((hk ⟨ψ y, hb⟩).trans
          (congrArg k₂ ((hf₂' y).trans (hιψ y).symm))) }
  obtain ⟨τA, τX, τI, g, hg, hσ⟩ := hag.exists_selfHom (strong_inl_V hΛ h𝒟) hc
    (key hF₁ hf₁' h₁) (key hF₂ hf₂' h₂)
  have h3 : (aec Λ).SameType #Λ (fun m => F₁ (f₁ m)) (F₁ c₁) (fun m => F₂ (f₂ m)) (F₂ c₂) := by
    refine ⟨modelV hΛ h𝒟, (selfHom τA τX τI g hg).toEmb, .refl _ _,
      strong_selfHom τA τX τI g hg hΛ h𝒟,
      AEC.isStrong_equiv (K := aec Λ) (.refl _ _) (mem_V hΛ h𝒟), fun m => ?_, hσ⟩
    obtain ⟨y, rfl⟩ := ψ.surjective m
    exact (congrArg _ (hf₁' y)).trans ((selfHom_inl _ _ _ _ _ y).trans (hf₂' y).symm)
  exact h3.of_comp hF₁ hF₂

end

end P0083
