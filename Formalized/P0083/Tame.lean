module

public import Formalized.Common.AECSuperstable
public import Formalized.P0083.Universal

/-!
# P0083: the class is not tame

Let `M` be a model of cardinality `|Λ|` in the class `P0083.aec Λ`, and let `S` and `S'` be two
different sets of marks of `M` that contain at most one mark of each kind. There are two types over
`M`, the type of a row that selects the marks in `S` and the type of a row that selects the marks in
`S'`. They are different, but they have the same restriction to every subset of `M` of cardinality
less than `|Λ|` (`P0083.exists_types_ne`). So the class is not `θ`-tame for any `θ < |Λ|`
(`P0083.not_isTame`).

The reason is the following. Let `Z` be a small subset of `M`. Some `ξ ∈ Λ` is not the index of any
column in `Z`. At a mark that is in one of the sets `S` and `S'`, but not in the other one, we
change the readings of the second row by the group element `γ_{ξ}`, which has the value `1` at all
`u ≠ ξ`. After this change the two rows have the same values at all columns of an index different
from `ξ`. So we can identify them, if we take two copies of the columns of index `ξ`
(`P0083.Data.twinExt`).
-/

@[expose] public section

universe u

namespace P0083

open FirstOrder FirstOrder.Language Cardinal

variable {Λ : Type u} [HasKinds Λ]

namespace Data

variable {𝒟 : Data Λ} (T T' : 𝒟.Selector) (ξ : Λ)

/-- The extension of `𝒟` by one new row, which selects the marks in `T`. -/
abbrev rowExt : 𝒟.Ext where
  A := PEmpty
  kind := PEmpty.elim
  X := PUnit
  S := fun _ => T.1
  injOn := fun _ => T.2
  I := PEmpty
  mark := PEmpty.elim
  idx := PEmpty.elim
  D := PEmpty.elim
  exists_col := fun a => a.elim

/-- The columns of index `ξ` whose marks are in exactly one of the sets `T` and `T'`. -/
def Twin : Type u := {i : 𝒟.I // 𝒟.idx i = ξ ∧ ¬ (𝒟.mark i ∈ T.1 ↔ 𝒟.mark i ∈ T'.1)}

/-- The extension of `𝒟` by one new row, which selects the marks in `T`, and by a second copy of
every column of index `ξ` whose mark is in exactly one of the sets `T` and `T'`. The second copy
differs from the first one at the new row only. -/
abbrev twinExt : 𝒟.Ext where
  A := PEmpty
  kind := PEmpty.elim
  X := PUnit
  S := fun _ => T.1
  injOn := fun _ => T.2
  I := Twin T T' ξ
  mark := fun i => .inl (𝒟.mark i.1)
  idx := fun i => 𝒟.idx i.1
  D := fun i => (𝒟.D i.1).disjSum {PUnit.unit}
  exists_col := fun a => a.elim

/-- The embedding of the first structure: the columns go to the first copies. -/
def twinFst : Hom (rowExt T).toData (twinExt T T' ξ).toData :=
  Hom.ofPlain (.refl _) (.refl _) ⟨Sum.map id PEmpty.elim, by
      rintro (i | i) (i' | i') h
      · simpa using h
      · exact i'.elim
      · exact i.elim
      · exact i.elim⟩
    (fun _ => rfl) (by rintro (i | i); exacts [rfl, i.elim])
    (by rintro (i | i); exacts [rfl, i.elim]) (fun _ => by simp)
    (by rintro (i | i); exacts [by simp, i.elim])

theorem twinFst_isPlain : (twinFst T T' ξ).IsPlain := Hom.ofPlain_isPlain ..

open scoped Classical in
/-- The columns of index `ξ` whose marks are in exactly one of the sets go to their second copies.
-/
noncomputable def twinCol (i : 𝒟.I) : 𝒟.I ⊕ Twin T T' ξ :=
  if h : 𝒟.idx i = ξ ∧ ¬ (𝒟.mark i ∈ T.1 ↔ 𝒟.mark i ∈ T'.1) then .inr ⟨i, h⟩ else .inl i

variable {T T' ξ}

theorem twinCol_cases (i : 𝒟.I) :
    (∃ h : 𝒟.idx i = ξ ∧ ¬ (𝒟.mark i ∈ T.1 ↔ 𝒟.mark i ∈ T'.1),
      twinCol T T' ξ i = .inr ⟨i, h⟩) ∨
    (¬ (𝒟.idx i = ξ ∧ ¬ (𝒟.mark i ∈ T.1 ↔ 𝒟.mark i ∈ T'.1)) ∧ twinCol T T' ξ i = .inl i) := by
  by_cases h : 𝒟.idx i = ξ ∧ ¬ (𝒟.mark i ∈ T.1 ↔ 𝒟.mark i ∈ T'.1)
  · exact .inl ⟨h, dite_eq_left h⟩
  · exact .inr ⟨h, dite_eq_right h⟩

theorem twinCol_injective : Function.Injective (twinCol T T' ξ) := by
  intro i i' h
  rcases twinCol_cases (T := T) (T' := T') (ξ := ξ) i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases twinCol_cases (T := T) (T' := T') (ξ := ξ) i' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  rw [h2, h4] at h
  · exact congrArg Subtype.val (Sum.inr_injective h)
  · exact (Sum.inr_ne_inl h).elim
  · exact (Sum.inl_ne_inr h).elim
  · exact Sum.inl_injective h

variable (T T' ξ)

open scoped Classical in
/-- The embedding of the second structure: the columns of index `ξ` go to the second copies if there
are any, and the readings of the new row are changed. -/
noncomputable def twinSnd : Hom (rowExt T').toData (twinExt T T' ξ).toData where
  fA := .refl _
  fX := .refl _
  fI := ⟨Sum.elim (twinCol T T' ξ) PEmpty.elim, by
    rintro (i | i) (i' | i') h
    · exact congrArg _ (twinCol_injective h)
    · exact i'.elim
    · exact i.elim
    · exact i.elim⟩
  g := Sum.elim (fun _ _ => ∅) fun _ =>
    Sum.elim (fun a => if a ∈ T.1 ↔ a ∈ T'.1 then ∅ else {ξ}) PEmpty.elim
  kind_eq _ := rfl
  mark_eq := by
    rintro (i | i)
    · rcases twinCol_cases (T := T) (T' := T') (ξ := ξ) i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · change (twinExt T T' ξ).toData.mark (twinCol T T' ξ i) = .inl (𝒟.mark i)
        rw [h2]
        rfl
    · exact i.elim
  idx_eq := by
    rintro (i | i)
    · rcases twinCol_cases (T := T) (T' := T') (ξ := ξ) i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · change (twinExt T T' ξ).toData.idx (twinCol T T' ξ i) = 𝒟.idx i
        rw [h2]
        rfl
    · exact i.elim
  base_eq := by
    rintro (x | x) (i | i)
    · change Xor (Sum.inl (𝒟.mark i) ∈ Sum.inl '' 𝒟.S x) (Sum.inl x ∈ (𝒟.D i).map .inl) ↔
        Xor ((twinExt T T' ξ).toData.base (.inl x) (twinCol T T' ξ i)) (gam ∅ (𝒟.idx i))
      have h0 := not_gam_empty (𝒟.idx i)
      rcases twinCol_cases (T := T) (T' := T') (ξ := ξ) i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2]
        have h3 : (Sum.inl x : 𝒟.X ⊕ PUnit) ∈ (𝒟.D i).disjSum {PUnit.unit} ↔
            (Sum.inl x : 𝒟.X ⊕ PUnit) ∈ (𝒟.D i).map .inl := by simp
        change _ ↔ Xor (Xor (Sum.inl (𝒟.mark i) ∈ Sum.inl '' 𝒟.S x)
          (Sum.inl x ∈ (𝒟.D i).disjSum {PUnit.unit})) _
        rw [h3]
        simp only [Xor]
        tauto
      · rw [h2]
        change _ ↔ Xor (Xor (Sum.inl (𝒟.mark i) ∈ Sum.inl '' 𝒟.S x)
          (Sum.inl x ∈ (𝒟.D i).map .inl)) _
        grind
    · exact i.elim
    · have h4 : (Sum.inr x : 𝒟.X ⊕ PUnit) ∉ (𝒟.D i).map .inl := by simp
      have h5 (S : Set 𝒟.A) : (Sum.inl (𝒟.mark i) : 𝒟.A ⊕ PEmpty) ∈ Sum.inl '' S ↔ 𝒟.mark i ∈ S :=
        Sum.inl_injective.mem_set_image
      change Xor (Sum.inl (𝒟.mark i) ∈ Sum.inl '' T'.1) (Sum.inr x ∈ (𝒟.D i).map .inl) ↔
        Xor ((twinExt T T' ξ).toData.base (.inr x) (twinCol T T' ξ i))
          (gam (if 𝒟.mark i ∈ T.1 ↔ 𝒟.mark i ∈ T'.1 then ∅ else {ξ}) (𝒟.idx i))
      have h6 : gam (if 𝒟.mark i ∈ T.1 ↔ 𝒟.mark i ∈ T'.1 then ∅ else {ξ}) (𝒟.idx i) ↔
          ¬ (𝒟.mark i ∈ T.1 ↔ 𝒟.mark i ∈ T'.1) ∧ 𝒟.idx i ≠ ξ := by
        split
        · simp_all [not_gam_empty]
        · simp_all [gam_singleton]
      rw [h6, h5]
      rcases twinCol_cases (T := T) (T' := T') (ξ := ξ) i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2]
        have h3 : (Sum.inr x : 𝒟.X ⊕ PUnit) ∈ (𝒟.D i).disjSum {PUnit.unit} := by simp
        change _ ↔ Xor (Xor (Sum.inl (𝒟.mark i) ∈ Sum.inl '' T.1)
          (Sum.inr x ∈ (𝒟.D i).disjSum {PUnit.unit})) _
        rw [h5]
        grind
      · rw [h2]
        change _ ↔ Xor (Xor (Sum.inl (𝒟.mark i) ∈ Sum.inl '' T.1)
          (Sum.inr x ∈ (𝒟.D i).map .inl)) _
        rw [h5]
        grind
    · exact i.elim

variable [DecidableEq Λ]

/-- The two embeddings agree on all elements of `𝒟` that are not columns of index `ξ`. -/
theorem twin_agree (y : 𝒟.El) (hy : ¬ Is Λ (.col ξ) y) :
    (twinFst T T' ξ).toEmb ((rowExt T).inl.toEmb y) =
      (twinSnd T T' ξ).toEmb ((rowExt T').inl.toEmb y) := by
  rcases y with a | x | i | ⟨x, a, k⟩
  · rfl
  · rfl
  · rcases twinCol_cases (T := T) (T' := T') (ξ := ξ) i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hy (by simp [h1.1])).elim
    · exact congrArg El.col h2.symm
  · rw [(rowExt T).inl_isPlain.toEmb_rd, (rowExt T').inl_isPlain.toEmb_rd,
      (twinFst_isPlain T T' ξ).toEmb_rd]
    exact congrArg (El.rd (𝒟 := (twinExt T T' ξ).toData) (.inl x) (.inl a)) (symmDiff_bot k).symm

end Data

/-! ### Types of rows -/

section
variable [DecidableEq Λ]

omit [DecidableEq Λ] in
variable (Λ) in
/-- A set of marks that a row may select: it contains at most one mark of each kind. -/
def IsSelector {M : Type u} [(Lang Λ).Structure M] (S : Set M) : Prop :=
  (∀ a ∈ S, ∃ ν, Is Λ (.mark ν) a) ∧
    ∀ ν, ∀ a ∈ S, ∀ a' ∈ S, Is Λ (.mark ν) a → Is Λ (.mark ν) a' → a = a'

/-- Two rows with the same type over `M` select the same marks of `M`. -/
theorem sel_iff_of_sameType {M N₁ N₂ : Type u} [(Lang Λ).Structure M] [(Lang Λ).Structure N₁]
    [(Lang Λ).Structure N₂] {χ : Cardinal.{u}} [Infinite Λ] {f₁ : M ↪[Lang Λ] N₁}
    {f₂ : M ↪[Lang Λ] N₂} {x₁ : N₁} {x₂ : N₂} (h₁ : Is Λ .row x₁) (h₂ : Is Λ .row x₂)
    (h : (aec Λ).SameType χ f₁ x₁ f₂ x₂) {a : M} {ν : Kind Λ} (ha : Is Λ (.mark ν) a) :
    Sel f₁.toHom.range x₁ (f₁ a) ↔ Sel f₂.toHom.range x₂ (f₂ a) := by
  obtain ⟨W, g₁, g₂, hg₁, hg₂, hz, hc⟩ := h
  have hmap : f₁.toHom.range.map g₁.toHom = f₂.toHom.range.map g₂.toHom := by
    ext y
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨_, ⟨m, rfl⟩, (hz m).symm⟩
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨_, ⟨m, rfl⟩, hz m⟩
  rw [← sel_map_iff g₁ hg₁ h₁ ((is_map_iff f₁).2 ha),
    ← sel_map_iff g₂ hg₂ h₂ ((is_map_iff f₂).2 ha), hmap, hc, hz]

variable [Infinite Λ]

/-- **Different types with the same restrictions to small sets.** Let `S` and `S'` be different sets
of marks of `M` that a row may select. There are the type `p` of a row that selects the marks in `S`
and the type `p'` of a row that selects the marks in `S'`, such that `p ≠ p'` and `p ↾ Z = p' ↾ Z`
for all `Z ⊆ M` with `|Z| < |Λ|`. -/
theorem exists_types_ne (hΛ : #Λ ^ #(Kind Λ) = #Λ) (M : (aec Λ).Model #Λ) {S S' : Set M}
    (hS : IsSelector Λ S) (hS' : IsSelector Λ S') (hne : S ≠ S') :
    ∃ p p' : (aec Λ).PointedExt #Λ M,
      (Is Λ .row p.pt ∧ ∀ a ν, Is Λ (.mark ν) a → (Sel p.emb.toHom.range p.pt (p.emb a) ↔ a ∈ S)) ∧
      (Is Λ .row p'.pt ∧
        ∀ a ν, Is Λ (.mark ν) a → (Sel p'.emb.toHom.range p'.pt (p'.emb a) ↔ a ∈ S')) ∧
      (Quot.mk _ p : (aec Λ).GaloisType #Λ M) ≠ Quot.mk _ p' ∧
      ∀ Z : Set M, #Z < #Λ →
        AEC.GaloisType.restrict (Quot.mk _ p : (aec Λ).GaloisType #Λ M) Z =
          AEC.GaloisType.restrict (Quot.mk _ p' : (aec Λ).GaloisType #Λ M) Z := by
  obtain ⟨𝒟, -, ⟨ψ⟩⟩ := exists_data M.card_eq.le M.mem
  have h𝒟 : #𝒟.El ≤ #Λ := (mk_congr ψ.toEquiv).trans_le M.card_eq.le
  have hA := Data.card_A_le h𝒟
  have hX := Data.card_X_le h𝒟
  have hI := Data.card_I_le h𝒟
  have h1 : #PUnit.{u + 1} ≤ #Λ := by simpa using one_le_aleph0.trans (aleph0_le_mk Λ)
  have h0 : #PEmpty.{u + 1} ≤ #Λ := by simp
  -- the sets of marks of `𝒟` that correspond to `S` and `S'`
  let sel (S : Set M) (hS : IsSelector Λ S) : 𝒟.Selector := ⟨{a | ψ (.mark a) ∈ S}, by
    intro a ha a' ha' h
    have := hS.2 (𝒟.kind a) _ ha _ ha' ((is_map_iff ψ.toEmbedding).2 (by simp))
      ((is_map_iff ψ.toEmbedding).2 (by simp [h]))
    simpa using ψ.injective this⟩
  -- the extension by one row
  let N (T : 𝒟.Selector) : (aec Λ).Model #Λ :=
    { carrier := (Data.rowExt T).toData.El
      mem := Data.mem_El (card_sum_le hX h1)
      card_eq := (Data.card_El_le (card_sum_le hA h0) (card_sum_le hX h1)
        (card_sum_le hI h0)).antisymm (M.card_eq.symm.trans_le (mk_le_of_injective
          ((Data.rowExt T).inl.toEmb.comp ψ.symm.toEmbedding).injective)) }
  let p (T : 𝒟.Selector) : (aec Λ).PointedExt #Λ M :=
    { N := N T
      emb := (Data.rowExt T).inl.toEmb.comp ψ.symm.toEmbedding
      strong := strong_comp_equiv ((Data.rowExt T).inl_isPlain.strong (card_sum_le hX h1)) ψ.symm
      pt := (.row (.inr PUnit.unit) : (Data.rowExt T).toData.El) }
  have hrow (T) : Is Λ .row (p T).pt := (Data.El.is_row (𝒟 := (Data.rowExt T).toData) _ _).2 rfl
  have hp (S : Set M) (hS : IsSelector Λ S) (a : M) (ν) (ha : Is Λ (.mark ν) a) :
      Sel (p (sel S hS)).emb.toHom.range (p (sel S hS)).pt ((p (sel S hS)).emb a) ↔ a ∈ S := by
    obtain ⟨y, rfl⟩ := ψ.surjective a
    obtain ⟨b, rfl, -⟩ := Data.El.is_mark_iff.1 ((is_map_iff ψ.toEmbedding).1 ha)
    have e1 : (p (sel S hS)).emb (ψ (.mark b)) =
        (Data.El.mark (.inl b) : (Data.rowExt (sel S hS)).toData.El) :=
      congrArg (Data.rowExt (sel S hS)).inl.toEmb (ψ.symm_apply_apply _)
    have e2 : (p (sel S hS)).emb.toHom.range = (Data.rowExt (sel S hS)).inl.toEmb.toHom.range :=
      range_comp_equiv _ _
    rw [e1, e2]
    exact ((Data.rowExt (sel S hS)).inl.sel_iff (Data.rowExt (sel S hS)).inl_isPlain.mem_range
      (by simp) b).trans Sum.inl_injective.mem_set_image
  refine ⟨p (sel S hS), p (sel S' hS'), ⟨hrow _, hp S hS⟩, ⟨hrow _, hp S' hS'⟩, fun h => hne ?_,
    fun Z hZ => ?_⟩
  · -- the types are different, because the rows select different marks
    rw [AEC.galoisType_mk_eq_iff (amalgamation hΛ)] at h
    have key (a : M) (ν) (ha : Is Λ (.mark ν) a) : a ∈ S ↔ a ∈ S' :=
      (hp S hS a ν ha).symm.trans ((sel_iff_of_sameType (hrow _) (hrow _) h ha).trans
        (hp S' hS' a ν ha))
    ext a
    constructor
    · intro ha
      obtain ⟨ν, hν⟩ := hS.1 a ha
      exact (key a ν hν).1 ha
    · intro ha
      obtain ⟨ν, hν⟩ := hS'.1 a ha
      exact (key a ν hν).2 ha
  · -- some `ξ` is not the index of a column in `Z`
    obtain ⟨ξ, hξ⟩ : ∃ ξ : Λ, ∀ z ∈ Z, ¬ Is Λ (.col ξ) z := by
      by_contra! hcon
      choose g hg hg' using hcon
      refine hZ.not_ge (mk_le_of_injective (f := fun ξ => (⟨g ξ, hg ξ⟩ : Z)) fun ξ ξ' h => ?_)
      have h2 := hg' ξ'
      rw [← show g ξ = g ξ' from congrArg Subtype.val h] at h2
      simpa using M.mem.1.sort_unique (Substructure.mem_top _) (hg' ξ) h2
    have hQX : #(Data.twinExt (sel S hS) (sel S' hS') ξ).toData.X ≤ #Λ := card_sum_le hX h1
    have hQ : #(Data.twinExt (sel S hS) (sel S' hS') ξ).toData.El = #Λ :=
      (Data.card_El_le (card_sum_le hA h0) hQX
        (card_sum_le hI ((mk_subtype_le _).trans hI))).antisymm
        (M.card_eq.symm.trans_le (mk_le_of_injective
          ((Data.twinExt (sel S hS) (sel S' hS') ξ).inl.toEmb.comp ψ.symm.toEmbedding).injective))
    refine Quot.sound ⟨⟨_, Data.mem_El hQX, hQ⟩, (Data.twinFst (sel S hS) (sel S' hS') ξ).toEmb,
      (Data.twinSnd (sel S hS) (sel S' hS') ξ).toEmb, ?_, ?_, fun z => ?_, rfl⟩
    · exact (Data.twinFst_isPlain _ _ _).strong hQX
    · exact (Data.twinSnd _ _ _).strong hQX fun _ x _ => ⟨x, rfl⟩
    · exact Data.twin_agree _ _ _ (ψ.symm z) fun h => hξ z z.2
        ((is_map_iff ψ.symm.toEmbedding).1 h)

/-- **The class is not tame.** If there is at least one kind, then the class is not `θ`-tame for any
`θ < |Λ|`. -/
theorem not_isTame [Nonempty (Kind Λ)] (hΛ : #Λ ^ #(Kind Λ) = #Λ) {θ : Cardinal.{u}}
    (hθ : θ < #Λ) : ¬ (aec Λ).IsTame θ := by
  intro h
  obtain ⟨ν⟩ : Nonempty (Kind Λ) := inferInstance
  obtain ⟨ξ⟩ : Nonempty Λ := inferInstance
  -- a model with a mark `a`
  have h0 : #(Data.empty Λ).El ≤ #Λ := by simp
  let a : (modelV hΛ h0 : (aec Λ).Model #Λ) := Data.El.mark (.inr (ν, ξ))
  have ha : Is Λ (.mark ν) a := (Data.El.is_mark (𝒟 := (V (Data.empty Λ)).toData) _ _).2 rfl
  obtain ⟨p, p', -, -, hne, hr⟩ := exists_types_ne hΛ (modelV hΛ h0) (S := ∅) (S' := {a})
    ⟨fun _ h => h.elim, fun _ _ h => h.elim⟩
    ⟨fun _ h => ⟨ν, by rwa [h]⟩, fun _ _ h _ h' _ _ => h.trans h'.symm⟩
    (Set.singleton_nonempty a).ne_empty.symm
  exact hne (h _ (LS_aec_le (card_kind_lt hΛ).le) _ _ _ fun Z hZ => hr Z (hZ.trans_lt hθ))

end

end P0083
