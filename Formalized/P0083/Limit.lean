module

public import Formalized.P0083.Universal
public import Mathlib.Data.Finset.Preimage

/-!
# P0083: limit models

Let `μ` be the number of kinds. Suppose that `|Λ| ^ μ = |Λ|`, and let `K` be the class
`P0083.aec Λ`.

* `P0083.exists_limitModel`: for every limit ordinal `δ < |Λ|⁺` there is a `(|Λ|, δ)`-limit model
  in `K`.

We write down the data of a limit model. Every mark, row and column has a *stage* in a linear order
`T`. A row selects marks of smaller stages, and the mark and the support of a column have stages
that are at most the stage of the column (`P0083.staged`). The elements whose stage is in an initial
segment form a strong substructure (`P0083.stageSet`), and the elements of stage at most `s` are
universal over the elements of stage less than `s` (`P0083.universalOver_stageSet`). For the
ordinals less than `δ` as stages we get the chain.

That all limit models are isomorphic is proved in `Formalized.P0083.Full`.
-/

@[expose] public noncomputable section

universe u

namespace P0083

open FirstOrder FirstOrder.Language Cardinal
open scoped symmDiff

variable {Λ : Type u} [HasKinds Λ]

/-! ### Data with stages -/

section
variable (Λ) (T : Type u) [LinearOrder T]

/-- A row with a stage: it selects marks of smaller stages, at most one of each kind. A mark is a
triple `(s, ν, ξ)` that consists of its stage, its kind and the number of the copy. -/
structure StagedRow where
  /-- The stage of the row. -/
  stage : T
  /-- The marks that the row selects. -/
  sel : Set (T × Kind Λ × Λ)
  /-- The number of the copy. -/
  copy : Λ
  injOn : Set.InjOn (fun a : T × Kind Λ × Λ => a.2.1) sel
  lt_stage : ∀ a ∈ sel, a.1 < stage

/-- A column with a stage: the stages of its mark and of the rows in its support are not larger. -/
structure StagedCol where
  /-- The stage of the column. -/
  stage : T
  /-- The mark of the column. -/
  mark : T × Kind Λ × Λ
  /-- The index of the column. -/
  idx : Λ
  /-- The support of the column. -/
  supp : Finset (StagedRow Λ T)
  /-- The number of the copy. -/
  copy : Λ
  mark_le : mark.1 ≤ stage
  supp_le : ∀ x ∈ supp, x.stage ≤ stage

/-- The data in which every stage `s` in `T` brings `|Λ|` new marks of every kind, `|Λ|` new rows
for every set of old marks that a row may select, and `|Λ|` new columns for every mark, index and
support of stage at most `s`. -/
abbrev staged : Data Λ where
  A := T × Kind Λ × Λ
  kind := fun a => a.2.1
  X := StagedRow Λ T
  S := StagedRow.sel
  injOn := StagedRow.injOn
  I := StagedCol Λ T
  mark := StagedCol.mark
  idx := StagedCol.idx
  D := StagedCol.supp
  exists_col := fun a u => ⟨⟨a.1, a, u, ∅, u, le_rfl, by simp⟩, rfl, rfl⟩

variable {Λ T}

/-- The part of the staged data that is given by a set `U` of stages. -/
abbrev stagedSub (U : Set T) (hU : IsLowerSet U) : Data Λ where
  A := {a : T × Kind Λ × Λ // a.1 ∈ U}
  kind := fun a => a.1.2.1
  X := {x : StagedRow Λ T // x.stage ∈ U}
  S := fun x => Subtype.val ⁻¹' x.1.sel
  injOn := fun x a ha b hb h => Subtype.ext (x.1.injOn ha hb h)
  I := {i : StagedCol Λ T // i.stage ∈ U}
  mark := fun i => ⟨i.1.mark, hU i.1.mark_le i.2⟩
  idx := fun i => i.1.idx
  D := fun i => i.1.supp.preimage Subtype.val Subtype.val_injective.injOn
  exists_col := fun a u => ⟨⟨⟨a.1.1, a.1, u, ∅, u, le_rfl, by simp⟩, a.2⟩, rfl, rfl⟩

/-- The inclusion of a part of the staged data. -/
def stagedHom (U : Set T) (hU : IsLowerSet U) : Data.Hom (stagedSub (Λ := Λ) U hU) (staged Λ T) :=
  Data.Hom.ofPlain (.subtype _) (.subtype _) (.subtype _) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)
    (fun x => by
      ext a
      constructor
      · intro ha
        exact ⟨⟨a, hU (x.1.lt_stage a ha).le x.2⟩, ha, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact hb)
    (fun i => by
      ext x
      simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.subtype_apply]
      constructor
      · intro hx
        exact ⟨⟨x, hU (i.1.supp_le x hx) i.2⟩, hx, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact hb)

theorem stagedHom_isPlain (U : Set T) (hU : IsLowerSet U) :
    (stagedHom (Λ := Λ) U hU).IsPlain :=
  Data.Hom.ofPlain_isPlain ..

variable [DecidableEq Λ]

/-- The stage of an element of the staged structure. -/
def stageOf : (staged Λ T).El → T
  | .mark a => a.1
  | .row x => x.stage
  | .col i => i.stage
  | .rd x a _ => max x.stage a.1

/-- The substructure of all elements whose stage is in `U`. -/
def stageSet (U : Set T) (hU : IsLowerSet U) : (Lang Λ).Substructure (staged Λ T).El :=
  (stagedHom U hU).toEmb.toHom.range

theorem mem_stageSet {U : Set T} {hU : IsLowerSet U} {y : (staged Λ T).El} :
    y ∈ stageSet U hU ↔ stageOf y ∈ U := by
  constructor
  · rintro ⟨z, rfl⟩
    change stageOf ((stagedHom U hU).toEmb z) ∈ U
    cases z with
    | mark a => rw [Data.Hom.toEmb_mark]; exact a.2
    | row x => rw [Data.Hom.toEmb_row]; exact x.2
    | col i => rw [Data.Hom.toEmb_col]; exact i.2
    | rd x a k =>
      rw [Data.Hom.toEmb_rd]
      change max x.1.stage a.1.1 ∈ U
      rcases max_choice x.1.stage a.1.1 with h | h <;> rw [h]
      · exact x.2
      · exact a.2
  · intro hy
    cases y with
    | mark a => exact ⟨.mark ⟨a, hy⟩, Data.Hom.toEmb_mark _ _⟩
    | row x => exact ⟨.row ⟨x, hy⟩, Data.Hom.toEmb_row _ _⟩
    | col i => exact ⟨.col ⟨i, hy⟩, Data.Hom.toEmb_col _ _⟩
    | rd x a k =>
      refine ⟨.rd ⟨x, hU (le_max_left _ _) hy⟩ ⟨a, hU (le_max_right _ _) hy⟩ k, ?_⟩
      refine (Data.Hom.toEmb_rd _ _ _ _).trans ?_
      rw [(stagedHom_isPlain U hU).g_eq]
      simp [stagedHom, Data.Hom.ofPlain]

theorem stageSet_mono {U U' : Set T} {hU : IsLowerSet U} {hU' : IsLowerSet U'} (h : U ⊆ U') :
    stageSet (Λ := Λ) U hU ≤ stageSet U' hU' :=
  fun _ hy => mem_stageSet.2 (h (mem_stageSet.1 hy))

/-- Outside the elements of stage less than `s`, the elements of stage `s` have room for all
extensions of cardinality at most `|Λ|`. -/
def stagedRoom (s : T) :
    Data.Room (Data.Hom.id _) (stagedHom (Λ := Λ) (Set.Iio s) (IsLowerSet.Iio s)) where
  nA := ⟨fun p => (s, p), fun p q h => (Prod.ext_iff.1 h).2⟩
  nX := ⟨fun p => ⟨s, Subtype.val '' p.1.1, p.2, by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
      exact congrArg _ (p.1.2 ha hb h), by
      rintro _ ⟨a, -, rfl⟩
      exact a.2⟩, by
    rintro ⟨⟨S, hS⟩, ξ⟩ ⟨⟨S', hS'⟩, ξ'⟩ h
    simp only [StagedRow.mk.injEq, true_and] at h
    obtain ⟨h1, rfl⟩ := h
    obtain rfl : S = S' := Subtype.val_injective.image_injective h1
    rfl⟩
  kind_nA _ := rfl
  nA_notMem := by
    rintro p ⟨a, ha⟩
    have : a.1.1 = s := congrArg Prod.fst ha
    exact absurd a.2 (by simp [this])
  S_nX p := by
    simp only [Data.Hom.id_fA, Function.Embedding.refl_apply, Set.image_id']
    rfl
  nX_notMem := by
    rintro p ⟨x, hx⟩
    have : x.1.stage = s := congrArg StagedRow.stage hx
    exact absurd x.2 (by simp [this])
  newI := {i | i.stage = s}
  newI_notMem := by
    intro i hi
    have : i.1.stage = s := hi
    exact absurd i.2 (by simp [this])
  exists_nI := by
    intro a u D ha hD
    refine ⟨⟨fun ξ => ⟨s, a, u, D, ξ, ?_, ?_⟩, ?_⟩, fun ξ => ⟨rfl, rfl, rfl, rfl⟩⟩
    · rcases ha with ⟨b, rfl⟩ | ⟨p, rfl⟩
      · exact le_of_lt b.2
      · exact le_rfl
    · intro x hx
      rcases hD x hx with ⟨y, rfl⟩ | ⟨p, rfl⟩
      · exact le_of_lt y.2
      · exact le_rfl
    · intro ξ ξ' h
      exact congrArg StagedCol.copy h

/-! ### Cardinalities -/

section
variable [Infinite Λ] (hΛ : #Λ ^ #(Kind Λ) = #Λ) (hT : #T ≤ #Λ)
include hΛ hT

omit [DecidableEq Λ] in
theorem mk_stagedRow_le : #(StagedRow Λ T) ≤ #Λ := by
  have hA : #(staged Λ T).A ≤ #Λ := card_prod_le hT (card_kind_prod_le hΛ)
  let f : StagedRow Λ T → T × (staged Λ T).Selector × Λ :=
    fun x => (x.stage, ⟨x.sel, x.injOn⟩, x.copy)
  have hf : Function.Injective f := by
    rintro ⟨s, S, ξ, h1, h2⟩ ⟨s', S', ξ', h1', h2'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl, h, rfl⟩ := h
    rfl
  exact (mk_le_of_injective hf).trans
    (card_prod_le hT (card_prod_le (card_selector_le hΛ hA) le_rfl))

omit [DecidableEq Λ] in
theorem mk_stagedCol_le : #(StagedCol Λ T) ≤ #Λ := by
  let f : StagedCol Λ T → T × (T × Kind Λ × Λ) × Λ × Finset (StagedRow Λ T) × Λ :=
    fun i => (i.stage, i.mark, i.idx, i.supp, i.copy)
  have hf : Function.Injective f := by
    rintro ⟨s, a, w, D, ξ, h1, h2⟩ ⟨s', a', w', D', ξ', h1', h2'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  exact (mk_le_of_injective hf).trans (card_prod_le hT (card_prod_le
    (card_prod_le hT (card_kind_prod_le hΛ))
    (card_prod_le le_rfl (card_prod_le (card_finset_le (mk_stagedRow_le hΛ hT)) le_rfl))))

omit [DecidableEq Λ] in
theorem mk_staged_le : #(staged Λ T).El ≤ #Λ :=
  Data.card_El_le (card_prod_le hT (card_kind_prod_le hΛ)) (mk_stagedRow_le hΛ hT)
    (mk_stagedCol_le hΛ hT)

theorem mk_stageSet {U : Set T} {hU : IsLowerSet U} (h : U.Nonempty) :
    #(stageSet (Λ := Λ) U hU) = #Λ := by
  obtain ⟨s, hs⟩ := h
  refine le_antisymm ((mk_set_le _).trans (mk_staged_le hΛ hT)) ?_
  let f : Λ → stageSet (Λ := Λ) U hU := fun ξ =>
    ⟨.row ⟨s, ∅, ξ, Set.injOn_empty _, by simp⟩, mem_stageSet.2 hs⟩
  have hf : Function.Injective f := by
    intro ξ ξ' h
    simpa [f] using h
  exact mk_le_of_injective hf

/-- The elements whose stage is in an initial segment form a strong substructure. -/
theorem strong_stageSet (U : Set T) (hU : IsLowerSet U) : Strong (stageSet (Λ := Λ) U hU) :=
  (stagedHom_isPlain U hU).strong (mk_stagedRow_le hΛ hT)

/-- If there is a stage less than `s`, then the elements of stage at most `s` are universal over the
elements of stage less than `s`. -/
theorem universalOver_stageSet {s : T} (hs : (Set.Iio s).Nonempty) :
    (aec Λ).UniversalOver #Λ (stageSet (Set.Iio s) (IsLowerSet.Iio s))
      (stageSet (Set.Iic s) (IsLowerSet.Iic s)) := by
  have hle := stageSet_mono (Λ := Λ) (hU := IsLowerSet.Iio s) (hU' := IsLowerSet.Iic s)
    Set.Iio_subset_Iic_self
  refine ⟨hle, (aec Λ).coherence hle (strong_stageSet hΛ hT _ _) (strong_stageSet hΛ hT _ _),
    mk_stageSet hΛ hT hs, mk_stageSet hΛ hT ⟨s, le_rfl⟩, ?_⟩
  intro P f hf
  let k := stagedHom (Λ := Λ) (Set.Iio s) (IsLowerSet.Iio s)
  have hk : (aec Λ).IsStrong k.toEmb := strong_stageSet hΛ hT _ _
  let e := k.toEmb.equivRange
  let j := f.comp e.toEmbedding
  have hj : (aec Λ).IsStrong j := hf.comp (AEC.isStrong_equiv e hk.mem_left)
  obtain ⟨E, φ, hφ⟩ := exists_ext P.card_eq.le j hj
  have hE : #E.toData.El ≤ #Λ := (mk_congr φ.toEquiv).trans_le P.card_eq.le
  obtain ⟨F, hF, hF1, hFA, hFX, hFI⟩ :=
    (stagedRoom s).exists_hom Data.Hom.id_isPlain (stagedHom_isPlain _ _) E hE
  have hF' : (aec Λ).IsStrong F.toEmb := hF.strong (mk_stagedRow_le hΛ hT)
  let G := F.toEmb.comp φ.symm.toEmbedding
  have hG : (aec Λ).IsStrong G := hF'.comp (AEC.isStrong_equiv φ.symm P.mem)
  have hA : ∀ a, (F.fA a).1 ≤ s := by
    rintro (a | a)
    · have h := hF1 (.mark a)
      simp only [Data.Hom.toEmb_mark] at h
      have h' : F.fA (.inl a) = a.1 := Data.El.mark.inj h
      rw [h']
      exact le_of_lt a.2
    · obtain ⟨p, hp⟩ := hFA a
      rw [hp]
      exact le_rfl
  have hX : ∀ x, (F.fX x).stage ≤ s := by
    rintro (x | x)
    · have h := hF1 (.row x)
      simp only [Data.Hom.toEmb_row] at h
      have h' : F.fX (.inl x) = x.1 := Data.El.row.inj h
      rw [h']
      exact le_of_lt x.2
    · obtain ⟨ξ, hξ⟩ := hFX x
      rw [hξ]
      exact le_rfl
  have hI : ∀ i, (F.fI i).stage ≤ s := by
    rintro (i | i)
    · have h := hF1 (.col i)
      simp only [Data.Hom.toEmb_col] at h
      have h' : F.fI (.inl i) = i.1 := Data.El.col.inj h
      rw [h']
      exact le_of_lt i.2
    · exact le_of_eq (hFI i)
  have hGmem : ∀ p, G p ∈ stageSet (Λ := Λ) (Set.Iic s) (IsLowerSet.Iic s) := by
    intro p
    refine mem_stageSet.2 ?_
    change stageOf (F.toEmb (φ.symm p)) ≤ s
    cases φ.symm p with
    | mark a => rw [Data.Hom.toEmb_mark]; exact hA a
    | row x => rw [Data.Hom.toEmb_row]; exact hX x
    | col i => rw [Data.Hom.toEmb_col]; exact hI i
    | rd x a g => rw [Data.Hom.toEmb_rd]; exact max_le (hX x) (hA a)
  refine ⟨G.codRestrict _ hGmem, hG.codRestrict (strong_stageSet hΛ hT _ _) hGmem, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective y
  have h1 : f (e z) = φ (E.inl.toEmb z) := (hφ z).symm
  have h2 : G (f (e z)) = k.toEmb z := by
    change F.toEmb (φ.symm (f (e z))) = _
    rw [h1, φ.symm_apply_apply, hF1, Data.Hom.toEmb_id]
  exact h2

end

end

/-! ### The chain of stages -/

section
variable (Λ) [DecidableEq Λ]

/-- The elements of stage less than `1 + α`, where the stages are the ordinals less than `η`.
(With `1 + α` instead of `α` the first member of the chain is not empty.) -/
def stages (η α : Ordinal.{u}) : (Lang Λ).Substructure (staged Λ η.ToType).El :=
  stageSet {s | (s.toOrd : Ordinal) < 1 + α} fun s t (hts : t ≤ s) hs =>
    lt_of_le_of_lt (show (t.toOrd : Ordinal) ≤ s.toOrd from
      Ordinal.ToType.mk.symm.monotone hts) hs

variable {Λ} {η α β γ : Ordinal.{u}}

theorem mem_stages {y : (staged Λ η.ToType).El} :
    y ∈ stages Λ η α ↔ ((stageOf y).toOrd : Ordinal) < 1 + α := mem_stageSet

theorem stages_mono (h : α ≤ β) : stages Λ η α ≤ stages Λ η β := fun _ hy =>
  mem_stages.2 ((mem_stages.1 hy).trans_le (add_le_add_right h 1))

theorem stages_eq_top (h : η ≤ 1 + α) : stages Λ η α = ⊤ :=
  top_le_iff.1 fun y _ => mem_stages.2 ((stageOf y).toOrd.2.trans_le h)

theorem one_add_pos (α : Ordinal.{u}) : 0 < 1 + α := zero_lt_one.trans_le (by simp)

/-- The chain of the elements of stage less than `1 + α` is continuous. -/
theorem isContinuousChain_stages : AEC.IsContinuousChain γ (stages Λ η) := by
  intro β _ hβ
  ext y
  rw [AEC.mem_iSup_Iio hβ.ne_bot fun _ _ h _ => stages_mono h, mem_stages,
    Ordinal.lt_add_iff_of_isSuccLimit hβ]
  simp only [mem_stages]

theorem stages_eq_stageSet (h : β < η) (hβ : 1 + α = β) : stages Λ η α =
    stageSet (Set.Iio (Ordinal.ToType.mk ⟨β, h⟩)) (IsLowerSet.Iio _) := by
  ext y
  have hs : ((Ordinal.ToType.mk ⟨β, h⟩ : η.ToType).toOrd : Ordinal) = β := by simp
  rw [mem_stages, mem_stageSet, Set.mem_Iio, hβ]
  exact (iff_of_eq (congrArg _ hs.symm)).trans Ordinal.ToType.mk.symm.lt_iff_lt

/-- The chain of the elements of stage less than `1 + α` is a universal chain. -/
theorem isUniversalChain_stages [Infinite Λ] (hΛ : #Λ ^ #(Kind Λ) = #Λ) (h0 : η ≠ 0)
    (hη : η.card ≤ #Λ) (h : ∀ α, α + 1 < γ → 1 + α < η) :
    (aec Λ).IsUniversalChain #Λ γ (stages Λ η) where
  strong α _ := strong_stageSet hΛ (by simpa using hη) _ _
  card_eq α _ := mk_stageSet hΛ (by simpa using hη)
    ⟨Ordinal.ToType.mk ⟨0, pos_iff_ne_zero.2 h0⟩, by simp [one_add_pos α]⟩
  mono α β hαβ _ := stages_mono hαβ
  universal α hα := by
    have h1 := h α hα
    let s : η.ToType := Ordinal.ToType.mk ⟨1 + α, h1⟩
    have hs : (s.toOrd : Ordinal) = 1 + α := by simp [s]
    have key := universalOver_stageSet hΛ (T := η.ToType) (s := s) (by simpa using hη)
      ⟨Ordinal.ToType.mk ⟨0, pos_iff_ne_zero.2 h0⟩, by simp [s, one_add_pos α]⟩
    have e1 : stages Λ η α = stageSet (Set.Iio s) (IsLowerSet.Iio s) := stages_eq_stageSet h1 rfl
    have e2 : stages Λ η (α + 1) = stageSet (Set.Iic s) (IsLowerSet.Iic s) := by
      ext y
      rw [mem_stages, mem_stageSet, Set.mem_Iic, ← add_assoc, ← hs, ← Order.succ_eq_add_one,
        Order.lt_succ_iff]
      exact Ordinal.ToType.mk.symm.le_iff_le
    rw [e1, e2]
    exact key

/-- **Existence of limit models.** For every limit ordinal `δ < |Λ|⁺` there is a `(|Λ|, δ)`-limit
model. -/
theorem exists_limitModel [Infinite Λ] (hΛ : #Λ ^ #(Kind Λ) = #Λ) {δ : Ordinal.{u}}
    (hδ : Order.IsSuccLimit δ) (hδ' : δ < (Order.succ #Λ).ord) :
    ∃ (N : Type u) (_ : (Lang Λ).Structure N), (aec Λ).IsLimitModel #Λ δ N := by
  refine ⟨(staged Λ δ.ToType).El, inferInstance, stages Λ δ, ?_, isContinuousChain_stages, ?_⟩
  · refine isUniversalChain_stages hΛ hδ.ne_bot
      (Order.lt_succ_iff.1 (Cardinal.lt_ord.1 hδ')) fun α hα => ?_
    have hα' : α < δ := by simpa using hα
    calc 1 + α < 1 + δ := by gcongr
      _ = δ := Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hδ)
  · exact stages_eq_top (by rw [Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hδ)])

end

end P0083
