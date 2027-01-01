module

public import Formalized.P0083.Class
public import Formalized.P0083.Represent

/-!
# P0083: the universal extension

Let `μ` be the number of kinds, and suppose that `|Λ| ^ μ = |Λ|`. For data `𝒟` of cardinality at
most `|Λ|` we define an extension `V 𝒟` of cardinality `|Λ|` that adds `|Λ|` new marks of every
kind, `|Λ|` new rows for every set of marks of `𝒟` that a row may select, and `|Λ|` new columns for
every mark, every index and every finite support.

The main lemma `P0083.exists_into_V` says that every strong extension of `𝒟.El` of cardinality at
most `|Λ|` embeds into `V 𝒟` over `𝒟`. More generally, for a plain morphism `m : 𝒟 → ℳ` it embeds
into `V ℳ` over `𝒟` in such a way that the new elements stay outside `ℳ` and the new rows select no
further marks of `ℳ`. It follows that the class has amalgamation, joint embedding and no maximal
models in `|Λ|`, and that it is stable in `|Λ|`.

Conversely, if a substructure `T` of cardinality `|Λ|` is universal over a substructure `S`, then
`T` contains a copy of `V 𝒟` over `S`, where `𝒟` are data for `S` (`P0083.exists_V_into`).
-/

@[expose] public section

universe u

namespace P0083

open FirstOrder FirstOrder.Language Cardinal

/-! ### Cardinalities -/

section Card

variable {Λ : Type u} [HasKinds Λ] [Infinite Λ]

omit [Infinite Λ] in
theorem Data.card_A_le {𝒟 : Data Λ} (h : #𝒟.El ≤ #Λ) : #𝒟.A ≤ #Λ :=
  (mk_le_of_injective (f := Data.El.mark) fun a a' h => by simpa using h).trans h

omit [Infinite Λ] in
theorem Data.card_X_le {𝒟 : Data Λ} (h : #𝒟.El ≤ #Λ) : #𝒟.X ≤ #Λ :=
  (mk_le_of_injective (f := Data.El.row) fun a a' h => by simpa using h).trans h

omit [Infinite Λ] in
theorem Data.card_I_le {𝒟 : Data Λ} (h : #𝒟.El ≤ #Λ) : #𝒟.I ≤ #Λ :=
  (mk_le_of_injective (f := Data.El.col) fun a a' h => by simpa using h).trans h

omit [HasKinds Λ] in
theorem card_sum_le {α β : Type u} (hα : #α ≤ #Λ) (hβ : #β ≤ #Λ) : #(α ⊕ β) ≤ #Λ := by
  rw [mk_sum, lift_id, lift_id]
  exact add_le_of_le (aleph0_le_mk Λ) hα hβ

omit [HasKinds Λ] in
theorem card_prod_le {α β : Type u} (hα : #α ≤ #Λ) (hβ : #β ≤ #Λ) : #(α × β) ≤ #Λ := by
  rw [mk_prod, lift_id, lift_id]
  exact mul_le_of_le (aleph0_le_mk Λ) hα hβ

/-- If `|Λ| ^ μ = |Λ|`, where `μ` is the number of kinds, then `μ < |Λ|`. -/
theorem card_kind_lt (hΛ : #Λ ^ #(Kind Λ) = #Λ) : #(Kind Λ) < #Λ :=
  (cantor _).trans_le ((power_le_power_right
    ((natCast_lt_aleph0 (n := 2)).le.trans (aleph0_le_mk Λ))).trans hΛ.le)

theorem card_kind_prod_le (hΛ : #Λ ^ #(Kind Λ) = #Λ) : #(Kind Λ × Λ) ≤ #Λ :=
  card_prod_le (card_kind_lt hΛ).le le_rfl

omit [HasKinds Λ] in
theorem card_finset_le {α : Type u} (hα : #α ≤ #Λ) : #(Finset α) ≤ #Λ := by
  obtain ⟨f⟩ : Nonempty (α ↪ Λ) := hα
  exact (mk_le_of_injective (Finset.map_injective f)).trans (mk_finset_of_infinite Λ).le

/-- The structure given by data has at most `|Λ|` elements, if there are at most `|Λ|` marks, rows
and columns. -/
theorem Data.card_El_le {𝒟 : Data Λ} (hA : #𝒟.A ≤ #Λ) (hX : #𝒟.X ≤ #Λ) (hI : #𝒟.I ≤ #Λ) :
    #𝒟.El ≤ #Λ := by
  let f : 𝒟.El → 𝒟.A ⊕ 𝒟.X ⊕ 𝒟.I ⊕ 𝒟.X × 𝒟.A × Finset Λ
    | .mark a => .inl a
    | .row x => .inr (.inl x)
    | .col i => .inr (.inr (.inl i))
    | .rd x a g => .inr (.inr (.inr (x, a, g)))
  have hf : Function.Injective f := by
    rintro (a | x | i | ⟨x, a, g⟩) (a' | x' | i' | ⟨x', a', g'⟩) h <;> simp_all [f]
  exact (mk_le_of_injective hf).trans (card_sum_le hA (card_sum_le hX (card_sum_le hI
    (card_prod_le hX (card_prod_le hA (card_finset_le le_rfl))))))

/-- If there are at most `|Λ|` marks, then there are at most `|Λ|` sets of marks that a row may
select. Such a set contains at most one mark of each kind, so it is given by a family of marks that
is indexed by the kinds. This is where `|Λ| ^ μ = |Λ|` is used. -/
theorem card_selector_le (hΛ : #Λ ^ #(Kind Λ) = #Λ) {𝒟 : Data Λ} (h : #𝒟.A ≤ #Λ) :
    #𝒟.Selector ≤ #Λ := by
  classical
  let f : 𝒟.Selector → Kind Λ → Option 𝒟.A := fun S ν =>
    if h : ∃ a ∈ S.1, 𝒟.kind a = ν then some h.choose else none
  have key : ∀ (S : 𝒟.Selector) (a : 𝒟.A), a ∈ S.1 ↔ f S (𝒟.kind a) = some a := by
    intro S a
    constructor
    · intro ha
      have h : ∃ b ∈ S.1, 𝒟.kind b = 𝒟.kind a := ⟨a, ha, rfl⟩
      simp only [f, dite_eq_left h]
      exact congrArg some (S.2 h.choose_spec.1 ha h.choose_spec.2)
    · intro h
      by_cases h' : ∃ b ∈ S.1, 𝒟.kind b = 𝒟.kind a
      · simp only [f, dite_eq_left h'] at h
        exact Option.some.inj h ▸ h'.choose_spec.1
      · simp [f, dite_eq_right h'] at h
  have hf : Function.Injective f := by
    intro S S' h
    refine Subtype.ext (Set.ext fun a => ?_)
    rw [key, key, h]
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_option]
  refine le_trans (power_le_power_right ?_) hΛ.le
  exact add_le_of_le (aleph0_le_mk Λ) h (one_le_aleph0.trans (aleph0_le_mk Λ))

end Card

/-! ### The universal extension -/

variable {Λ : Type u} [HasKinds Λ]

/-- The universal extension of `𝒟`: `|Λ|` new marks of every kind, `|Λ|` new rows for every set of
marks that a row may select, and `|Λ|` new columns for every mark, index and support. -/
abbrev V (𝒟 : Data Λ) : 𝒟.Ext where
  A := Kind Λ × Λ
  kind := Prod.fst
  X := 𝒟.Selector × Λ
  S := fun x => x.1.1
  injOn := fun x => x.1.2
  I := (𝒟.A ⊕ Kind Λ × Λ) × Λ × Finset (𝒟.X ⊕ 𝒟.Selector × Λ) × Λ
  mark := fun i => i.1
  idx := fun i => i.2.1
  D := fun i => i.2.2.1
  exists_col := fun a u => ⟨(.inr a, u, ∅, u), rfl, rfl⟩

/-- For a morphism `m : 𝒟 → ℳ`, the new elements of `V ℳ` give enough room for all extensions of `𝒟`
by at most `|Λ|` elements. -/
def V.room {𝒟 ℳ : Data Λ} (m : Data.Hom 𝒟 ℳ) : Data.Room m (V ℳ).inl where
  nA := .inr
  nX := ⟨fun p => .inr (⟨m.fA '' p.1.1, by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ h
      rw [m.kind_eq, m.kind_eq] at h
      rw [p.1.2 ha ha' h]⟩, p.2), by
    rintro ⟨S, ξ⟩ ⟨S', ξ'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr_injective h)
    have h3 : S = S' := Subtype.ext (m.fA.injective.image_injective (congrArg Subtype.val h1))
    rw [h3, show ξ = ξ' from h2]⟩
  kind_nA _ := rfl
  nA_notMem p := by simp
  S_nX _ := rfl
  nX_notMem p := by simp
  newI := Set.range .inr
  newI_notMem i := by simp
  exists_nI a u D _ _ := ⟨⟨fun ξ => .inr (a, u, D, ξ), fun ξ ξ' h => by simpa using h⟩,
    fun ξ => ⟨rfl, rfl, rfl, ⟨_, rfl⟩⟩⟩

variable [Infinite Λ]

theorem card_V_X_le (hΛ : #Λ ^ #(Kind Λ) = #Λ) {𝒟 : Data Λ} (h : #𝒟.El ≤ #Λ) :
    #(V 𝒟).toData.X ≤ #Λ :=
  card_sum_le (Data.card_X_le h) (card_prod_le (card_selector_le hΛ (Data.card_A_le h)) le_rfl)

/-- The universal extension has cardinality `|Λ|`. -/
theorem card_V (hΛ : #Λ ^ #(Kind Λ) = #Λ) {𝒟 : Data Λ} (h : #𝒟.El ≤ #Λ) :
    #(V 𝒟).toData.El = #Λ := by
  refine le_antisymm (Data.card_El_le ?_ (card_V_X_le hΛ h) ?_) ?_
  · exact card_sum_le (Data.card_A_le h) (card_kind_prod_le hΛ)
  · exact card_sum_le (Data.card_I_le h) (card_prod_le (card_sum_le (Data.card_A_le h)
      (card_kind_prod_le hΛ)) (card_prod_le le_rfl (card_prod_le (card_finset_le (card_V_X_le hΛ h))
      le_rfl)))
  · let s₀ : 𝒟.Selector := ⟨∅, Set.injOn_empty _⟩
    exact mk_le_of_injective (f := fun ξ : Λ => (.row (.inr (s₀, ξ)) : (V 𝒟).toData.El))
      fun ξ ξ' h => by simpa using h

variable [DecidableEq Λ]

/-- The universal extension belongs to the class. -/
theorem mem_V (hΛ : #Λ ^ #(Kind Λ) = #Λ) {𝒟 : Data Λ} (h : #𝒟.El ≤ #Λ) :
    Mem Λ (V 𝒟).toData.El :=
  Data.mem_El (card_V_X_le hΛ h)

omit [Infinite Λ] [DecidableEq Λ] in
/-- The range of an embedding does not change if an isomorphism is applied first. -/
theorem range_comp_equiv {M N P : Type u} [(Lang Λ).Structure M] [(Lang Λ).Structure N]
    [(Lang Λ).Structure P] (f : N ↪[Lang Λ] P) (e : M ≃[Lang Λ] N) :
    (f.comp e.toEmbedding).toHom.range = f.toHom.range := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e x, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨e.symm y, congrArg f (e.apply_symm_apply y)⟩

/-- **Main lemma.** Let `P` be a strong extension of `𝒟.El` of cardinality at most `|Λ|`, and let
`m : 𝒟 → ℳ` be a plain morphism. Then `P` has a strong embedding into `V ℳ` over `𝒟`, such that its
elements outside `𝒟` go outside `ℳ`, and its new rows select no mark of `ℳ` that does not come from
`𝒟`. -/
theorem exists_into_V (hΛ : #Λ ^ #(Kind Λ) = #Λ) {𝒟 ℳ : Data Λ} (hℳ : #ℳ.El ≤ #Λ)
    (m : Data.Hom 𝒟 ℳ) (hm : m.IsPlain) {P : Type u} [(Lang Λ).Structure P] (hP : #P ≤ #Λ)
    (j : 𝒟.El ↪[Lang Λ] P) (hj : Strong j.toHom.range) :
    ∃ f : P ↪[Lang Λ] (V ℳ).toData.El, Strong f.toHom.range ∧
      (∀ y, f (j y) = (V ℳ).inl.toEmb (m.toEmb y)) ∧
      (∀ p, f p ∈ (V ℳ).inl.toEmb.toHom.range → p ∈ j.toHom.range) ∧
      (∀ x ∉ j.toHom.range, Is Λ .row x → ∀ a,
        Sel (V ℳ).inl.toEmb.toHom.range (f x) (Data.El.mark (.inl a)) →
        ∃ a₀ : 𝒟.A, m.fA a₀ = a ∧ Sel j.toHom.range x (j (Data.El.mark a₀))) := by
  obtain ⟨E, φ, hφ⟩ := exists_ext hP j hj
  obtain ⟨F, hF, hF1, hFA, hFX, hFI⟩ := (V.room m).exists_hom hm (V ℳ).inl_isPlain E
    ((mk_congr φ.toEquiv).trans_le hP)
  have hjE : ∀ y, y ∈ E.inl.toEmb.toHom.range → φ y ∈ j.toHom.range := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y, (hφ y).symm⟩
  refine ⟨F.toEmb.comp φ.symm.toEmbedding, ?_, fun y => ?_, fun p hp => ?_, fun x hx hxr a ha => ?_⟩
  · rw [range_comp_equiv]
    exact hF.strong (card_V_X_le hΛ hℳ)
  · rw [← hφ, ← hF1]
    exact congrArg F.toEmb (φ.symm_apply_apply _)
  · obtain ⟨y, rfl⟩ := φ.surjective p
    refine hjE y ?_
    replace hp : F.toEmb y ∈ (V ℳ).inl.toEmb.toHom.range := by
      have h : F.toEmb (φ.symm (φ y)) ∈ (V ℳ).inl.toEmb.toHom.range := hp
      rwa [φ.symm_apply_apply] at h
    have hA : ∀ a, F.fA a ∈ Set.range (V ℳ).inl.fA → a ∈ Set.range E.inl.fA := by
      rintro (a | a) h
      · exact ⟨a, rfl⟩
      · obtain ⟨p, hp⟩ := hFA a
        exact ((V.room m).nA_notMem p (hp ▸ h)).elim
    have hX : ∀ x, F.fX x ∈ Set.range (V ℳ).inl.fX → x ∈ Set.range E.inl.fX := by
      rintro (x | x) h
      · exact ⟨x, rfl⟩
      · obtain ⟨p, hp⟩ := hFX x
        exact ((V.room m).nX_notMem _ (hp ▸ h)).elim
    rcases y with a | x | (i | i) | ⟨x, a, g⟩
    · exact E.inl.mark_mem_range.2 (hA a ((V ℳ).inl.mark_mem_range.1 hp))
    · exact E.inl.row_mem_range.2 (hX x ((V ℳ).inl.row_mem_range.1 hp))
    · exact E.inl.col_mem_range.2 ⟨i, rfl⟩
    · obtain ⟨i', hi'⟩ := (V ℳ).inl.col_mem_range.1 hp
      exact ((V.room m).newI_notMem i' (hi' ▸ hFI i)).elim
    · obtain ⟨h1, h2⟩ := (V ℳ).inl.rd_mem_range.1 hp
      exact E.inl.rd_mem_range.2 ⟨hX x h1, hA a h2⟩
  · obtain ⟨y, rfl⟩ := φ.surjective x
    obtain ⟨x, rfl⟩ := Data.El.is_row_iff.1 ((is_map_iff φ.toEmbedding).1 hxr)
    rcases x with x | x
    · exact (hx (hjE _ ⟨.row x, rfl⟩)).elim
    · obtain ⟨ξ, hξ⟩ := hFX x
      replace ha : Sel (V ℳ).inl.toEmb.toHom.range (Data.El.row (F.fX (.inr x)))
          (Data.El.mark ((V ℳ).inl.fA a)) := by
        have h : Sel (V ℳ).inl.toEmb.toHom.range (F.toEmb (φ.symm (φ (Data.El.row (.inr x)))))
          (Data.El.mark (.inl a)) := ha
        rwa [φ.symm_apply_apply] at h
      have hn : F.fX (.inr x) ∉ Set.range (V ℳ).inl.fX := hξ ▸ (V.room m).nX_notMem _
      have h1 := ((V ℳ).inl.sel_iff (V ℳ).inl_isPlain.mem_range hn a).1 ha
      rw [hξ, (V.room m).S_nX] at h1
      obtain ⟨_, ⟨a₀, ha₀, rfl⟩, h2⟩ := h1
      refine ⟨a₀, (V ℳ).inl.fA.injective h2, ?_⟩
      have h3 : Sel E.inl.toEmb.toHom.range (Data.El.row (.inr x)) (Data.El.mark (E.inl.fA a₀)) :=
        (E.inl.sel_iff E.inl_isPlain.mem_range (by simp) a₀).2 ⟨a₀, ha₀, rfl⟩
      have hφs : Strong φ.toEmbedding.toHom.range :=
        AEC.isStrong_equiv (K := aec Λ) φ ((mem_iff_of_equiv φ).1 hj.mem)
      have h4 : E.inl.toEmb.toHom.range.map φ.toEmbedding.toHom = j.toHom.range := by
        ext p
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hjE y hy
        · rintro ⟨y, rfl⟩
          exact ⟨_, ⟨y, rfl⟩, hφ y⟩
      have h5 := (sel_map_iff φ.toEmbedding hφs (by simp) (ν := 𝒟.kind a₀) (by simp)).2 h3
      rw [h4] at h5
      exact (hφ (.mark a₀)) ▸ h5

/-! ### Amalgamation, joint embedding, no maximal models, stability -/

/-- The model `V 𝒟`, as a model of cardinality `|Λ|`. -/
def modelV (hΛ : #Λ ^ #(Kind Λ) = #Λ) {𝒟 : Data Λ} (h : #𝒟.El ≤ #Λ) :
    (aec Λ).Model #Λ where
  carrier := (V 𝒟).toData.El
  mem := mem_V hΛ h
  card_eq := card_V hΛ h

/-- The inclusion of `𝒟` in `V 𝒟` is strong. -/
theorem strong_inl_V (hΛ : #Λ ^ #(Kind Λ) = #Λ) {𝒟 : Data Λ} (h : #𝒟.El ≤ #Λ) :
    Strong (V 𝒟).inl.toEmb.toHom.range :=
  (V 𝒟).inl_isPlain.strong (card_V_X_le hΛ h)

omit [Infinite Λ] in
/-- A strong embedding stays strong if an isomorphism is applied first. -/
theorem strong_comp_equiv {M N P : Type u} [(Lang Λ).Structure M] [(Lang Λ).Structure N]
    [(Lang Λ).Structure P] {f : N ↪[Lang Λ] P} (hf : Strong f.toHom.range) (e : M ≃[Lang Λ] N) :
    Strong (f.comp e.toEmbedding).toHom.range := by
  rwa [range_comp_equiv]

/-- The class has a model of cardinality `|Λ|`. -/
theorem nonempty_model (hΛ : #Λ ^ #(Kind Λ) = #Λ) : Nonempty ((aec Λ).Model #Λ) :=
  ⟨modelV hΛ (𝒟 := Data.empty Λ) (by simp)⟩

/-- The class has amalgamation in `|Λ|`: for data `𝒟` of the common strong substructure, both models
embed into `V 𝒟` over `𝒟`. -/
theorem amalgamation (hΛ : #Λ ^ #(Kind Λ) = #Λ) : (aec Λ).Amalgamation #Λ := by
  intro M N₁ N₂ f₁ f₂ hf₁ hf₂
  obtain ⟨𝒟, -, ⟨ψ⟩⟩ := exists_data M.card_eq.le M.mem
  have h𝒟 : #𝒟.El ≤ #Λ := (mk_congr ψ.toEquiv).trans_le M.card_eq.le
  obtain ⟨g₁, hg₁, h₁, -⟩ := exists_into_V hΛ h𝒟 (.id 𝒟) Data.Hom.id_isPlain N₁.card_eq.le
    (f₁.comp ψ.toEmbedding) (strong_comp_equiv hf₁ ψ)
  obtain ⟨g₂, hg₂, h₂, -⟩ := exists_into_V hΛ h𝒟 (.id 𝒟) Data.Hom.id_isPlain N₂.card_eq.le
    (f₂.comp ψ.toEmbedding) (strong_comp_equiv hf₂ ψ)
  refine ⟨modelV hΛ h𝒟, g₁, g₂, hg₁, hg₂, fun m => ?_⟩
  obtain ⟨y, rfl⟩ := ψ.surjective m
  exact (h₁ y).trans (h₂ y).symm

/-- The class has joint embedding in `|Λ|`: all models embed into the universal extension of the
empty data. -/
theorem jointEmbedding (hΛ : #Λ ^ #(Kind Λ) = #Λ) : (aec Λ).JointEmbedding #Λ := by
  intro N₁ N₂
  have h0 : #(Data.empty Λ).El ≤ #Λ := by simp
  obtain ⟨g₁, hg₁, -⟩ := exists_into_V hΛ h0 (.id _) Data.Hom.id_isPlain N₁.card_eq.le
    (Data.emptyEmb Λ N₁) (Data.strong_emptyEmb N₁.mem)
  obtain ⟨g₂, hg₂, -⟩ := exists_into_V hΛ h0 (.id _) Data.Hom.id_isPlain N₂.card_eq.le
    (Data.emptyEmb Λ N₂) (Data.strong_emptyEmb N₂.mem)
  exact ⟨modelV hΛ h0, g₁, g₂, hg₁, hg₂⟩

/-- The class has no maximal models in `|Λ|`: the universal extension has new rows. -/
theorem noMaximalModels (hΛ : #Λ ^ #(Kind Λ) = #Λ) : (aec Λ).NoMaximalModels #Λ := by
  intro M
  obtain ⟨𝒟, -, ⟨ψ⟩⟩ := exists_data M.card_eq.le M.mem
  have h𝒟 : #𝒟.El ≤ #Λ := (mk_congr ψ.toEquiv).trans_le M.card_eq.le
  refine ⟨modelV hΛ h𝒟, (V 𝒟).inl.toEmb.comp ψ.symm.toEmbedding,
    strong_comp_equiv (strong_inl_V hΛ h𝒟) ψ.symm, fun h => ?_⟩
  obtain ⟨ξ⟩ : Nonempty Λ := inferInstance
  let s₀ : 𝒟.Selector := ⟨∅, Set.injOn_empty _⟩
  obtain ⟨m, hm⟩ := h (Data.El.row (.inr (s₀, ξ)) : (V 𝒟).toData.El)
  simpa using (V 𝒟).inl.row_mem_range.1 ⟨ψ.symm m, hm⟩

/-- The class is stable in `|Λ|`: every type over the structure given by `𝒟` is realized in
`V 𝒟`. -/
theorem stable (hΛ : #Λ ^ #(Kind Λ) = #Λ) : (aec Λ).Stable #Λ := by
  intro M
  obtain ⟨𝒟, -, ⟨ψ⟩⟩ := exists_data M.card_eq.le M.mem
  have h𝒟 : #𝒟.El ≤ #Λ := (mk_congr ψ.toEquiv).trans_le M.card_eq.le
  have hV := strong_comp_equiv (strong_inl_V hΛ h𝒟) ψ.symm
  -- every type over `M` is realized in `V 𝒟`
  let t : (V 𝒟).toData.El → (aec Λ).GaloisType #Λ M := fun v =>
    Quot.mk _ ⟨modelV hΛ h𝒟, (V 𝒟).inl.toEmb.comp ψ.symm.toEmbedding, hV, v⟩
  have ht : Function.Surjective t := by
    rintro ⟨N, f, hf, c⟩
    obtain ⟨h, hh, h1, -⟩ := exists_into_V hΛ h𝒟 (.id 𝒟) Data.Hom.id_isPlain N.card_eq.le
      (f.comp ψ.toEmbedding) (strong_comp_equiv hf ψ)
    refine ⟨h c, Quot.sound ⟨modelV hΛ h𝒟, .refl _ _, h,
      AEC.isStrong_equiv (K := aec Λ) (.refl _ _) (mem_V hΛ h𝒟), hh, fun m => ?_, rfl⟩⟩
    obtain ⟨y, rfl⟩ := ψ.surjective m
    refine Eq.trans ?_ (h1 y).symm
    rw [Data.Hom.toEmb_id]
    exact congrArg (V 𝒟).inl.toEmb (ψ.symm_apply_apply y)
  have := lift_mk_le_lift_mk_of_surjective ht
  rwa [card_V hΛ h𝒟, lift_id'.{u, u + 1}] at this

/-- If `T` is universal over `S`, then `S` is given by some data `𝒟`, and `V 𝒟` has a strong
embedding into `T` over `S`. -/
theorem exists_V_into (hΛ : #Λ ^ #(Kind Λ) = #Λ) {N : Type u} [(Lang Λ).Structure N]
    {S T : (Lang Λ).Substructure N} (h : (aec Λ).UniversalOver #Λ S T) :
    ∃ (𝒟 : Data Λ) (φ : 𝒟.El ≃[Lang Λ] S) (g : (V 𝒟).toData.El ↪[Lang Λ] T),
      Strong g.toHom.range ∧ ∀ y, (g ((V 𝒟).inl.toEmb y) : N) = φ y := by
  obtain ⟨hle, hst, hS, -, hu⟩ := h
  have hmem : Mem Λ S := mem_coe_iff.2 ((strong_comap_iff hle).1 hst).memOn_left
  obtain ⟨𝒟, -, ⟨φ⟩⟩ := exists_data hS.le hmem
  have h𝒟 : #𝒟.El ≤ #Λ := (mk_congr φ.toEquiv).trans_le hS.le
  obtain ⟨g, hg, h1⟩ := hu (modelV hΛ h𝒟) ((V 𝒟).inl.toEmb.comp φ.symm.toEmbedding)
    (strong_comp_equiv (strong_inl_V hΛ h𝒟) φ.symm)
  refine ⟨𝒟, φ, g, hg, fun y => ?_⟩
  rw [← h1 (φ y)]
  exact congrArg (fun z => (g ((V 𝒟).inl.toEmb z) : N)) (φ.symm_apply_apply y).symm

end P0083
