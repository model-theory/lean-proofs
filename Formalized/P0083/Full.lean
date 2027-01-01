module

public import Formalized.Common.AECSuperstable
public import Formalized.P0083.Limit

/-!
# P0083: limit models are full

Suppose that `|Λ| ^ μ = |Λ|`, where `μ` is the number of kinds, and let `K` be the class
`P0083.aec Λ`. An extension of data `𝒟` is *full* (`P0083.Data.Ext.IsFull`) if it has `|Λ|` new
marks of every kind, `|Λ|` new rows for every set of marks of `𝒟` that a row may select, and `|Λ|`
new columns for every mark, every index and every finite support. This does not mention any chain.

* `P0083.exists_isFull`: let `(S α)_{α ≤ δ}` be a continuous universal chain with union `N`, where
  `δ` is a limit ordinal, and let `𝒟` be data for a strong substructure of `N` that is contained in
  `S 0`. Then `N` is given by a full extension of `𝒟`.
* `P0083.Data.Ext.IsFull.exists_equiv`: two full extensions of `𝒟` are isomorphic over `𝒟`.

So two limit models over the same model `M` are isomorphic over `M` (`P0083.uniqueLimitModels`), and
any two limit models are isomorphic (`P0083.limitModel_equiv`): here `𝒟` is empty. In both cases it
does not matter what the lengths of the chains are.
-/

@[expose] public section

universe u

namespace P0083

open FirstOrder FirstOrder.Language Cardinal
open scoped symmDiff

variable {Λ : Type u} [HasKinds Λ]

/-- An extension of `𝒟` is *full* if it has `|Λ|` new marks of every kind, `|Λ|` new rows for every
set of marks of `𝒟` that a row may select, and `|Λ|` new columns for every mark, index and support.
-/
structure Data.Ext.IsFull {𝒟 : Data Λ} (E : 𝒟.Ext) : Prop where
  mark : ∀ ν, #{a // E.kind a = ν} = #Λ
  row : ∀ S : 𝒟.Selector, #{x // (⟨E.S x, E.injOn x⟩ : 𝒟.Selector) = S} = #Λ
  col : ∀ a u D, #{i // (E.mark i, E.idx i, E.D i) = (a, u, D)} = #Λ

variable [DecidableEq Λ]

/-- Two full extensions of `𝒟` are isomorphic over `𝒟`. -/
theorem Data.Ext.IsFull.exists_equiv {𝒟 : Data Λ} {E E' : 𝒟.Ext} (hE : E.IsFull)
    (hE' : E'.IsFull) :
    ∃ e : E.toData.El ≃[Lang Λ] E'.toData.El, ∀ y, e (E.inl.toEmb y) = E'.inl.toEmb y := by
  have h1 (ν) : Nonempty ({a // E.kind a = ν} ≃ {a // E'.kind a = ν}) :=
    Cardinal.eq.1 ((hE.mark ν).trans (hE'.mark ν).symm)
  let eA : E.A ≃ E'.A := Equiv.ofFiberEquiv fun ν => (h1 ν).some
  have hA (a) : E'.kind (eA a) = E.kind a := Equiv.ofFiberEquiv_map _ a
  have h2 (S) : Nonempty ({x // (⟨E.S x, E.injOn x⟩ : 𝒟.Selector) = S} ≃
      {x // (⟨E'.S x, E'.injOn x⟩ : 𝒟.Selector) = S}) :=
    Cardinal.eq.1 ((hE.row S).trans (hE'.row S).symm)
  let eX : E.X ≃ E'.X := Equiv.ofFiberEquiv fun S => (h2 S).some
  have hX (x) : (⟨E'.S (eX x), E'.injOn _⟩ : 𝒟.Selector) = ⟨E.S x, E.injOn x⟩ :=
    Equiv.ofFiberEquiv_map (fun S => (h2 S).some) x
  let eA' : 𝒟.A ⊕ E.A ≃ 𝒟.A ⊕ E'.A := Equiv.sumCongr (.refl _) eA
  let eX' : 𝒟.X ⊕ E.X ≃ 𝒟.X ⊕ E'.X := Equiv.sumCongr (.refl _) eX
  let f : E.I → (𝒟.A ⊕ E'.A) × Λ × Finset (𝒟.X ⊕ E'.X) :=
    fun i => (eA' (E.mark i), E.idx i, (E.D i).map eX'.toEmbedding)
  let g : E'.I → (𝒟.A ⊕ E'.A) × Λ × Finset (𝒟.X ⊕ E'.X) := fun i => (E'.mark i, E'.idx i, E'.D i)
  have h3 (c) : Nonempty ({i // f i = c} ≃ {i // g i = c}) := by
    obtain ⟨a, w, D⟩ := c
    refine Cardinal.eq.1 (.trans ?_ (hE'.col a w D).symm)
    rw [← hE.col (eA'.symm a) w (D.map eX'.symm.toEmbedding)]
    refine Cardinal.mk_congr (Equiv.subtypeEquivRight fun i => ?_)
    simp only [f, Prod.mk.injEq, Equiv.eq_symm_apply]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro rfl
      simp [Finset.map_map]
    · intro h
      simp [h, Finset.map_map]
  let eI : E.I ≃ E'.I := Equiv.ofFiberEquiv fun c => (h3 c).some
  have hI (i) : g (eI i) = f i := Equiv.ofFiberEquiv_map _ i
  simp only [f, g, Prod.mk.injEq] at hI
  let h : Data.Hom E.toData E'.toData := Data.Hom.ofPlain eA'.toEmbedding eX'.toEmbedding
    (Equiv.sumCongr (.refl _) eI).toEmbedding
    (by
      rintro (a | a)
      · rfl
      · exact hA a)
    (by
      rintro (i | i)
      · rfl
      · exact (hI i).1)
    (by
      rintro (i | i)
      · rfl
      · exact (hI i).2.1)
    (by
      rintro (x | x)
      · exact (Set.image_image eA' Sum.inl _).symm
      · refine (congrArg (fun S : 𝒟.Selector => Sum.inl '' S.1) (hX x)).trans ?_
        exact (Set.image_image eA' Sum.inl _).symm)
    (by
      rintro (i | i)
      · exact (Finset.map_map .inl eX'.toEmbedding _).symm
      · exact (hI i).2.2)
  refine ⟨equivOfSurjective h.toEmb (h.surjective_toEmb eA'.surjective eX'.surjective
    (Equiv.sumCongr (.refl _) eI).surjective), fun y => ?_⟩
  rcases y with a | x | i | ⟨x, a, k⟩
  · rfl
  · rfl
  · rfl
  · rw [E.inl_isPlain.toEmb_rd, E'.inl_isPlain.toEmb_rd, equivOfSurjective_apply,
      (Data.Hom.ofPlain_isPlain ..).toEmb_rd]
    rfl

/-! ### The union of a universal chain -/

section Chain

omit [HasKinds Λ] [DecidableEq Λ] in
/-- Finitely many elements of the union of a chain of limit length lie in one member. -/
theorem exists_subset_of_finite {L : Language.{u, u}} {N : Type u} [L.Structure N]
    {δ : Ordinal.{u}} (h0 : δ ≠ 0) {S : Ordinal.{u} → L.Substructure N}
    (mono : ∀ α β, α ≤ β → β < δ → S α ≤ S β) (hS : ∀ y, ∃ α < δ, y ∈ S α) {F : Set N}
    (hF : F.Finite) : ∃ α < δ, F ⊆ S α := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨0, pos_iff_ne_zero.2 h0, Set.empty_subset _⟩
  | insert _ _ ih =>
    obtain ⟨α, hα, h1⟩ := ih
    obtain ⟨β, hβ, h2⟩ := hS _
    refine ⟨max α β, max_lt hα hβ, Set.insert_subset ?_ ?_⟩
    · exact mono _ _ (le_max_right _ _) (max_lt hα hβ) h2
    · exact fun x hx => mono _ _ (le_max_left _ _) (max_lt hα hβ) (h1 hx)

variable [Infinite Λ] (hΛ : #Λ ^ #(Kind Λ) = #Λ) {𝒟 : Data Λ} {δ : Ordinal.{u}}
  {S : Ordinal.{u} → (Lang Λ).Substructure 𝒟.El} (hS : (aec Λ).IsUniversalChain #Λ (δ + 1) S)
include hΛ hS

/-- Every member `S α` of the chain with `α < δ` is given by some data, and the universal extension
of these data embeds into the last member over `S α`. -/
theorem exists_V_of_chain {α : Ordinal.{u}} (hα : α < δ) :
    ∃ (𝒟' : Data Λ) (φ : 𝒟'.El ≃[Lang Λ] S α) (G : (V 𝒟').toData.El ↪[Lang Λ] 𝒟.El),
      Strong G.toHom.range ∧ (∀ y, G ((V 𝒟').inl.toEmb y) = φ y) ∧
      ∀ y, G y ∈ S α → y ∈ (V 𝒟').inl.toEmb.toHom.range := by
  have hα1 : α + 1 < δ + 1 := by simpa using hα
  obtain ⟨𝒟', φ, g, hg, h⟩ := exists_V_into hΛ (hS.universal α hα1)
  refine ⟨𝒟', φ, (S (α + 1)).subtype.comp g,
    AEC.IsStrong.comp (K := aec Λ) (AEC.isStrong_subtype_iff.2 (hS.strong _ hα1)) hg, h,
    fun y hy => ⟨φ.symm ⟨_, hy⟩, ((S (α + 1)).subtype.comp g).injective ?_⟩⟩
  exact (h _).trans (congrArg Subtype.val (φ.apply_symm_apply ⟨_, hy⟩))

/-- There are `|Λ|` marks of every kind outside of the first member. -/
theorem exists_marks_of_chain (h0 : 0 < δ) (ν : Kind Λ) :
    ∃ b : Λ ↪ 𝒟.A, ∀ ξ, 𝒟.kind (b ξ) = ν ∧ Data.El.mark (b ξ) ∉ S 0 := by
  obtain ⟨𝒟', φ, G, hG, hGφ, hG0⟩ := exists_V_of_chain hΛ hS h0
  have h1 (ξ : Λ) : ∃ b, G (.mark (.inr (ν, ξ))) = .mark b ∧ 𝒟.kind b = ν :=
    Data.El.is_mark_iff.1 (by simp)
  choose b hb hbν using h1
  refine ⟨⟨b, fun ξ ξ' h => ?_⟩, fun ξ => ⟨hbν ξ, fun h => ?_⟩⟩
  · have h3 := G.injective ((hb ξ).trans ((congrArg _ h).trans (hb ξ').symm))
    simpa using h3
  · obtain ⟨y, hy⟩ := (V 𝒟').inl.mark_mem_range.1 (hG0 _ ((hb ξ).symm ▸ h))
    exact Sum.inl_ne_inr hy

/-- For every set of marks that a row may select there are `|Λ|` rows outside of the first member
that select exactly those marks of the first member that are in this set. -/
theorem exists_rows_of_chain (h0 : 0 < δ) (T : 𝒟.Selector) :
    ∃ b : Λ ↪ 𝒟.X, ∀ ξ, Data.El.row (b ξ) ∉ S 0 ∧
      ∀ a, Data.El.mark a ∈ S 0 → (Sel (S 0) (.row (b ξ)) (.mark a) ↔ a ∈ T.1) := by
  obtain ⟨𝒟', φ, G, hG, hGφ, hG0⟩ := exists_V_of_chain hΛ hS h0
  -- the marks of `𝒟'` that correspond to the marks in `T`
  have h1 (a : 𝒟'.A) : ∃ b, G (.mark (.inl a)) = .mark b ∧ 𝒟.kind b = 𝒟'.kind a :=
    Data.El.is_mark_iff.1 (by simp)
  choose ρ hρ hρk using h1
  let T' : 𝒟'.Selector := ⟨ρ ⁻¹' T.1, fun a ha a' ha' h => by
    have h2 := T.2 ha ha' (by rw [hρk, hρk, h])
    simpa using G.injective ((hρ a).trans ((congrArg _ h2).trans (hρ a').symm))⟩
  have h2 (ξ : Λ) : ∃ b, G (.row (.inr (T', ξ))) = .row b := Data.El.is_row_iff.1 (by simp)
  choose b hb using h2
  have hmap : (V 𝒟').inl.toEmb.toHom.range.map G.toHom = S 0 := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact (hGφ z).symm ▸ (φ z).2
    · intro hy
      exact ⟨_, ⟨φ.symm ⟨y, hy⟩, rfl⟩,
        (hGφ _).trans (congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩))⟩
  refine ⟨⟨b, fun ξ ξ' h => ?_⟩, fun ξ => ⟨fun h => ?_, fun a ha => ?_⟩⟩
  · have h3 := G.injective ((hb ξ).trans ((congrArg _ h).trans (hb ξ').symm))
    simpa using h3
  · obtain ⟨y, hy⟩ := (V 𝒟').inl.row_mem_range.1 (hG0 _ ((hb ξ).symm ▸ h))
    exact Sum.inl_ne_inr hy
  · rw [← hmap] at ha ⊢
    obtain ⟨z, hz, hza⟩ := ha
    obtain ⟨a', rfl, -⟩ := Data.El.is_mark_iff.1
      ((is_map_iff (s := .mark (𝒟.kind a)) G).1 (by
        rw [show G z = .mark a from hza]
        simp))
    obtain ⟨a₀, rfl⟩ := (V 𝒟').inl.mark_mem_range.1 hz
    obtain rfl : ρ a₀ = a := Data.El.mark.inj ((hρ a₀).symm.trans hza)
    change Sel _ (Data.El.row (b ξ)) (Data.El.mark (ρ a₀)) ↔ _
    rw [← hb, ← hρ, sel_map_iff G hG (by simp) (ν := 𝒟'.kind a₀) (by simp)]
    refine ((V 𝒟').inl.sel_iff (V 𝒟').inl_isPlain.mem_range (by simp) a₀).trans ?_
    exact Sum.inl_injective.mem_set_image

/-- There are `|Λ|` columns outside of the first member with a given mark, index and support. -/
theorem exists_cols_of_chain (hδ : Order.IsSuccLimit δ) (hc : AEC.IsContinuousChain (δ + 1) S)
    (htop : S δ = ⊤) (a : 𝒟.A) (w : Λ) (D : Finset 𝒟.X) :
    ∃ b : Λ ↪ 𝒟.I, ∀ ξ, 𝒟.mark (b ξ) = a ∧ 𝒟.idx (b ξ) = w ∧ 𝒟.D (b ξ) = D ∧
      Data.El.col (b ξ) ∉ S 0 := by
  classical
  have hδ1 : δ < δ + 1 := by simp
  have hmono (α β) (h : α ≤ β) (hβ : β < δ) : S α ≤ S β := hS.mono α β h (hβ.trans hδ1)
  have hall (y : 𝒟.El) : ∃ α < δ, y ∈ S α := by
    have hy : y ∈ S δ := htop ▸ Substructure.mem_top y
    rwa [hc δ hδ1 hδ, AEC.mem_iSup_Iio hδ.ne_bot hmono] at hy
  obtain ⟨t, rfl, rfl⟩ := 𝒟.exists_col a w
  -- a member of the chain that contains `t`, the rows in `D` and the rows in the support of `t`
  obtain ⟨α, hα, hF⟩ := exists_subset_of_finite hδ.ne_bot hmono hall
    (F := insert (.col t) (.row '' (D ∆ 𝒟.D t : Finset 𝒟.X)))
    (((D ∆ 𝒟.D t).finite_toSet.image _).insert _)
  obtain ⟨𝒟', φ, G, hG, hGφ, hG0⟩ := exists_V_of_chain hΛ hS hα
  let G' : 𝒟'.El ↪[Lang Λ] 𝒟.El := (S α).subtype.comp φ.toEmbedding
  have hG' (y) (hy : y ∈ S α) : ∃ z, G' z = y :=
    ⟨φ.symm ⟨y, hy⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)⟩
  replace hGφ (y) : G ((V 𝒟').inl.toEmb y) = G' y := hGφ y
  obtain ⟨z, hz⟩ := hG' _ (hF (Set.mem_insert _ _))
  obtain ⟨t₀, rfl, ht₀⟩ : ∃ t₀, z = .col t₀ ∧ 𝒟'.idx t₀ = 𝒟.idx t :=
    Data.El.is_col_iff.1 ((is_map_iff G').1 (by rw [hz]; simp))
  have h1 (x : 𝒟'.X) : ∃ x', G' (.row x) = .row x' := Data.El.is_row_iff.1 (by simp)
  choose ρ hρ using h1
  have hρi : Function.Injective ρ := fun x x' h => by
    have := G'.injective ((hρ x).trans ((congrArg _ h).trans (hρ x').symm))
    simpa using this
  let D' : Finset 𝒟'.X := (D ∆ 𝒟.D t).preimage ρ hρi.injOn
  have hD' (x) : x ∈ D ∆ 𝒟.D t ↔ ∃ x' ∈ D', ρ x' = x := by
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := hG' (.row x) (hF (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩))
      obtain ⟨x', rfl⟩ := Data.El.is_row_iff.1 ((is_map_iff (s := .row) G').1 (by rw [hz]; simp))
      obtain rfl : ρ x' = x := Data.El.row.inj ((hρ x').symm.trans hz)
      exact ⟨x', Finset.mem_preimage.2 hx, rfl⟩
    · rintro ⟨x', hx', rfl⟩
      exact Finset.mem_preimage.1 hx'
  let c (ξ : Λ) : (V 𝒟').toData.I :=
    .inr (.inl (𝒟'.mark t₀), 𝒟.idx t, (D' ∆ 𝒟'.D t₀).map .inl, ξ)
  have h2 (ξ : Λ) : ∃ i, G (.col (c ξ)) = .col i ∧ 𝒟.idx i = 𝒟.idx t :=
    Data.El.is_col_iff.1 (by simp [c])
  choose b hb hbw using h2
  have hbt : G (.col (.inl t₀)) = .col t := by
    rw [← hz, ← hGφ, Data.Hom.toEmb_col]
    rfl
  have hbm (ξ) : 𝒟.mark (b ξ) = 𝒟.mark t := by
    have h3 : G (markOf Λ (.col (c ξ))) = G (markOf Λ (.col (.inl t₀))) := by simp [c]
    rw [map_markOf, map_markOf, hb, hbt] at h3
    simpa using h3
  have hbD (ξ) : 𝒟.D (b ξ) = D := by
    have h3 := dif_map G hG (i := .col (c ξ)) (t := .col (.inl t₀))
      (a := .mark (.inl (𝒟'.mark t₀))) (u := 𝒟.idx t) (by simp [c, IsCol])
      (by simp [IsCol, ht₀])
    have h4 := Data.dif_col (𝒟 := (V 𝒟').toData) (i := c ξ) (t := .inl t₀) rfl ht₀.symm
    rw [hb, hbt, Data.dif_col (hbm ξ) (hbw ξ), h4] at h3
    have h5 (x' : 𝒟'.X) : G (.row (.inl x')) = .row (ρ x') := by
      rw [← hρ, ← hGφ, Data.Hom.toEmb_row]
      rfl
    ext x
    have h6 : Xor (x ∈ 𝒟.D (b ξ)) (x ∈ 𝒟.D t) ↔ x ∈ D ∆ 𝒟.D t := by
      rw [hD']
      have h7 (z) : Xor (z ∈ (V 𝒟').toData.D (c ξ)) (z ∈ (V 𝒟').toData.D (.inl t₀)) ↔
          ∃ x' ∈ D', z = .inl x' := by
        rcases z with x' | x' <;> simp [c, Finset.mem_symmDiff]
        grind
      constructor
      · intro hx
        obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := h3.subset ⟨x, hx, rfl⟩
        obtain ⟨x', hx', rfl⟩ := (h7 z).1 hz
        exact ⟨x', hx', Data.El.row.inj ((h5 x').symm.trans h)⟩
      · rintro ⟨x', hx', rfl⟩
        obtain ⟨x, hx, h⟩ := h3.superset ⟨_, ⟨.inl x', (h7 _).2 ⟨x', hx', rfl⟩, rfl⟩, h5 x'⟩
        exact Data.El.row.inj h ▸ hx
    rw [Finset.mem_symmDiff] at h6
    grind
  refine ⟨⟨b, fun ξ ξ' h => ?_⟩, fun ξ => ⟨hbm ξ, hbw ξ, hbD ξ, fun h => ?_⟩⟩
  · have h3 := G.injective ((hb ξ).trans ((congrArg _ h).trans (hb ξ').symm))
    simpa [c] using h3
  · obtain ⟨y, hy⟩ := (V 𝒟').inl.col_mem_range.1
      (hG0 (.col (c ξ)) ((hb ξ).symm ▸ hmono 0 α zero_le hα h))
    exact Sum.inl_ne_inr hy

end Chain

/-! ### Limit models -/

section
variable [Infinite Λ] (hΛ : #Λ ^ #(Kind Λ) = #Λ)
include hΛ

/-- Let `(S α)_{α ≤ δ}` be a continuous universal chain in the structure given by an extension of
`𝒟`, such that `δ` is a limit ordinal, `S 0` contains `𝒟`, and `S δ` is the whole structure. Then
the extension is full. -/
theorem isFull_of_chain {𝒟 : Data Λ} {E : 𝒟.Ext} (hcard : #E.toData.El ≤ #Λ) {δ : Ordinal.{u}}
    (hδ : Order.IsSuccLimit δ) {S : Ordinal.{u} → (Lang Λ).Substructure E.toData.El}
    (hS : (aec Λ).IsUniversalChain #Λ (δ + 1) S) (hc : AEC.IsContinuousChain (δ + 1) S)
    (htop : S δ = ⊤) (h0 : E.inl.toEmb.toHom.range ≤ S 0) : E.IsFull := by
  have hδ0 : 0 < δ := pos_iff_ne_zero.2 hδ.ne_bot
  have hl {α β : Type u} (h : #(α ⊕ β) ≤ #Λ) : #β ≤ #Λ :=
    (mk_le_of_injective Sum.inr_injective).trans h
  refine ⟨fun ν => le_antisymm ?_ ?_, fun T => le_antisymm ?_ ?_, fun a w D => le_antisymm ?_ ?_⟩
  · exact (mk_subtype_le _).trans (hl (Data.card_A_le hcard))
  · obtain ⟨b, hb⟩ := exists_marks_of_chain hΛ hS hδ0 ν
    have h1 (ξ) : ∃ a, b ξ = .inr a := by
      rcases h : b ξ with a | a
      · exact ((hb ξ).2 (h0 (h ▸ ⟨.mark a, rfl⟩))).elim
      · exact ⟨a, rfl⟩
    choose a ha using h1
    refine mk_le_of_injective (f := fun ξ => (⟨a ξ, ?_⟩ : {a // E.kind a = ν})) fun ξ ξ' h => ?_
    · have := (hb ξ).1
      rwa [ha] at this
    · exact b.injective ((ha ξ).trans ((congrArg (fun a => Sum.inr a.1) h).trans (ha ξ').symm))
  · exact (mk_subtype_le _).trans (hl (Data.card_X_le hcard))
  · let T' : E.toData.Selector := ⟨Sum.inl '' T.1, by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ h
      exact congrArg _ (T.2 ha ha' h)⟩
    obtain ⟨b, hb⟩ := exists_rows_of_chain hΛ hS hδ0 T'
    have h1 (ξ) : ∃ x, b ξ = .inr x := by
      rcases h : b ξ with x | x
      · exact ((hb ξ).1 (h0 (h ▸ ⟨.row x, rfl⟩))).elim
      · exact ⟨x, rfl⟩
    choose x hx using h1
    refine mk_le_of_injective (f := fun ξ =>
      (⟨x ξ, ?_⟩ : {x // (⟨E.S x, E.injOn x⟩ : 𝒟.Selector) = T})) fun ξ ξ' h => ?_
    · obtain ⟨h1, h2⟩ := hb ξ
      rw [hx] at h1 h2
      refine Subtype.ext (Set.ext fun a => ?_)
      have ha : Data.El.mark (E.inl.fA a) ∈ E.inl.toEmb.toHom.range := ⟨.mark a, rfl⟩
      have h3 := E.inl.sel_iff E.inl_isPlain.mem_range (x := .inr (x ξ)) (by simp) a
      have h4 : Sel E.inl.toEmb.toHom.range (.row (.inr (x ξ))) (.mark (.inl a)) ↔ _ :=
        (hS.strong 0 (hδ0.trans (by simp))).sel_mono
          (E.inl_isPlain.strong (Data.card_X_le hcard)) h0 h1 (by simp) ha (ν := 𝒟.kind a) (by simp)
      exact (Sum.inl_injective.mem_set_image (s := E.S (x ξ))).symm.trans
        (h3.symm.trans (h4.trans ((h2 _ (h0 ha)).trans Sum.inl_injective.mem_set_image)))
    · exact b.injective ((hx ξ).trans ((congrArg (fun a => Sum.inr a.1) h).trans (hx ξ').symm))
  · exact (mk_subtype_le _).trans (hl (Data.card_I_le hcard))
  · obtain ⟨b, hb⟩ := exists_cols_of_chain hΛ hS hδ hc htop a w D
    have h1 (ξ) : ∃ i, b ξ = .inr i := by
      rcases h : b ξ with i | i
      · exact ((hb ξ).2.2.2 (h0 (h ▸ ⟨.col i, rfl⟩))).elim
      · exact ⟨i, rfl⟩
    choose i hi using h1
    refine mk_le_of_injective (f := fun ξ =>
      (⟨i ξ, ?_⟩ : {i // (E.mark i, E.idx i, E.D i) = (a, w, D)})) fun ξ ξ' h => ?_
    · obtain ⟨h1, h2, h3, -⟩ := hb ξ
      rw [hi] at h1 h2 h3
      exact Prod.ext h1 (Prod.ext h2 h3)
    · exact b.injective ((hi ξ).trans ((congrArg (fun a => Sum.inr a.1) h).trans (hi ξ').symm))

/-- **Limit models are full.** Let `(S α)_{α ≤ δ}` be a continuous universal chain with `S δ = N`,
where `δ` is a limit ordinal, and let `j` be a strong embedding of the structure given by `𝒟` into
`S 0`. Then `N` is given by a full extension of `𝒟`. -/
theorem exists_isFull {𝒟 : Data Λ} {N : Type u} [(Lang Λ).Structure N] (j : 𝒟.El ↪[Lang Λ] N)
    (hj : Strong j.toHom.range) {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    {S : Ordinal.{u} → (Lang Λ).Substructure N} (hS : (aec Λ).IsUniversalChain #Λ (δ + 1) S)
    (hc : AEC.IsContinuousChain (δ + 1) S) (htop : S δ = ⊤) (h0 : j.toHom.range ≤ S 0) :
    ∃ (E : 𝒟.Ext) (φ : E.toData.El ≃[Lang Λ] N), E.IsFull ∧ ∀ y, φ (E.inl.toEmb y) = j y := by
  have hδ1 : δ < δ + 1 := by simp
  have hN : #N = #Λ := by
    rw [← hS.card_eq δ hδ1, htop]
    exact (mk_congr Substructure.topEquiv.toEquiv).symm
  obtain ⟨E, φ, hφ⟩ := exists_ext hN.le j hj
  have hφs : (aec Λ).IsStrong φ.symm.toEmbedding := AEC.isStrong_equiv φ.symm hj.mem
  refine ⟨E, φ, isFull_of_chain hΛ ((mk_congr φ.toEquiv).trans hN).le hδ (hS.map hφs) ?_ ?_ ?_, hφ⟩
  · intro β hβ hβ'
    simp only [hc β hβ hβ', Substructure.map_iSup]
  · simp only [htop]
    rw [← Hom.range_eq_map]
    exact φ.symm.toHom_range
  · rintro _ ⟨y, rfl⟩
    exact ⟨j y, h0 ⟨y, rfl⟩, (congrArg φ.symm (hφ y).symm).trans (φ.symm_apply_apply _)⟩

/-- **Uniqueness of limit models.** All limit models are isomorphic, whatever their lengths. -/
theorem limitModel_equiv {δ₁ δ₂ : Ordinal.{u}} (hδ₁ : Order.IsSuccLimit δ₁)
    (hδ₂ : Order.IsSuccLimit δ₂) {N₁ N₂ : Type u} [(Lang Λ).Structure N₁] [(Lang Λ).Structure N₂]
    (h₁ : (aec Λ).IsLimitModel #Λ δ₁ N₁) (h₂ : (aec Λ).IsLimitModel #Λ δ₂ N₂) :
    Nonempty (N₁ ≃[Lang Λ] N₂) := by
  obtain ⟨S₁, hS₁, hc₁, ht₁⟩ := h₁
  obtain ⟨S₂, hS₂, hc₂, ht₂⟩ := h₂
  -- we use the empty data
  have h0 {P : Type u} [(Lang Λ).Structure P] (T : (Lang Λ).Substructure P) :
      (Data.emptyEmb Λ P).toHom.range ≤ T := by
    rintro _ ⟨y, -⟩
    exact isEmptyElim y
  obtain ⟨E₁, φ₁, hE₁, -⟩ := exists_isFull hΛ (Data.emptyEmb Λ N₁)
    (Data.strong_emptyEmb (hS₁.strong δ₁ (by simp)).mem) hδ₁ hS₁ hc₁ ht₁ (h0 _)
  obtain ⟨E₂, φ₂, hE₂, -⟩ := exists_isFull hΛ (Data.emptyEmb Λ N₂)
    (Data.strong_emptyEmb (hS₂.strong δ₂ (by simp)).mem) hδ₂ hS₂ hc₂ ht₂ (h0 _)
  obtain ⟨e, -⟩ := hE₁.exists_equiv hE₂
  exact ⟨(φ₂.comp e).comp φ₁.symm⟩

/-- **Uniqueness of limit models over `M`.** Any two limit models over the same model `M` are
isomorphic over `M`, whatever their lengths. -/
theorem limitModelOver_equiv {M : (aec Λ).Model #Λ} {N₁ N₂ : Type u} [(Lang Λ).Structure N₁]
    [(Lang Λ).Structure N₂] {f₁ : M ↪[Lang Λ] N₁} {f₂ : M ↪[Lang Λ] N₂} {δ₁ δ₂ : Ordinal.{u}}
    (hδ₁ : Order.IsSuccLimit δ₁) (hδ₂ : Order.IsSuccLimit δ₂)
    (h₁ : (aec Λ).IsLimitModelOver #Λ δ₁ f₁) (h₂ : (aec Λ).IsLimitModelOver #Λ δ₂ f₂) :
    ∃ e : N₁ ≃[Lang Λ] N₂, ∀ m, e (f₁ m) = f₂ m := by
  obtain ⟨S₁, hS₁, hc₁, hM₁, ht₁⟩ := h₁
  obtain ⟨S₂, hS₂, hc₂, hM₂, ht₂⟩ := h₂
  obtain ⟨𝒟, -, ⟨ψ⟩⟩ := exists_data M.card_eq.le M.mem
  have h0 {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) : 0 < δ + 1 :=
    (pos_iff_ne_zero.2 hδ.ne_bot).trans (by simp)
  obtain ⟨E₁, φ₁, hE₁, hφ₁⟩ := exists_isFull hΛ (f₁.comp ψ.toEmbedding)
    (strong_comp_equiv (hM₁ ▸ hS₁.strong 0 (h0 hδ₁)) ψ) hδ₁ hS₁ hc₁ ht₁
    (by rw [range_comp_equiv, hM₁])
  obtain ⟨E₂, φ₂, hE₂, hφ₂⟩ := exists_isFull hΛ (f₂.comp ψ.toEmbedding)
    (strong_comp_equiv (hM₂ ▸ hS₂.strong 0 (h0 hδ₂)) ψ) hδ₂ hS₂ hc₂ ht₂
    (by rw [range_comp_equiv, hM₂])
  obtain ⟨e, he⟩ := hE₁.exists_equiv hE₂
  refine ⟨(φ₂.comp e).comp φ₁.symm, fun m => ?_⟩
  obtain ⟨y, rfl⟩ := ψ.surjective m
  change φ₂ (e (φ₁.symm (f₁ (ψ y)))) = f₂ (ψ y)
  rw [show f₁ (ψ y) = φ₁ (E₁.inl.toEmb y) from (hφ₁ y).symm, φ₁.symm_apply_apply, he, hφ₂]
  rfl

/-- The class has uniqueness of limit models. -/
theorem uniqueLimitModels : (aec Λ).UniqueLimitModels #Λ :=
  fun _ _ _ _ _ _ _ h₁ h₂ _ _ H₁ H₂ => limitModelOver_equiv hΛ h₁ h₂ H₁ H₂

end

end P0083
