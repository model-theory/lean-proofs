module

public import Formalized.P0096.Embedding

/-!
# P0096: embeddings with strong images, and the transfer of existential formulas

Lemma 6.4 of the paper on P0096.

## Main definitions

* `P0096.img g A`: the image of a subfield under a homomorphism that is given as a function.
* `P0096.Emb M M' A kS VS g`: the function `g` is a homomorphism on the subfield `A` of the field of
  `M`, and it respects the constants in `kS`, the vertices in `VS` and the edges between them.
* `P0096.StrongEmb G M M' A kS VS g`: moreover, the images form a strong pair in `M'`.

## Main statements

* `P0096.StrongEmb.transfer`: if `A` contains all constants and vertices, then solutions of
  polynomial equations with coefficients in the image of `A`, with some of the unknowns in the field
  `B` of `M'`, come from solutions in `M`.
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter

variable {Ω Ω' : Type} [Field Ω] [Field Ω']

/-! ### Images -/

/-- The image of a subfield. -/
def img (g : Ω → Ω') (A : Subfield Ω) : Subfield Ω' := Subfield.closure (g '' A)

theorem HomOn.img_eq {g : Ω → Ω'} {A : Subfield Ω} (h : HomOn g (A : Set Ω)) : img g A = h.image :=
  Subfield.closure_eq h.image

theorem HomOn.mem_img {g : Ω → Ω'} {A : Subfield Ω} (h : HomOn g (A : Set Ω)) {y : Ω'} :
    y ∈ img g A ↔ ∃ x ∈ A, g x = y := by
  rw [h.img_eq]
  exact h.mem_image

theorem apply_mem_img (g : Ω → Ω') {A : Subfield Ω} {x : Ω} (hx : x ∈ A) : g x ∈ img g A :=
  Subfield.subset_closure ⟨x, hx, rfl⟩

theorem img_mono (g : Ω → Ω') {A A' : Subfield Ω} (h : A ≤ A') : img g A ≤ img g A' :=
  Subfield.closure_mono (Set.image_mono h)

theorem img_le {g : Ω → Ω'} {A : Subfield Ω} {L : Subfield Ω'} (h : ∀ x ∈ A, g x ∈ L) :
    img g A ≤ L := by
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem img_congr {g g' : Ω → Ω'} {A : Subfield Ω} (h : ∀ x ∈ A, g x = g' x) :
    img g A = img g' A := by
  rw [img, img, Set.image_congr h]

theorem HomOn.img_closure {g : Ω → Ω'} {A : Subfield Ω} (h : HomOn g (A : Set Ω)) {S : Set Ω}
    (hS : S ⊆ A) : img g (Subfield.closure S) = Subfield.closure (g '' S) := by
  apply le_antisymm
  · exact img_le fun x hx ↦ h.mem_closure hS hx
  · exact Subfield.closure_mono (Set.image_mono Subfield.subset_closure)

theorem HomOn.img_sup {g : Ω → Ω'} {A A' : Subfield Ω}
    (h : HomOn g ((A ⊔ A' : Subfield Ω) : Set Ω)) :
    img g (A ⊔ A') = img g A ⊔ img g A' := by
  have h1 : A ⊔ A' = Subfield.closure ((A : Set Ω) ∪ A') := by
    rw [Subfield.closure_union, Subfield.closure_eq, Subfield.closure_eq]
  have h2 := h.img_closure (S := (A : Set Ω) ∪ A') (by
    rintro x (hx | hx)
    · exact (le_sup_left : A ≤ A ⊔ A') hx
    · exact (le_sup_right : A' ≤ A ⊔ A') hx)
  rw [← h1] at h2
  rw [h2, Set.image_union, Subfield.closure_union]
  rfl

theorem img_comp {Ω'' : Type} [Field Ω''] (j : Ω' →+* Ω'') (g : Ω → Ω') (A : Subfield Ω) :
    img (fun x ↦ j (g x)) A = (img g A).map j := by
  rw [img, img, RingHom.map_field_closure, ← Set.image_comp]
  rfl

/-- The inverse of an injective homomorphism. -/
theorem HomOn.exists_inverse {g : Ω → Ω'} {A : Subfield Ω} (h : HomOn g (A : Set Ω)) :
    ∃ f : Ω' → Ω, HomOn f (img g A : Set Ω') ∧ (∀ x ∈ A, f (g x) = x) ∧ ∀ y ∈ img g A, f y ∈ A := by
  classical
  let f : Ω' → Ω := Function.invFunOn g A
  have h1 : ∀ x ∈ A, f (g x) = x := fun x hx ↦ h.injOn.leftInvOn_invFunOn hx
  have h2 : ∀ y ∈ img g A, ∃ x ∈ A, g x = y := fun y hy ↦ h.mem_img.1 hy
  refine ⟨f, ⟨?_, fun y hy y' hy' ↦ ?_, fun y hy y' hy' ↦ ?_⟩, h1, fun y hy ↦ ?_⟩
  · rw [← h.one]
    exact h1 1 A.one_mem
  · obtain ⟨x, hx, rfl⟩ := h2 y hy
    obtain ⟨x', hx', rfl⟩ := h2 y' hy'
    rw [← h.add x hx x' hx', h1 _ (A.add_mem hx hx'), h1 x hx, h1 x' hx']
  · obtain ⟨x, hx, rfl⟩ := h2 y hy
    obtain ⟨x', hx', rfl⟩ := h2 y' hy'
    rw [← h.mul x hx x' hx', h1 _ (A.mul_mem hx hx'), h1 x hx, h1 x' hx']
  · obtain ⟨x, hx, rfl⟩ := h2 y hy
    rw [h1 x hx]
    exact hx

/-! ### Embeddings with strong images -/

/-- The function `g` is a homomorphism on the subfield `A` of the field of `M`, and it respects the
constants in `kS`, the vertices in `VS` and the edges between them with all their generators. -/
structure Emb {n : ℕ} (M : HField n Ω) (M' : HField n Ω') (A kS : Subfield Ω) (VS : Set Ω)
    (g : Ω → Ω') : Prop where
  hom : HomOn g (A : Set Ω)
  k_le : kS ≤ M.k
  vert_le : VS ⊆ M.vert
  BS_le : M.BS kS VS ≤ A
  le : A ≤ M.K
  k_mem : ∀ x ∈ kS, g x ∈ M'.k
  V_mem : ∀ x ∈ VS, ∀ l, x ∈ M.V l → g x ∈ M'.V l
  E_iff : ∀ e, (∀ l, e l ∈ VS ∧ e l ∈ M.V l) → (e ∈ M.E ↔ (fun l ↦ g (e l)) ∈ M'.E)
  y_eq : ∀ x ∈ VS, g (M.y x) = M'.y (g x)
  w_eq : ∀ e ∈ M.E, (∀ l, e l ∈ VS) → g (M.w e) = M'.w fun l ↦ g (e l)
  z_eq : ∀ e ∈ M.E, (∀ l, e l ∈ VS) → g (M.z e) = M'.z fun l ↦ g (e l)

/-- An embedding such that the images of `A`, `kS` and `VS` form a strong pair in `M'`. -/
structure StrongEmb (G : GeneralTypeFacts) {n : ℕ} (M : HField n Ω) (M' : HField n Ω')
    (A kS : Subfield Ω) (VS : Set Ω) (g : Ω → Ω') : Prop extends Emb M M' A kS VS g where
  strong : Strong G M' (img g A) (img g kS) (g '' VS)

namespace Emb

variable {G : GeneralTypeFacts} {n : ℕ} {M : HField n Ω} {M' : HField n Ω'} {A kS : Subfield Ω}
  {VS : Set Ω} {g : Ω → Ω'} {k₀ : Subfield Ω} {k₀' : Subfield Ω'}

theorem kS_le (hg : Emb M M' A kS VS g) : kS ≤ A := fun _ hx ↦
  hg.BS_le (Subfield.subset_closure (HField.mem_sub.2 (Or.inl hx)))

theorem VS_sub (hg : Emb M M' A kS VS g) {x : Ω} (hx : x ∈ VS) : x ∈ A :=
  hg.BS_le (Subfield.subset_closure (HField.mem_sub.2 (Or.inr (Or.inl hx))))

theorem sub_image (h : IsModel G k₀ M) (h' : IsModel G k₀' M') (hg : Emb M M' A kS VS g) :
    M'.sub (g '' kS) (g '' VS) = g '' M.sub kS VS := by
  have hedge : ∀ e' ∈ M'.E, (∀ l, e' l ∈ g '' VS) →
      ∃ e ∈ M.E, (∀ l, e l ∈ VS) ∧ (fun l ↦ g (e l)) = e' := by
    intro e' he' hel
    choose e he hee using hel
    have h1 : (fun l ↦ g (e l)) = e' := funext hee
    refine ⟨e, (hg.E_iff e fun l ↦ ⟨he l, ?_⟩).2 (by rw [h1]; exact he'), he, h1⟩
    obtain ⟨r, hr⟩ := hg.vert_le (he l)
    have h2 := hg.V_mem _ (he l) r hr
    rw [hee l] at h2
    have h3 : M.V l = M.V r := congrArg _ (h'.disj l r _ (h'.edge e' he' l) h2)
    rw [h3]
    exact hr
  ext x
  constructor
  · intro hx
    rcases HField.mem_sub.1 hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩ |
      ⟨e, he, hel, rfl⟩ | ⟨e, he, hel, rfl⟩
    · exact ⟨a, HField.mem_sub.2 (Or.inl ha), rfl⟩
    · exact ⟨a, HField.mem_sub.2 (Or.inr (Or.inl ha)), rfl⟩
    · exact ⟨_, HField.mem_sub.2 (Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩))), hg.y_eq v hv⟩
    · obtain ⟨e₁, he₁, hel₁, rfl⟩ := hedge e he hel
      exact ⟨_, HField.mem_sub.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨e₁, he₁, hel₁, rfl⟩)))),
        hg.w_eq e₁ he₁ hel₁⟩
    · obtain ⟨e₁, he₁, hel₁, rfl⟩ := hedge e he hel
      exact ⟨_, HField.mem_sub.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨e₁, he₁, hel₁, rfl⟩)))),
        hg.z_eq e₁ he₁ hel₁⟩
  · rintro ⟨x, hx, rfl⟩
    refine HField.mem_sub.2 ?_
    rcases HField.mem_sub.1 hx with hx | hx | ⟨v, hv, rfl⟩ | ⟨e, he, hel, rfl⟩ | ⟨e, he, hel, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, ⟨v, hv, rfl⟩, (hg.y_eq v hv).symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, (hg.E_iff e fun l ↦ ⟨hel l, h.edge e he l⟩).1 he,
        fun l ↦ ⟨_, hel l, rfl⟩, (hg.w_eq e he hel).symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, (hg.E_iff e fun l ↦ ⟨hel l, h.edge e he l⟩).1 he,
        fun l ↦ ⟨_, hel l, rfl⟩, (hg.z_eq e he hel).symm⟩)))

/-- The field that is generated by the images of the constants and the vertices is the image of the
field that is generated by them. -/
theorem BS_image (h : IsModel G k₀ M) (h' : IsModel G k₀' M') (hg : Emb M M' A kS VS g) :
    M'.BS (img g kS) (g '' VS) = img g (M.BS kS VS) := by
  have h1 : ((img g kS : Subfield Ω') : Set Ω') = g '' kS := by
    ext y
    exact (hg.hom.mono hg.kS_le).mem_img
  rw [HField.BS, h1, hg.sub_image h h', HField.BS,
    hg.hom.img_closure ((Subfield.closure_le.1 hg.BS_le))]

/-- Extension to a larger field. -/
theorem extend (hg : Emb M M' A kS VS g) {E : Subfield Ω} {ψ : Ω → Ω'} (hψ : HomOn ψ (E : Set Ω))
    (hA : A ≤ E) (hE : E ≤ M.K) (h : ∀ x ∈ A, ψ x = g x) : Emb M M' E kS VS ψ := by
  have hsub : M.sub kS VS ⊆ A := Subfield.closure_le.1 hg.BS_le
  have hV : ∀ x ∈ VS, ψ x = g x := fun x hx ↦ h x (hg.VS_sub hx)
  have he : ∀ e : Fin n → Ω, (∀ l, e l ∈ VS) → (fun l ↦ ψ (e l)) = fun l ↦ g (e l) :=
    fun e hel ↦ funext fun l ↦ hV _ (hel l)
  refine ⟨hψ, hg.k_le, hg.vert_le, hg.BS_le.trans hA, hE, fun x hx ↦ ?_, fun x hx l hl ↦ ?_,
    fun e hel ↦ ?_, fun x hx ↦ ?_, fun e heE hel ↦ ?_, fun e heE hel ↦ ?_⟩
  · rw [h x (hg.kS_le hx)]; exact hg.k_mem x hx
  · rw [hV x hx]; exact hg.V_mem x hx l hl
  · rw [he e fun l ↦ (hel l).1]; exact hg.E_iff e hel
  · rw [hV x hx, h _ (hsub (HField.mem_sub.2 (Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩)))))]
    exact hg.y_eq x hx
  · rw [he e hel, h _ (hsub (HField.mem_sub.2 (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨e, heE, hel, rfl⟩))))))]
    exact hg.w_eq e heE hel
  · rw [he e hel, h _ (hsub (HField.mem_sub.2 (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨e, heE, hel, rfl⟩))))))]
    exact hg.z_eq e heE hel

/-- The composite with the constant embedding into an ultrapower. -/
theorem comp_cst (hg : Emb M M' A kS VS g) {ι : Type} (U : Ultrafilter ι) :
    Emb M (M'.up U) A kS VS (fun x ↦ cst U (g x)) := by
  refine ⟨(homOn_of_hom (cst U) Set.univ).comp hg.hom fun _ _ ↦ Set.mem_univ _, hg.k_le,
    hg.vert_le, hg.BS_le, hg.le, fun x hx ↦ (cst_mem_up_k U).2 (hg.k_mem x hx),
    fun x hx l hl ↦ (cst_mem_up_V U).2 (hg.V_mem x hx l hl), fun e hel ↦ ?_, fun x hx ↦ ?_,
    fun e heE hel ↦ ?_, fun e heE hel ↦ ?_⟩
  · rw [cst_mem_up_E U (e := fun l ↦ g (e l))]; exact hg.E_iff e hel
  · rw [up_y_cst, hg.y_eq x hx]
  · rw [up_w_cst, hg.w_eq e heE hel]
  · rw [up_z_cst, hg.z_eq e heE hel]

end Emb

/-! ### The constant embedding -/

section Cst

variable {G : GeneralTypeFacts} {n : ℕ} {k₀ : Subfield Ω} {M : HField n Ω} {ι : Type}
  (U : Ultrafilter ι) [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k₀]

/-- The fields `K` and `B` of the ultrapower are linearly disjoint over the field `B`. -/
theorem linDisj_cst (h : IsModel G k₀ M) :
    LinDisj (M.B.map (cst U)) (M.K.map (cst U)) (M.up U).B := by
  have h1 := (strong_cst U h).disj
  rwa [BS_cst] at h1

theorem solutionsDescend_cst (h : IsModel G k₀ M) :
    SolutionsDescend (M.up U).K (M.up U).B (M.K.map (cst U)) (M.B.map (cst U)) := by
  refine ((starClosed_cst U M).solutionsDescend h).mono ?_
  refine (HField.BS_mono (M := M.up U) (kS' := M.k.map (cst U)) (VS' := cst U '' M.vert) ?_
    ?_).trans (BS_cst U M.k M.vert).le
  · rintro _ ⟨hx, y, hy, rfl⟩
    exact ⟨y, (cst_mem_up_k U).1 hx, rfl⟩
  · rintro _ ⟨hx, y, hy, rfl⟩
    exact ⟨y, (cst_mem_up_vert U).1 hx, rfl⟩

end Cst

/-! ### Transfer -/

namespace StrongEmb

variable {G : GeneralTypeFacts} {n : ℕ} {M : HField n Ω} {M' : HField n Ω'} {E : Subfield Ω}
  {g : Ω → Ω'} {k₀ : Subfield Ω} {k₀' : Subfield Ω'} [CharZero Ω] [CharZero Ω'] [IsAlgClosed Ω]
  [IsAlgClosed k₀]

/-- The composite of `H`, the image of `E`, and of the field `B` of `M'` can be mapped into an
ultrapower of `M` in such a way that the map inverts `g` on `H` and that `B` is mapped into the
field `B` of the ultrapower. -/
theorem exists_back (h : IsModel G k₀ M) (h' : IsModel G k₀' M')
    (hg : StrongEmb G M M' E M.k M.vert g) :
    ∃ (ι : Type) (U : Ultrafilter ι) (ψ : Ω' → UP U Ω),
      HomOn ψ ((img g E ⊔ M'.B : Subfield Ω') : Set Ω') ∧ (∀ x ∈ E, ψ (g x) = cst U x) ∧
      (∀ x ∈ M'.B, ψ x ∈ (M.up U).B) := by
  obtain ⟨f, hf, hfg, hfE⟩ := hg.hom.exists_inverse
  have hkE : M.k ≤ E := hg.kS_le
  have hVE : ∀ x ∈ M.vert, x ∈ E := fun x hx ↦ hg.VS_sub hx
  have hkH : ∀ x ∈ img g M.k, x ∈ img g E := fun x hx ↦ img_mono g hkE hx
  obtain ⟨ι, U, g₁, v₁, hg₁, hg₁k, hg₁f, hv₁V, hv₁i, hv₁E, hv₁f⟩ :=
    h'.exists_embedding h (kS := img g M.k) (g := f) (VS := g '' M.vert) (v := f)
      (hf.mono hkH) (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := (hg.hom.mono hkE).mem_img.1 hx
        rw [hfg y (hkE hy)]
        exact hy) hg.strong.vert_le (by
        rintro _ ⟨y, hy, rfl⟩ l hl
        rw [hfg y (hVE y hy)]
        obtain ⟨r, hr⟩ := id hy
        have h1 : M.V l = M.V r := congrArg _ (h'.disj l r _ hl (hg.V_mem y hy r hr))
        rw [h1]
        exact hr) (by
        rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hyy
        rw [hfg y (hVE y hy), hfg y' (hVE y' hy')] at hyy
        rw [hyy]) (by
        intro e' he'
        choose e he hee using fun l ↦ (he' l).1
        obtain rfl : (fun l ↦ g (e l)) = e' := funext hee
        have h1 : (fun l ↦ f (g (e l))) = e := funext fun l ↦ hfg _ (hVE _ (he l))
        rw [h1]
        refine (hg.E_iff e fun l ↦ ⟨he l, ?_⟩).symm
        obtain ⟨r, hr⟩ := id (he l)
        have h2 : M.V l = M.V r :=
          congrArg _ (h'.disj l r _ (he' l).2 (hg.V_mem _ (he l) r hr))
        rw [h2]
        exact hr)
  obtain ⟨φ, hφ, hφk, hφv, hφe, hφB⟩ := h'.exists_homOn_B (h.up U) hg₁ (fun x _ ↦ hg₁k x) hv₁V
    hv₁i (fun e he ↦ (hv₁E e fun l ↦ h'.edge e he l).1 he)
  have hv₁g : ∀ x ∈ M.vert, v₁ (g x) = cst U x := fun x hx ↦ by
    rw [hv₁f _ ⟨x, hx, rfl⟩, hfg x (hVE x hx)]
  have hgV : ∀ x ∈ M.vert, g x ∈ M'.vert := fun x hx ↦ hg.strong.vert_le ⟨x, hx, rfl⟩
  have hgE : ∀ e ∈ M.E, (fun l ↦ g (e l)) ∈ M'.E := fun e he ↦
    (hg.E_iff e fun l ↦ ⟨h.edge_vert he l, h.edge e he l⟩).1 he
  have hBH : M'.BS (img g M.k) (g '' M.vert) ≤ img g E := hg.strong.BS_le
  have hBB : M'.BS (img g M.k) (g '' M.vert) ≤ M'.B :=
    HField.BS_le_B hg.strong.k_le hg.strong.vert_le
  have hcf : HomOn (fun x ↦ cst U (f x)) (img g E : Set Ω') :=
    (homOn_of_hom (cst U) Set.univ).comp hf fun _ _ ↦ Set.mem_univ _
  have hgen : M.sub M.k M.vert ⊆ E := Subfield.closure_le.1 hg.BS_le
  have hagree : ∀ x ∈ M'.BS (img g M.k) (g '' M.vert), cst U (f x) = φ x := by
    intro x hx
    have h1 : x ∈ Subfield.closure (g '' M.sub M.k M.vert) := by
      rw [hg.toEmb.BS_image h h', HField.BS, hg.hom.img_closure hgen] at hx
      exact hx
    refine (hcf.mono hBH).eqOn_closure (hφ.mono hBB) ?_ ?_ h1
    · rw [← hg.toEmb.sub_image h h']
      have h2 : g '' (M.k : Set Ω) ⊆ img g M.k := by
        rintro _ ⟨y, hy, rfl⟩
        exact apply_mem_img g hy
      exact (HField.sub_mono h2 subset_rfl).trans Subfield.subset_closure
    · rintro _ ⟨y, hy, rfl⟩
      rw [hfg y (hgen hy)]
      rcases HField.mem_sub.1 hy with hy | hy | ⟨v, hv, rfl⟩ | ⟨e, he, hel, rfl⟩ | ⟨e, he, hel, rfl⟩
      · rw [hφk _ (hg.k_mem y hy), hg₁f _ (apply_mem_img g hy), hfg y (hkE hy)]
      · rw [(hφv _ (hgV y hy)).1, hv₁g y hy]
      · rw [hg.y_eq v hv, (hφv _ (hgV v hv)).2, hv₁g v hv, up_y_cst]
      · rw [hg.w_eq e he hel, (hφe _ (hgE e he)).1]
        simp only [hv₁g _ (hel _)]
        rw [up_w_cst]
      · rw [hg.z_eq e he hel, (hφe _ (hgE e he)).2]
        simp only [hv₁g _ (hel _)]
        rw [up_z_cst]
  obtain ⟨ψ, hψ, hψH, hψB⟩ := hcf.glue hφ hBH hBB hagree hg.strong.disj
    (F' := M.B.map (cst U)) (A' := M.K.map (cst U)) (L' := (M.up U).B) (by
      rintro _ ⟨b, hb, rfl⟩
      refine ⟨g b, ?_, by rw [hfg b (hg.BS_le hb)]⟩
      rw [hg.toEmb.BS_image h h']
      exact apply_mem_img g hb) (fun x hx ↦ ⟨f x, hg.le (hfE x hx), rfl⟩) hφB (linDisj_cst U h)
  refine ⟨ι, U, ψ, hψ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hψH _ (apply_mem_img g hx), hfg x hx]
  · rw [hψB x hx]
    exact hφB x hx

/-- Lemma 6.4 of the paper: solutions of polynomial equations with coefficients in the image of
`E`, with some of the unknowns in the field `B` of `M'`, come from solutions in `M`. -/
theorem transfer (h : IsModel G k₀ M) (h' : IsModel G k₀' M')
    (hg : StrongEmb G M M' E M.k M.vert g) {r s q : ℕ}
    (P : Finset (MvPolynomial (Fin r ⊕ (Fin s ⊕ Fin q)) ℤ)) {a : Fin r → Ω} (ha : ∀ j, a j ∈ E)
    {u : Fin s → Ω'} {z : Fin q → Ω'} (hu : ∀ j, u j ∈ M'.B) (hz : ∀ j, z j ∈ M'.K)
    (hP : ∀ p ∈ P, aeval (Sum.elim (fun j ↦ g (a j)) (Sum.elim u z)) p = 0) :
    ∃ (u' : Fin s → Ω) (z' : Fin q → Ω), (∀ j, u' j ∈ M.B) ∧ (∀ j, z' j ∈ M.K) ∧
      ∀ p ∈ P, aeval (Sum.elim a (Sum.elim u' z')) p = 0 := by
  classical
  obtain ⟨ι, U, ψ, hψ, hψg, hψB⟩ := hg.exists_back h h'
  let L := img g E ⊔ M'.B
  have hψK : ∀ x ∈ L, ψ x ∈ (M.up U).K := by
    intro x hx
    have h1 : L = img g E ⊔ Subfield.closure (M'.B : Set Ω') := by rw [Subfield.closure_eq]
    rw [h1] at hx
    refine hψ.maps_sup_closure h1.ge (fun y hy ↦ ?_) (fun y hy ↦ (h.up U).B_le (hψB y hy)) hx
    obtain ⟨y', hy', rfl⟩ := hg.hom.mem_img.1 hy
    rw [hψg y' hy']
    exact cst_mem_prodField.2 (hg.le hy')
  -- the unknowns in `K` as rational functions of a generic point
  obtain ⟨r', d, s', α, κ, e, t, w, hgen, hS⟩ := exists_genPt L (Finset.univ.image z)
  have hzS : ∀ j, z j ∈ ((Finset.univ.image z : Finset Ω') : Set Ω') := fun j ↦
    Finset.mem_image_of_mem z (Finset.mem_univ j)
  have hle : L ⊔ Subfield.closure (insert w (Set.range t)) ≤ M'.K := by
    rw [hS]
    refine sup_closure_le.2 ⟨hg.strong.adm.1, fun x hx ↦ ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact hz j
  have hA := GeneralTypeCore.admHyp_of_adm hgen (hg.strong.adm.of_le le_sup_left hle)
  have hA' : G.AdmHyp α κ (fun j ↦ ψ (e j)) := (GeneralTypeCore.admHyp_map hψ hgen.coef).2 hA
  obtain ⟨δ, hδ, hspec⟩ := hgen.exists_spec (Finset.univ.image z) (by
    intro x hx
    rw [hS]
    exact mem_sup_closure hx)
  obtain ⟨t', w', ht', hw', h0, hδ'⟩ := (h.up U).exists_point hgen.pos
    (fun j ↦ hψK _ (hgen.coef j)) hA' (δ := MvPolynomial.map hψ.toFieldHom δ)
    (fun h1 ↦ hδ ((map_eq_zero_iff _ (map_injective _ hψ.toFieldHom.injective)).1 h1)) (fun m ↦ by
      rw [coeff_map]
      exact hψK _ (δ.coeff m).2)
  rw [eval_map] at hδ'
  obtain ⟨R, θ, hθ, hLR, -, -, hZR, hθL, -, -, hθK⟩ := hspec ψ hψ t' w' h0 hδ'
  have hθK' := hθK (M.up U).K hψK ht' hw'
  have hgL : ∀ j, g (a j) ∈ L := fun j ↦ (le_sup_left : img g E ≤ L) (apply_mem_img g (ha j))
  have huL : ∀ j, u j ∈ L := fun j ↦ (le_sup_right : M'.B ≤ L) (hu j)
  have hzR : ∀ j, z j ∈ R := fun j ↦ hZR (hzS j)
  obtain ⟨u₂, z₂, hu₂, hz₂, hP₂⟩ := solutionsDescend_cst U h r s q P (fun j ↦ cst U (a j))
    (fun j ↦ θ (u j)) (fun j ↦ θ (z j)) (fun j ↦ ⟨a j, hg.le (ha j), rfl⟩) (fun j ↦ by
      rw [hθL _ (huL j)]
      exact hψB _ (hu j)) (fun j ↦ hθK' _ (hzR j)) (fun p hp ↦ by
      have h1 := hθ.aeval_eq (x := Sum.elim (fun j ↦ g (a j)) (Sum.elim u z)) (by
        rintro (j | j | j)
        · exact hLR (hgL j)
        · exact hLR (huL j)
        · exact hzR j) p
      rw [hP p hp, hθ.zero] at h1
      rw [← h1]
      congr 2
      funext j
      rcases j with j | j | j
      · exact ((hθL _ (hgL j)).trans (hψg _ (ha j))).symm
      · rfl
      · rfl)
  choose u' hu' huu using hu₂
  choose z' hz' hzz using hz₂
  refine ⟨u', z', hu', hz', fun p hp ↦ ?_⟩
  have h1 := hP₂ p hp
  have h2 : Sum.elim (fun j ↦ cst U (a j)) (Sum.elim u₂ z₂) =
      fun j ↦ cst U (Sum.elim a (Sum.elim u' z') j) := by
    funext j
    rcases j with j | j | j
    · rfl
    · exact (huu j).symm
    · exact (hzz j).symm
  rw [h2, aeval_hom] at h1
  exact (map_eq_zero (cst U)).1 h1

end StrongEmb

end P0096
