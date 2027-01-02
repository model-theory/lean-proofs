module

public import Formalized.P0096.Down
public import Formalized.P0096.Transfer

/-!
# P0096: isomorphisms of strong pairs

Step 4 in the proof that the field is `n`-dependent (Section 7 of the paper on P0096): an
isomorphism between the pairs that belong to two sets `V₁` and `V₂` and the identity on a
substructure `P` have a common extension to the pairs that belong to `V₁ ∪ P` and `V₂ ∪ P`, if it
respects edges that have vertices in `V₁` and in `P`.

## Main statements

* `P0096.exists_transport_emb`: an embedding between the germs of functions of two maps with the
  same image of the ultrafilter.
* `P0096.exists_extend_id`: the common extension.
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter

section

variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {n : ℕ} {M : HField n Ω} {M' : HField n Ω'}
  {G : GeneralTypeFacts} {k₀ : Subfield Ω} {k₀' : Subfield Ω'}

/-- Restriction to a smaller pair. -/
theorem Emb.restrict {A kS A' kS' : Subfield Ω} {VS VS' : Set Ω} {g : Ω → Ω'}
    (hg : Emb M M' A kS VS g) (hA : A' ≤ A) (hk : kS' ≤ kS) (hV : VS' ⊆ VS)
    (hB : M.BS kS' VS' ≤ A') : Emb M M' A' kS' VS' g :=
  ⟨hg.hom.mono hA, hk.trans hg.k_le, hV.trans hg.vert_le, hB, hA.trans hg.le,
    fun x hx ↦ hg.k_mem x (hk hx), fun x hx ↦ hg.V_mem x (hV hx),
    fun e he ↦ hg.E_iff e fun l ↦ ⟨hV (he l).1, (he l).2⟩, fun x hx ↦ hg.y_eq x (hV hx),
    fun e he hel ↦ hg.w_eq e he fun l ↦ hV (hel l), fun e he hel ↦ hg.z_eq e he fun l ↦ hV (hel l)⟩

/-- A homomorphism that respects constants, vertices and edges maps the field that they generate
into the field `B`. -/
theorem IsModel.maps_BS (h' : IsModel G k₀' M') {kS : Subfield Ω} {VS : Set Ω} {ψ : Ω → Ω'}
    (hψ : HomOn ψ (M.BS kS VS : Set Ω)) (hk : ∀ x ∈ kS, ψ x ∈ M'.k)
    (hv : ∀ x ∈ VS, ψ x ∈ M'.vert ∧ ψ (M.y x) = M'.y (ψ x))
    (he : ∀ e ∈ M.E, (∀ l, e l ∈ VS) → (fun l ↦ ψ (e l)) ∈ M'.E ∧
      ψ (M.w e) = M'.w (fun l ↦ ψ (e l)) ∧ ψ (M.z e) = M'.z fun l ↦ ψ (e l)) :
    ∀ x ∈ M.BS kS VS, ψ x ∈ M'.B := by
  intro x hx
  refine (Subfield.closure_mono ?_) (hψ.mem_closure Subfield.subset_closure hx)
  rintro _ ⟨y, hy, rfl⟩
  refine HField.mem_sub.2 ?_
  rcases HField.mem_sub.1 hy with hy | hy | ⟨v, hv', rfl⟩ | ⟨e, heE, hel, rfl⟩ |
    ⟨e, heE, hel, rfl⟩
  · exact Or.inl (hk y hy)
  · exact Or.inr (Or.inl (hv y hy).1)
  · exact Or.inr (Or.inr (Or.inl ⟨_, (hv v hv').1, (hv v hv').2.symm⟩))
  · obtain ⟨h1, h2, -⟩ := he e heE hel
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h1, h'.edge_vert h1, h2.symm⟩)))
  · obtain ⟨h1, -, h2⟩ := he e heE hel
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, h1, h'.edge_vert h1, h2.symm⟩)))

/-- The images of the pair that belongs to a set. -/
theorem Emb.img_cOf {D : HField n Ω} (h : IsModel G k₀ D) {V V₁ : Set Ω} {g : Ω → Ω}
    (hg : Emb D D (cOf D V) (kOf D V) (V ∩ D.vert) g) (hV : g '' V = V₁)
    (hk : ∀ x ∈ V, g x ∈ D.k ↔ x ∈ D.k) (hv : ∀ x ∈ V, g x ∈ D.vert ↔ x ∈ D.vert) :
    img g (cOf D V) = cOf D V₁ ∧ img g (kOf D V) = kOf D V₁ ∧
      g '' (V ∩ D.vert) = V₁ ∩ D.vert := by
  have him : ∀ S : Set Ω, (∀ x ∈ V, g x ∈ S ↔ x ∈ S) → g '' (V ∩ S) = V₁ ∩ S := by
    intro S hS
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
      exact ⟨hV ▸ ⟨x, hx, rfl⟩, (hS x hx).2 hxS⟩
    · rintro ⟨hy, hyS⟩
      rw [← hV] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, ⟨hx, (hS x hx).1 hyS⟩, rfl⟩
  have hVC : V ⊆ cOf D V :=
    Subfield.subset_closure.trans (le_sup_left : Subfield.closure V ≤ cOf D V)
  have h1 : img g (kOf D V) = kOf D V₁ := by
    rw [kOf, kOf, hg.hom.img_closure (Set.inter_subset_left.trans hVC), him _ hk]
  have h2 := him _ hv
  refine ⟨?_, h1, h2⟩
  have h3 := hg.BS_image h h
  have h4 := hg.hom
  rw [cOf] at h4
  rw [cOf, cOf, h4.img_sup, hg.hom.img_closure hVC, hV, ← h3, h1, h2]

theorem Emb.strongEmb {D : HField n Ω} (h : IsModel G k₀ D) {V V₁ : Set Ω} {g : Ω → Ω}
    (hg : Emb D D (cOf D V) (kOf D V) (V ∩ D.vert) g) (hV : g '' V = V₁)
    (hk : ∀ x ∈ V, g x ∈ D.k ↔ x ∈ D.k) (hv : ∀ x ∈ V, g x ∈ D.vert ↔ x ∈ D.vert)
    (hS : StrongSet G D V₁) :
    StrongEmb G D D (cOf D V) (kOf D V) (V ∩ D.vert) g := by
  obtain ⟨h1, h2, h3⟩ := hg.img_cOf h hV hk hv
  refine ⟨hg, ?_⟩
  rw [h1, h2, h3]
  exact hS

theorem homOn_id (S : Set Ω) : HomOn (fun x : Ω ↦ x) S :=
  ⟨rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

theorem kOf_union (D : HField n Ω) (V : Set Ω) (P : Subfield Ω) :
    kOf D (V ∪ P) = kOf D P ⊔ kOf D V := by
  rw [kOf, Set.union_inter_distrib_right, Subfield.closure_union, sup_comm]
  rfl

/-- An isomorphism between the pairs that belong to `V₁` and `V₂` and the identity on `P` have a
common extension, if all pairs are strong, the necessary linear disjointness holds, and the map
respects the edges between elements of `V₁` and `P`. -/
theorem exists_extend_id [CharZero Ω] {D : HField n Ω} (h : IsModel G k₀ D) {V₁ V₂ : Set Ω}
    {P : Subfield Ω} {σ : Ω → Ω} (hσ : Emb D D (cOf D V₁) (kOf D V₁) (V₁ ∩ D.vert) σ)
    (hσV : σ '' V₁ = V₂) (hσk : ∀ x ∈ V₁, σ x ∈ D.k ↔ x ∈ D.k)
    (hσv : ∀ x ∈ V₁, ∀ l, σ x ∈ D.V l ↔ x ∈ D.V l) (hfix : ∀ x ∈ V₁, x ∈ P → σ x = x)
    (hinter : V₁ ∩ P = V₂ ∩ P) (hS₁ : StrongSet G D V₁) (hS₂ : StrongSet G D V₂)
    (hP₁ : LinDisj (baseOf D P (V₁ ∩ P)) P (Subfield.closure V₁ ⊔ D.B))
    (hP₂ : LinDisj (baseOf D P (V₂ ∩ P)) P (Subfield.closure V₂ ⊔ D.B))
    (hk₁ : LinDisj (kOf D (V₁ ∩ P)) (kOf D P) (kOf D V₁))
    (hk₂ : LinDisj (kOf D (V₂ ∩ P)) (kOf D P) (kOf D V₂))
    (hS₁P : StrongSet G D (V₁ ∪ P)) (hS₂P : StrongSet G D (V₂ ∪ P))
    (hPB : D.BS (D.k ⊓ P) (D.vert ∩ P) ≤ P)
    (hE : ∀ ϑ : Ω → Ω, (∀ x ∈ V₁, ϑ x = σ x) → (∀ x ∈ P, ϑ x = x) →
      ∀ e : Fin n → Ω, (∀ l, e l ∈ V₁ ∪ P) → (e ∈ D.E ↔ (fun l ↦ ϑ (e l)) ∈ D.E)) :
    ∃ g, StrongEmb G D D (cOf D (V₁ ∪ P)) (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert) g ∧
      (∀ x ∈ V₁, g x = σ x) ∧ ∀ x ∈ P, g x = x := by
  classical
  let ϑ : Ω → Ω := fun x ↦ if x ∈ P then x else σ x
  have hϑP : ∀ x ∈ P, ϑ x = x := fun x hx ↦ by simp only [ϑ, hx, ite_true]
  have hϑ₁ : ∀ x ∈ V₁, ϑ x = σ x := by
    intro x hx
    by_cases hxP : x ∈ P
    · rw [hϑP x hxP, hfix x hx hxP]
    · simp only [ϑ, hxP, ite_false]
  have hVC : V₁ ⊆ cOf D V₁ :=
    Subfield.subset_closure.trans (le_sup_left : Subfield.closure V₁ ≤ cOf D V₁)
  have hσ₂ : ∀ x ∈ V₁, σ x ∈ V₂ := fun x hx ↦ hσV ▸ ⟨x, hx, rfl⟩
  have hσv' : ∀ x ∈ V₁, σ x ∈ D.vert ↔ x ∈ D.vert := fun x hx ↦
    ⟨fun ⟨l, hl⟩ ↦ ⟨l, (hσv x hx l).1 hl⟩, fun ⟨l, hl⟩ ↦ ⟨l, (hσv x hx l).2 hl⟩⟩
  obtain ⟨him₁, him₂, him₃⟩ := hσ.img_cOf h hσV hσk hσv'
  have hkC : kOf D V₁ ≤ cOf D V₁ := hσ.kS_le
  -- the constants
  have hagree₁ : ∀ x ∈ kOf D (V₁ ∩ P), x = σ x := by
    intro x hx
    refine (homOn_id (kOf D V₁ : Set Ω)).eqOn_closure (hσ.hom.mono hkC) ?_ (fun y hy ↦ ?_) hx
    · exact fun y hy ↦ Subfield.subset_closure ⟨hy.1.1, hy.2⟩
    · exact (hfix y hy.1.1 hy.1.2).symm
  obtain ⟨τ, hτ, hτP, hτ₁⟩ := (homOn_id (kOf D P : Set Ω)).glue (hσ.hom.mono hkC)
    (kOf_mono D Set.inter_subset_right) (kOf_mono D Set.inter_subset_left) hagree₁ hk₁
    (F' := kOf D (V₁ ∩ P)) (A' := kOf D P) (L' := kOf D V₂) (fun y hy ↦ ⟨y, hy, rfl⟩)
    (fun x hx ↦ hx) (fun x hx ↦ him₂ ▸ apply_mem_img σ hx) (by rw [hinter]; exact hk₂)
  rw [← kOf_union] at hτ
  have hkP : kOf D P ≤ kOf D (V₁ ∪ P) := kOf_mono D Set.subset_union_right
  have hkV : kOf D V₁ ≤ kOf D (V₁ ∪ P) := kOf_mono D Set.subset_union_left
  have hτk : ∀ x ∈ kOf D (V₁ ∪ P), τ x ∈ D.k := by
    intro x hx
    refine (Subfield.closure_le.2 ?_) (hτ.mem_closure Subfield.subset_closure hx)
    rintro _ ⟨y, ⟨hy | hy, hyk⟩, rfl⟩
    · rw [hτ₁ y (Subfield.subset_closure ⟨hy, hyk⟩)]
      exact (hσk y hy).2 hyk
    · rw [hτP y (Subfield.subset_closure ⟨hy, hyk⟩)]
      exact hyk
  -- the vertices
  have hinj : Set.InjOn ϑ (V₁ ∪ P) := by
    have h1 : ∀ x ∈ V₁, ∀ y ∈ P, σ x = y → x = y := by
      intro x hx y hy hxy
      have h2 : y ∈ V₁ ∩ P := by
        rw [hinter]
        exact ⟨hxy ▸ hσ₂ x hx, hy⟩
      refine hσ.hom.injOn (hVC hx) (hVC h2.1) ?_
      rw [hxy, hfix y h2.1 hy]
    rintro x (hx | hx) y (hy | hy) hxy
    · rw [hϑ₁ x hx, hϑ₁ y hy] at hxy
      exact hσ.hom.injOn (hVC hx) (hVC hy) hxy
    · rw [hϑ₁ x hx, hϑP y hy] at hxy
      exact h1 x hx y hy hxy
    · rw [hϑP x hx, hϑ₁ y hy] at hxy
      exact (h1 y hy x hx hxy.symm).symm
    · rwa [hϑP x hx, hϑP y hy] at hxy
  have hϑV : ∀ x ∈ V₁ ∪ P, ∀ l, ϑ x ∈ D.V l ↔ x ∈ D.V l := by
    rintro x (hx | hx) l
    · rw [hϑ₁ x hx]
      exact hσv x hx l
    · rw [hϑP x hx]
  obtain ⟨ψ, hψ, hψk, hψv, hψe⟩ := h.exists_homOn_sub h (kS := kOf D (V₁ ∪ P))
    (VS := (V₁ ∪ P) ∩ D.vert) (kOf_le D _) Set.inter_subset_right hτ hτk (v := ϑ)
    (fun x hx l ↦ (hϑV x hx.1 l).2) (hinj.mono Set.inter_subset_left)
    (fun e he hel ↦ (hE ϑ hϑ₁ hϑP e fun l ↦ (hel l).1).1 he)
  change HomOn ψ (D.BS (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert) : Set Ω) at hψ
  have hψe' : ∀ e : Fin n → Ω, (∀ l, e l ∈ (V₁ ∪ P) ∩ D.vert) →
      (fun l ↦ ψ (e l)) = fun l ↦ ϑ (e l) := fun e hel ↦ funext fun l ↦ (hψv _ (hel l)).1
  have hψB : ∀ x ∈ D.BS (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert), ψ x ∈ D.B := by
    refine h.maps_BS hψ (fun x hx ↦ ?_) (fun x hx ↦ ?_) fun e he hel ↦ ?_
    · rw [hψk x hx]
      exact hτk x hx
    · obtain ⟨l, hl⟩ := id hx.2
      rw [(hψv x hx).1]
      exact ⟨⟨l, (hϑV x hx.1 l).2 hl⟩, (hψv x hx).2⟩
    · rw [hψe' e hel]
      exact ⟨(hE ϑ hϑ₁ hϑP e fun l ↦ (hel l).1).1 he, hψe e he hel⟩
  have hBB : D.BS (kOf D V₁) (V₁ ∩ D.vert) ≤ D.BS (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert) :=
    HField.BS_mono hkV (Set.inter_subset_inter_left _ Set.subset_union_left)
  have hBPB : D.BS (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert) ≤ D.B :=
    HField.BS_le_B (kOf_le D _) Set.inter_subset_right
  have hVl : ∀ x ∈ V₁ ∩ D.vert, x ∈ (V₁ ∪ P) ∩ D.vert := fun x hx ↦ ⟨Or.inl hx.1, hx.2⟩
  have hagree₂ : ∀ x ∈ D.BS (kOf D V₁) (V₁ ∩ D.vert), σ x = ψ x := by
    intro x hx
    refine (hσ.hom.mono hσ.BS_le).eqOn_closure (hψ.mono hBB) Subfield.subset_closure
      (fun y hy ↦ ?_) hx
    rcases HField.mem_sub.1 hy with hy | hy | ⟨v, hv, rfl⟩ | ⟨e, he, hel, rfl⟩ | ⟨e, he, hel, rfl⟩
    · rw [hψk y (hkV hy), hτ₁ y hy]
    · rw [(hψv y (hVl y hy)).1, hϑ₁ y hy.1]
    · rw [hσ.y_eq v hv, (hψv v (hVl v hv)).2, hϑ₁ v hv.1]
    · rw [hσ.w_eq e he hel, (hψe e he fun l ↦ hVl _ (hel l)).1]
      simp only [hϑ₁ _ (hel _).1]
    · rw [hσ.z_eq e he hel, (hψe e he fun l ↦ hVl _ (hel l)).2]
      simp only [hϑ₁ _ (hel _).1]
  -- the first common extension
  obtain ⟨g₁, hg₁, hg₁σ, hg₁ψ⟩ := hσ.hom.glue hψ hσ.BS_le hBB hagree₂ (hS₁.disj.mono_right hBPB)
    (F' := D.BS (kOf D V₂) (V₂ ∩ D.vert)) (A' := cOf D V₂) (L' := D.B) (by
      intro y hy
      rw [← him₂, ← him₃, hσ.BS_image h h] at hy
      exact (hσ.hom.mono hσ.BS_le).mem_img.1 hy)
    (fun x hx ↦ him₁ ▸ apply_mem_img σ hx) hψB hS₂.disj
  -- the second common extension
  have hLB : cOf D V₁ ⊔ D.BS (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert) ≤
      Subfield.closure V₁ ⊔ D.B := by
    rw [← cOf_sup_B]
    exact sup_le_sup_left hBPB _
  have hkPP : D.k ⊓ P ≤ kOf D (V₁ ∪ P) := by
    rw [← kOf_coe]
    exact hkP
  have hvP : D.vert ∩ P ⊆ (V₁ ∪ P) ∩ D.vert := fun x hx ↦ ⟨Or.inr hx.2, hx.1⟩
  have hbase : baseOf D P (V₁ ∩ P) =
      Subfield.closure ((V₁ ∩ P) ∪ D.sub (D.k ⊓ P : Subfield Ω) (D.vert ∩ P)) := by
    rw [Subfield.closure_union]
    rfl
  have hFP : baseOf D P (V₁ ∩ P) ≤ P := sup_le (Subfield.closure_le.2 Set.inter_subset_right) hPB
  have hFL : baseOf D P (V₁ ∩ P) ≤
      cOf D V₁ ⊔ D.BS (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert) :=
    sup_le_sup ((Subfield.closure_mono Set.inter_subset_left).trans le_sup_left)
      (HField.BS_mono hkPP hvP)
  have hagree₃ : ∀ x ∈ baseOf D P (V₁ ∩ P), x = g₁ x := by
    intro x hx
    rw [hbase] at hx hFL
    refine (homOn_id _).eqOn_closure (hg₁.mono hFL) Subfield.subset_closure (fun y hy ↦ ?_) hx
    have hsub : D.sub (D.k ⊓ P : Subfield Ω) (D.vert ∩ P) ⊆
        D.sub (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert) := HField.sub_mono hkPP hvP
    rcases hy with hy | hy
    · change y = g₁ y
      rw [hg₁σ y (hVC hy.1), hfix y hy.1 hy.2]
    · change y = g₁ y
      rw [hg₁ψ y (Subfield.subset_closure (hsub hy))]
      rcases HField.mem_sub.1 hy with hy | hy | ⟨v, hv, rfl⟩ | ⟨e, he, hel, rfl⟩ |
        ⟨e, he, hel, rfl⟩
      · rw [hψk y (hkPP hy), hτP y (Subfield.subset_closure ⟨hy.2, hy.1⟩)]
      · rw [(hψv y (hvP hy)).1, hϑP y hy.2]
      · rw [(hψv v (hvP hv)).2, hϑP v hv.2]
      · rw [(hψe e he fun l ↦ hvP (hel l)).1]
        simp only [hϑP _ (hel _).2]
      · rw [(hψe e he fun l ↦ hvP (hel l)).2]
        simp only [hϑP _ (hel _).2]
  obtain ⟨g, hg, hgP, hgg⟩ := (homOn_id (P : Set Ω)).glue hg₁ hFP hFL hagree₃
    (hP₁.mono_right hLB) (F' := baseOf D P (V₁ ∩ P)) (A' := P)
    (L' := Subfield.closure V₂ ⊔ D.B) (fun y hy ↦ ⟨y, hy, rfl⟩) (fun x hx ↦ hx) (by
      intro x hx
      have h1 : img g₁ (cOf D V₁ ⊔ D.BS (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert)) ≤
          Subfield.closure V₂ ⊔ D.B := by
        rw [hg₁.img_sup, ← cOf_sup_B, img_congr hg₁σ, him₁]
        refine sup_le_sup_left (img_le fun y hy ↦ ?_) _
        rw [hg₁ψ y hy]
        exact hψB y hy
      exact h1 (apply_mem_img g₁ hx)) (by rw [hinter]; exact hP₂)
  have hdom : P ⊔ (cOf D V₁ ⊔ D.BS (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert)) = cOf D (V₁ ∪ P) := by
    rw [cOf, cOf, sup_assoc (Subfield.closure V₁), sup_eq_right.2 hBB, ← sup_assoc,
      Subfield.closure_union, Subfield.closure_eq, sup_comm P]
  rw [hdom] at hg
  have hgσ : ∀ x ∈ V₁, g x = σ x := fun x hx ↦ by
    rw [hgg x ((le_sup_left : cOf D V₁ ≤ _) (hVC hx)), hg₁σ x (hVC hx)]
  have hgψ : ∀ x ∈ D.BS (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert), g x = ψ x := fun x hx ↦ by
    rw [hgg x ((le_sup_right : D.BS (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert) ≤ _) hx), hg₁ψ x hx]
  have hgϑ : ∀ x ∈ V₁ ∪ P, g x = ϑ x := by
    rintro x (hx | hx)
    · rw [hgσ x hx, hϑ₁ x hx]
    · rw [hgP x hx, hϑP x hx]
  have hsub : D.sub (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert) ⊆
      D.BS (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert) := Subfield.subset_closure
  have hemb : Emb D D (cOf D (V₁ ∪ P)) (kOf D (V₁ ∪ P)) ((V₁ ∪ P) ∩ D.vert) g := by
    refine ⟨hg, kOf_le D _, Set.inter_subset_right, le_sup_right, hS₁P.le, fun x hx ↦ ?_,
      fun x hx l hl ↦ ?_, fun e hel ↦ ?_, fun x hx ↦ ?_, fun e he hel ↦ ?_, fun e he hel ↦ ?_⟩
    · rw [hgψ x (hsub (HField.mem_sub.2 (Or.inl hx))), hψk x hx]
      exact hτk x hx
    · rw [hgϑ x hx.1]
      exact (hϑV x hx.1 l).2 hl
    · simp only [hgϑ _ (hel _).1.1]
      exact hE ϑ hϑ₁ hϑP e fun l ↦ (hel l).1.1
    · rw [hgψ _ (hsub (HField.mem_sub.2 (Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩))))), (hψv x hx).2,
        hgϑ x hx.1]
    · rw [hgψ _ (hsub (HField.mem_sub.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hel, rfl⟩)))))),
        (hψe e he hel).1]
      simp only [hgϑ _ (hel _).1]
    · rw [hgψ _ (hsub (HField.mem_sub.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, hel, rfl⟩)))))),
        (hψe e he hel).2]
      simp only [hgϑ _ (hel _).1]
  refine ⟨g, hemb.strongEmb h ?_ ?_ ?_ hS₂P, hgσ, hgP⟩
  · rw [Set.image_union, Set.image_congr hgσ, hσV, Set.image_congr hgP, Set.image_id']
  · rintro x (hx | hx)
    · rw [hgσ x hx]
      exact hσk x hx
    · rw [hgP x hx]
  · rintro x (hx | hx)
    · rw [hgσ x hx]
      exact hσv' x hx
    · rw [hgP x hx]

end

/-! ### Transport along maps -/

section Transport

variable {ι Ω β : Type} [Field Ω] {U : Ultrafilter ι} {n : ℕ} {M : HField n Ω}
  {G : GeneralTypeFacts} {k₀ : Subfield Ω}

/-- If two maps have the same image of the ultrafilter, then the map that sends the germ of a
function of the first map to the germ of the same function of the second map respects the whole
structure. -/
theorem exists_transport_emb (h : IsModel G k₀ M) {π π' : ι → β} (hπ : U.map π = U.map π') :
    ∃ σ : UP U Ω → UP U Ω,
      (∀ g : β → Ω, σ (germ U fun i ↦ g (π i)) = germ U fun i ↦ g (π' i)) ∧
      Emb (M.up U) (M.up U) (funField U M.K π) ((M.up U).k ⊓ funField U M.K π)
        ((M.up U).vert ∩ funField U M.K π) σ ∧
      (∀ (S : Set Ω), ∀ x ∈ funField U M.K π,
        σ x ∈ prodSet U (fun _ ↦ S) ↔ x ∈ prodSet U fun _ ↦ S) ∧
      ∀ e : Fin n → UP U Ω, (∀ l, e l ∈ funField U M.K π) →
        (e ∈ (M.up U).E ↔ (fun l ↦ σ (e l)) ∈ (M.up U).E) := by
  obtain ⟨σ, hσ⟩ := exists_transport Ω hπ
  have hS : ∀ (S : Set Ω), ∀ x ∈ funField U M.K π,
      (σ x ∈ prodSet U (fun _ ↦ S) ↔ x ∈ prodSet U fun _ ↦ S) := by
    rintro S _ ⟨g, hg, rfl⟩
    rw [hσ, germ_mem_prodSet, germ_mem_prodSet]
    exact (eventually_congr_map hπ fun b ↦ g b ∈ S).symm
  have hE : ∀ e : Fin n → UP U Ω, (∀ l, e l ∈ funField U M.K π) →
      (e ∈ (M.up U).E ↔ (fun l ↦ σ (e l)) ∈ (M.up U).E) := by
    intro e he
    choose g hg hge using he
    obtain rfl : (fun l ↦ germ U fun i ↦ g l (π i)) = e := funext hge
    simp only [hσ]
    rw [HField.mem_up_E, HField.mem_up_E]
    exact eventually_congr_map hπ fun b ↦ (fun l ↦ g l b) ∈ M.E
  refine ⟨σ, hσ, ⟨⟨?_, ?_, ?_⟩, inf_le_left, Set.inter_subset_left, ?_, funField_le π, ?_, ?_,
    fun e he ↦ hE e fun l ↦ (he l).1.2, ?_, ?_, ?_⟩, hS, hE⟩
  · rw [← map_one (germ U)]
    exact hσ fun _ ↦ 1
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    rw [hσ, hσ]
    refine (congrArg σ (map_add (germ U) (fun i ↦ f (π i)) fun i ↦ g (π i)).symm).trans ?_
    exact (hσ fun b ↦ f b + g b).trans (map_add (germ U) (fun i ↦ f (π' i)) fun i ↦ g (π' i))
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    rw [hσ, hσ]
    refine (congrArg σ (map_mul (germ U) (fun i ↦ f (π i)) fun i ↦ g (π i)).symm).trans ?_
    exact (hσ fun b ↦ f b * g b).trans (map_mul (germ U) (fun i ↦ f (π' i)) fun i ↦ g (π' i))
  · exact (starClosed_funField M π).BS_le h
  · exact fun x hx ↦ (hS M.k x hx.2).2 hx.1
  · exact fun x hx l hl ↦ (hS (M.V l) x hx.2).2 hl
  · rintro _ ⟨-, f, hf, rfl⟩
    rw [hσ, HField.up_y, HField.up_y]
    exact hσ fun b ↦ M.y (f b)
  · intro e he hel
    choose f hf hfe using fun l ↦ (hel l).2
    obtain rfl : (fun l ↦ germ U fun i ↦ f l (π i)) = e := funext hfe
    simp only [hσ]
    rw [HField.up_w, HField.up_w]
    exact hσ fun b ↦ M.w fun l ↦ f l b
  · intro e he hel
    choose f hf hfe using fun l ↦ (hel l).2
    obtain rfl : (fun l ↦ germ U fun i ↦ f l (π i)) = e := funext hfe
    simp only [hσ]
    rw [HField.up_z, HField.up_z]
    exact hσ fun b ↦ M.z fun l ↦ f l b

end Transport

end P0096
