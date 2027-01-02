module

public import Formalized.P0096.Transfer

/-!
# P0096: extension of embeddings with strong images

Lemma 6.5 of the paper on P0096: let `(A, S)` be a strong pair in `M`, and let `g` be an embedding
of it into `M'` with a strong image. Then, after the passage to an ultrapower of `M'`, the
embedding extends to all of `M`, again with a strong image. In this form the lemma needs no
saturated structures.

The proof has two steps. In the first step all constants and all vertices are added. In the second
step the ultrapower is formed with an index set of finite sets of conditions. Finitely many elements
can be added by means of a generic point of a hypersurface (Lemma 5.5), and the transfer of
existential formulas (Lemma 6.4) gives the conditions that make the image strong.

## Main statements

* `P0096.StrongEmb.symm`: the inverse of an embedding with a strong image.
* `P0096.StrongEmb.extend_base` and `P0096.StrongEmb.extend_field`: the two steps.
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter

variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {G : GeneralTypeFacts} {n : ℕ} {M : HField n Ω}
  {M' : HField n Ω'} {A kS : Subfield Ω} {VS : Set Ω} {g : Ω → Ω'} {k₀ : Subfield Ω}
  {k₀' : Subfield Ω'}

theorem img_img {f : Ω' → Ω} (hf : ∀ x ∈ A, f (g x) = x) (hg : HomOn g (A : Set Ω))
    {F : Subfield Ω} (hF : F ≤ A) : img f (img g F) = F := by
  apply le_antisymm
  · refine img_le fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := (hg.mono hF).mem_img.1 hy
    rw [hf x (hF hx)]
    exact hx
  · intro x hx
    rw [← hf x (hF hx)]
    exact apply_mem_img f (apply_mem_img g hx)

/-- The inverse of an embedding. -/
theorem StrongEmb.symm (h' : IsModel G k₀' M') (hS : Strong G M A kS VS)
    (hg : StrongEmb G M M' A kS VS g) :
    ∃ f : Ω' → Ω, StrongEmb G M' M (img g A) (img g kS) (g '' VS) f ∧ ∀ x ∈ A, f (g x) = x := by
  obtain ⟨f, hf, hfg, hfE⟩ := hg.hom.exists_inverse
  have hV : ∀ x ∈ VS, f (g x) = x := fun x hx ↦ hfg x (hg.VS_sub hx)
  have hsub : M.sub kS VS ⊆ A := Subfield.closure_le.1 hg.BS_le
  have hsort : ∀ x ∈ VS, ∀ l, g x ∈ M'.V l → x ∈ M.V l := by
    intro x hx l hl
    obtain ⟨r, hr⟩ := hg.vert_le hx
    have h1 : M.V l = M.V r := congrArg _ (h'.disj l r _ hl (hg.V_mem x hx r hr))
    rw [h1]
    exact hr
  have hedge : ∀ e' : Fin n → Ω', (∀ l, e' l ∈ g '' VS) →
      ∃ e : Fin n → Ω, (∀ l, e l ∈ VS) ∧ (fun l ↦ g (e l)) = e' ∧ (fun l ↦ f (e' l)) = e := by
    intro e' hel
    choose e he hee using hel
    obtain rfl : (fun l ↦ g (e l)) = e' := funext hee
    exact ⟨e, he, rfl, funext fun l ↦ hV _ (he l)⟩
  have hE : ∀ e : Fin n → Ω, (∀ l, e l ∈ VS) → (fun l ↦ g (e l)) ∈ M'.E → e ∈ M.E :=
    fun e he heE ↦ (hg.E_iff e fun l ↦ ⟨he l, hsort _ (he l) l (h'.edge _ heE l)⟩).2 heE
  refine ⟨f, ⟨⟨hf, hg.strong.k_le, hg.strong.vert_le, hg.strong.BS_le, hg.strong.le,
    fun y hy ↦ ?_, ?_, fun e' he' ↦ ?_, ?_, fun e' he' hel ↦ ?_, fun e' he' hel ↦ ?_⟩, ?_⟩, hfg⟩
  · obtain ⟨x, hx, rfl⟩ := (hg.hom.mono hg.kS_le).mem_img.1 hy
    rw [hfg x (hg.kS_le hx)]
    exact hg.k_le hx
  · rintro _ ⟨x, hx, rfl⟩ l hl
    rw [hV x hx]
    exact hsort x hx l hl
  · obtain ⟨e, he, rfl, hfe⟩ := hedge e' fun l ↦ (he' l).1
    rw [hfe]
    exact (hg.E_iff e fun l ↦ ⟨he l, hsort _ (he l) l (he' l).2⟩).symm
  · rintro _ ⟨x, hx, rfl⟩
    rw [hV x hx, ← hg.y_eq x hx]
    exact hfg _ (hsub (HField.mem_sub.2 (Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩)))))
  · obtain ⟨e, he, rfl, hfe⟩ := hedge e' hel
    have heE := hE e he he'
    rw [hfe, ← hg.w_eq e heE he]
    exact hfg _ (hsub (HField.mem_sub.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, heE, he, rfl⟩))))))
  · obtain ⟨e, he, rfl, hfe⟩ := hedge e' hel
    have heE := hE e he he'
    rw [hfe, ← hg.z_eq e heE he]
    exact hfg _ (hsub (HField.mem_sub.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, heE, he, rfl⟩))))))
  · rw [img_img hfg hg.hom le_rfl, img_img hfg hg.hom hg.kS_le]
    have h1 : f '' (g '' VS) = VS := by
      rw [← Set.image_comp]
      exact (Set.image_congr hV).trans (Set.image_id' VS)
    rwa [h1]

variable [CharZero Ω] [CharZero Ω'] [IsAlgClosed Ω'] [IsAlgClosed k₀']

/-- The first step: the embedding extends to all constants and all vertices. -/
theorem StrongEmb.extend_base (h : IsModel G k₀ M) (h' : IsModel G k₀' M')
    (hS : Strong G M A kS VS) (hg : StrongEmb G M M' A kS VS g) :
    ∃ (ι : Type) (U : Ultrafilter ι) (ψ : Ω → UP U Ω'),
      StrongEmb G M (M'.up U) (A ⊔ M.B) M.k M.vert ψ ∧ ∀ x ∈ A, ψ x = cst U (g x) := by
  have hsub : M.sub kS VS ⊆ A := Subfield.closure_le.1 hg.BS_le
  obtain ⟨ι, U, g₁, v₁, hg₁, hg₁k, hg₁f, hv₁V, hv₁i, hv₁E, hv₁f⟩ :=
    h.exists_embedding h' (kS := kS) (g := g) (VS := VS) (v := g) (hg.hom.mono hg.kS_le) hg.k_mem
      hg.vert_le hg.V_mem (hg.hom.injOn.mono fun x hx ↦ hg.VS_sub hx) hg.E_iff
  obtain ⟨φ, hφ, hφk, hφv, hφe, hφB⟩ := h.exists_homOn_B (h'.up U) hg₁ (fun x _ ↦ hg₁k x) hv₁V
    hv₁i (fun e he ↦ (hv₁E e fun l ↦ h.edge e he l).1 he)
  have hcg := (hg.toEmb.comp_cst U).hom
  have hBB : M.BS kS VS ≤ M.B := HField.BS_le_B hg.k_le hg.vert_le
  have hagree : ∀ x ∈ M.BS kS VS, cst U (g x) = φ x := by
    intro x hx
    refine (hcg.mono hg.BS_le).eqOn_closure (hφ.mono hBB) Subfield.subset_closure (fun y hy ↦ ?_) hx
    rcases HField.mem_sub.1 hy with hy | hy | ⟨v, hv, rfl⟩ | ⟨e, he, hel, rfl⟩ | ⟨e, he, hel, rfl⟩
    · rw [hφk _ (hg.k_le hy), hg₁f _ hy]
    · rw [(hφv _ (hg.vert_le hy)).1, hv₁f y hy]
    · rw [hg.y_eq v hv, (hφv _ (hg.vert_le hv)).2, hv₁f v hv, up_y_cst]
    · rw [hg.w_eq e he hel, (hφe _ he).1]
      simp only [hv₁f _ (hel _)]
      rw [up_w_cst]
    · rw [hg.z_eq e he hel, (hφe _ he).2]
      simp only [hv₁f _ (hel _)]
      rw [up_z_cst]
  have S := hg.strong.up U h'
  obtain ⟨ψ, hψ, hψA, hψB⟩ := hcg.glue hφ hg.BS_le hBB hagree hS.disj
    (F' := (M'.up U).BS ((img g kS).map (cst U)) (cst U '' (g '' VS)))
    (A' := (img g A).map (cst U)) (L' := (M'.up U).B) (by
      intro y hy
      rw [BS_cst, hg.toEmb.BS_image h h'] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      obtain ⟨a, ha, rfl⟩ := (hg.hom.mono hg.BS_le).mem_img.1 hb
      exact ⟨a, ha, rfl⟩) (fun x hx ↦ ⟨g x, apply_mem_img g hx, rfl⟩) hφB S.disj
  have hV : ∀ x ∈ M.vert, ψ x = v₁ x := fun x hx ↦ by
    rw [hψB x (Subfield.subset_closure (HField.mem_sub.2 (Or.inr (Or.inl hx)))), (hφv x hx).1]
  have he : ∀ e ∈ M.E, (fun l ↦ ψ (e l)) = fun l ↦ v₁ (e l) := fun e he ↦
    funext fun l ↦ hV _ (h.edge_vert he l)
  have hemb : Emb M (M'.up U) (A ⊔ M.B) M.k M.vert ψ := by
    refine ⟨hψ, le_rfl, subset_rfl, le_sup_right, sup_le hg.le h.B_le, fun x hx ↦ ?_,
      fun x hx l hl ↦ ?_, fun e hel ↦ ?_, fun x hx ↦ ?_, fun e heE hel ↦ ?_, fun e heE hel ↦ ?_⟩
    · rw [hψB x (IsModel.k_le_B M hx), hφk x hx]
      exact hg₁k x
    · rw [hV x hx]
      exact hv₁V x l hl
    · have h1 : (fun l ↦ ψ (e l)) = fun l ↦ v₁ (e l) := funext fun l ↦ hV _ (hel l).1
      rw [h1]
      exact hv₁E e fun l ↦ (hel l).2
    · rw [hV x hx, hψB _ (Subfield.subset_closure
        (HField.mem_sub.2 (Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩))))), (hφv x hx).2]
    · rw [he e heE, hψB _ (Subfield.subset_closure
        (HField.mem_sub.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, heE, hel, rfl⟩)))))), (hφe e heE).1]
    · rw [he e heE, hψB _ (Subfield.subset_closure
        (HField.mem_sub.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, heE, hel, rfl⟩)))))), (hφe e heE).2]
  refine ⟨ι, U, ψ, ⟨hemb, ?_⟩, hψA⟩
  have h1 : img ψ A = (img g A).map (cst U) := by
    rw [img_congr hψA]
    exact img_comp (cst U) g A
  have h2 : (M'.up U).BS (img ψ M.k) (ψ '' M.vert) = img ψ M.B := hemb.BS_image h (h'.up U)
  have h3 : img ψ M.B ≤ (M'.up U).B := img_le fun x hx ↦ by
    rw [hψB x hx]
    exact hφB x hx
  have h4 : (M'.up U).BS ((img g kS).map (cst U)) (cst U '' (g '' VS)) ≤ img ψ M.B := by
    rw [BS_cst, hg.toEmb.BS_image h h']
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (hg.hom.mono hg.BS_le).mem_img.1 hb
    rw [← hψA a (hg.BS_le ha)]
    exact apply_mem_img ψ (hBB ha)
  refine ⟨img_le hemb.k_mem, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨l, hl⟩ := id hx
    exact ⟨l, hemb.V_mem x hx l hl⟩
  · rw [h2]
    exact img_mono ψ le_sup_right
  · rw [hψ.img_sup, h1]
    exact sup_le S.le (h3.trans (h'.up U).B_le)
  · rw [h2, hψ.img_sup, h1, sup_comm]
    exact S.disj.base_right h4 h3 S.BS_le
  · rw [hψ.img_sup, h1, sup_assoc, sup_eq_right.2 h3]
    exact S.adm

/-- Finitely many elements can be added to the domain, if the domain contains all constants and all
vertices. -/
theorem StrongEmb.exists_extend_finset {E : Subfield Ω} (h' : IsModel G k₀' M')
    (hg : StrongEmb G M M' E M.k M.vert g) (hE : G.Adm E M.K) (X : Finset Ω)
    (hX : (X : Set Ω) ⊆ M.K) :
    ∃ (ι : Type) (U : Ultrafilter ι) (E' : Subfield Ω) (f : Ω → UP U Ω'), E ≤ E' ∧
      (X : Set Ω) ⊆ E' ∧ StrongEmb G M (M'.up U) E' M.k M.vert f ∧ ∀ x ∈ E, f x = cst U (g x) := by
  obtain ⟨r, d, s, α, κ, e, t, w, hgen, hS⟩ := exists_genPt E X
  have hle : E ⊔ Subfield.closure (insert w (Set.range t)) ≤ M.K := by
    rw [hS]
    exact sup_closure_le.2 ⟨hg.le, hX⟩
  have hA := GeneralTypeCore.admHyp_of_adm hgen (hE.of_le le_sup_left hle)
  have hA' : G.AdmHyp α κ (fun j ↦ g (e j)) := (GeneralTypeCore.admHyp_map hg.hom hgen.coef).2 hA
  have hgK : ∀ x ∈ E, g x ∈ M'.K := fun x hx ↦ hg.strong.le (apply_mem_img g hx)
  obtain ⟨ι, U, t', w', hgen', hadm'⟩ :=
    h'.exists_generic hgen.pos (fun j ↦ hgK _ (hgen.coef j)) hA'
  have hcg := (hg.toEmb.comp_cst U).hom
  let L := M'.K.map (cst U) ⊔ (M'.up U).B
  obtain ⟨f, hf, hfg, hft, hfw⟩ := hgen.exists_iso hcg (L' := L)
    (fun x hx ↦ (le_sup_left : M'.K.map (cst U) ≤ L) ⟨g x, hgK x hx, rfl⟩) hgen'
  have hemb := (hg.toEmb.comp_cst U).extend hf le_sup_left hle hfg
  have S := hg.strong.up U h'
  let A₁ := (img g E).map (cst U)
  let T := Subfield.closure (insert w' (Set.range t'))
  have h1 : img f E = A₁ := by
    rw [img_congr hfg]
    exact img_comp (cst U) g E
  have h2 : img f (E ⊔ Subfield.closure (insert w (Set.range t))) = A₁ ⊔ T := by
    rw [hf.img_sup, h1, hf.img_closure fun x hx ↦ mem_sup_closure hx, Set.image_insert_eq,
      ← Set.range_comp, hfw]
    have h3 : f ∘ t = t' := funext hft
    rw [h3]
  have hkE : img f M.k = (img g M.k).map (cst U) := by
    rw [img_congr fun x hx ↦ hfg x (hg.kS_le hx)]
    exact img_comp (cst U) g M.k
  have hVE : f '' M.vert = cst U '' (g '' M.vert) := by
    rw [← Set.image_comp]
    exact Set.image_congr fun x hx ↦ hfg x (hg.VS_sub hx)
  have hAL : A₁ ≤ L := by
    refine le_trans ?_ (le_sup_left : M'.K.map (cst U) ≤ L)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hg.strong.le hx, rfl⟩
  have hcoef : ∀ j, cst U (g (e j)) ∈ A₁ := fun j ↦ ⟨_, apply_mem_img g (hgen.coef j), rfl⟩
  have hABL : A₁ ⊔ (M'.up U).B ≤ L := sup_le hAL le_sup_right
  have hLK : L ≤ (M'.up U).K := le_sup_left.trans hadm'.1
  refine ⟨ι, U, _, f, le_sup_left, ?_, ⟨hemb, ?_⟩, hfg⟩
  · rw [hS]
    exact fun x hx ↦ mem_sup_closure hx
  rw [h2, hkE, hVE]
  have hT : T ≤ (M'.up U).K := le_sup_right.trans hadm'.1
  refine ⟨S.k_le, S.vert_le, S.BS_le.trans le_sup_left, sup_le S.le hT, ?_, ?_⟩
  · exact S.disj.trans_left ((hgen'.linDisj hAL hcoef).mono_right hABL) S.BS_le le_sup_left
      (HField.BS_le_B S.k_le S.vert_le)
  · have h4 : G.Adm (A₁ ⊔ (M'.up U).B) L := S.adm.of_le hABL hLK
    have h5 := h4.sup (L := (A₁ ⊔ (M'.up U).B) ⊔ T) le_sup_left
      ((hgen'.linDisj hABL fun j ↦ (le_sup_left : A₁ ≤ _) (hcoef j)).symm le_sup_left hABL)
    rw [← sup_assoc, sup_eq_left.2 hABL] at h5
    rw [sup_assoc, sup_comm T, ← sup_assoc]
    exact h5.trans hadm'

/-! ### The second step -/

/-- The system `P(a, u, z) = 0` of polynomial equations has no solution with `u` in `B` and `z` in
`K`. -/
def NoSol (K B : Set Ω) {r s q : ℕ} (P : Finset (MvPolynomial (Fin r ⊕ (Fin s ⊕ Fin q)) ℤ))
    (a : Fin r → Ω) : Prop :=
  ∀ (u : Fin s → Ω) (z : Fin q → Ω), (∀ j, u j ∈ B) → (∀ j, z j ∈ K) →
    ¬ ∀ p ∈ P, aeval (Sum.elim a (Sum.elim u z)) p = 0

omit [CharZero Ω] in
theorem not_noSol {K B : Set Ω} {r s q : ℕ}
    {P : Finset (MvPolynomial (Fin r ⊕ (Fin s ⊕ Fin q)) ℤ)} {a : Fin r → Ω} :
    ¬ NoSol K B P a ↔ ∃ (u : Fin s → Ω) (z : Fin q → Ω), (∀ j, u j ∈ B) ∧ (∀ j, z j ∈ K) ∧
      ∀ p ∈ P, aeval (Sum.elim a (Sum.elim u z)) p = 0 := by
  constructor
  · intro h
    by_contra h'
    exact h fun u z hu hz hP ↦ h' ⟨u, z, hu, hz, hP⟩
  · rintro ⟨u, z, hu, hz, hP⟩ h
    exact h u z hu hz hP

/-- A system of polynomial equations with parameters, and a number of steps. -/
structure Datum (Ω : Type) where
  /-- The number of parameters. -/
  r : ℕ
  /-- The number of unknowns in `B`. -/
  s : ℕ
  /-- The number of unknowns in `K`. -/
  q : ℕ
  /-- The polynomials. -/
  P : Finset (MvPolynomial (Fin r ⊕ (Fin s ⊕ Fin q)) ℤ)
  /-- The parameters. -/
  a : Fin r → Ω
  /-- The number of steps in which the unknowns in `B` are generated. -/
  N : ℕ

/-- Finitely many conditions can be satisfied by a function into `M'`. -/
theorem StrongEmb.exists_function {E : Subfield Ω} [IsAlgClosed Ω] [IsAlgClosed k₀]
    (h : IsModel G k₀ M) (h' : IsModel G k₀' M') (hg : StrongEmb G M M' E M.k M.vert g)
    (hE : G.Adm E M.K) (X : Finset Ω) (Q : Finset (Datum Ω)) :
    ∃ f : Ω → Ω', (∀ x ∈ X, x ∈ M.K → f x ∈ M'.K) ∧ (∀ x ∈ X, x ∈ E → f x = g x) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ∈ M.K → y ∈ M.K → f (x + y) = f x + f y ∧ f (x * y) = f x * f y) ∧
      ∀ c ∈ Q, (∀ j, c.a j ∈ M.K) → NoSol M.K M.B c.P c.a →
        NoSol M'.K (gen c.N M'.gens) c.P (fun j ↦ f (c.a j)) := by
  classical
  let X' : Finset Ω := (X ∪ Q.biUnion fun c ↦ Finset.univ.image c.a).filter (· ∈ M.K)
  obtain ⟨ι, U, E', f, hEE, hXE, hf, hfg⟩ := hg.exists_extend_finset h' hE X' fun x hx ↦
    (Finset.mem_filter.1 hx).2
  have hX : ∀ x ∈ X, x ∈ M.K → x ∈ E' := fun x hx hxK ↦
    hXE (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hx, hxK⟩)
  have h1 : ∀ᶠ i in U, ∀ x ∈ X, x ∈ M.K → rep (f x) i ∈ M'.K := by
    refine (Filter.eventually_all_finset X).2 fun x hx ↦ ?_
    by_cases hxK : x ∈ M.K
    · exact (mem_prodField.1 (hf.strong.le (apply_mem_img f (hX x hx hxK)))).mono fun i hi _ ↦ hi
    · exact Eventually.of_forall fun i h ↦ absurd h hxK
  have h2 : ∀ᶠ i in U, ∀ x ∈ X, x ∈ E → rep (f x) i = g x := by
    refine (Filter.eventually_all_finset X).2 fun x hx ↦ ?_
    by_cases hxE : x ∈ E
    · rw [hfg x hxE]
      exact (rep_cst (g x)).mono fun i hi _ ↦ hi
    · exact Eventually.of_forall fun i h ↦ absurd h hxE
  have h3 : ∀ᶠ i in U, ∀ x ∈ X, ∀ y ∈ X, x ∈ M.K → y ∈ M.K →
      rep (f (x + y)) i = rep (f x) i + rep (f y) i ∧
        rep (f (x * y)) i = rep (f x) i * rep (f y) i := by
    refine (Filter.eventually_all_finset X).2 fun x hx ↦
      (Filter.eventually_all_finset X).2 fun y hy ↦ ?_
    by_cases hxK : x ∈ M.K
    swap
    · exact Eventually.of_forall fun i h ↦ absurd h hxK
    by_cases hyK : y ∈ M.K
    swap
    · exact Eventually.of_forall fun i _ h ↦ absurd h hyK
    have h4 := hf.hom.add x (hX x hx hxK) y (hX y hy hyK)
    have h5 := hf.hom.mul x (hX x hx hxK) y (hX y hy hyK)
    rw [← germ_rep (f (x + y)), ← germ_rep (f x), ← germ_rep (f y), ← map_add, germ_eq] at h4
    rw [← germ_rep (f (x * y)), ← germ_rep (f x), ← germ_rep (f y), ← map_mul, germ_eq] at h5
    filter_upwards [h4, h5] with i h6 h7 _ _
    exact ⟨h6, h7⟩
  have h4 : ∀ᶠ i in U, ∀ c ∈ Q, (∀ j, c.a j ∈ M.K) → NoSol M.K M.B c.P c.a →
      NoSol M'.K (gen c.N M'.gens) c.P (fun j ↦ rep (f (c.a j)) i) := by
    refine (Filter.eventually_all_finset Q).2 fun c hc ↦ ?_
    by_cases hcK : ∀ j, c.a j ∈ M.K
    swap
    · exact Eventually.of_forall fun i h ↦ absurd h hcK
    by_cases hno : NoSol M.K M.B c.P c.a
    swap
    · exact Eventually.of_forall fun i _ h ↦ absurd h hno
    have hcE : ∀ j, c.a j ∈ E' := fun j ↦ hXE (Finset.mem_filter.2 ⟨Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩), hcK j⟩)
    suffices h5 : ∀ᶠ i in U, NoSol M'.K (gen c.N M'.gens) c.P (fun j ↦ rep (f (c.a j)) i) from
      h5.mono fun i hi _ _ ↦ hi
    by_contra h5
    rw [← Ultrafilter.eventually_not] at h5
    have h6 : ∀ i, ∃ (u : Fin c.s → Ω') (z : Fin c.q → Ω'),
        ¬ NoSol M'.K (gen c.N M'.gens) c.P (fun j ↦ rep (f (c.a j)) i) →
        (∀ j, u j ∈ gen c.N M'.gens) ∧ (∀ j, z j ∈ M'.K) ∧
          ∀ p ∈ c.P, aeval (Sum.elim (fun j ↦ rep (f (c.a j)) i) (Sum.elim u z)) p = 0 := by
      intro i
      by_cases h7 : NoSol M'.K (gen c.N M'.gens) c.P (fun j ↦ rep (f (c.a j)) i)
      · exact ⟨0, 0, fun h8 ↦ absurd h7 h8⟩
      · obtain ⟨u, z, hu, hz, hP⟩ := not_noSol.1 h7
        exact ⟨u, z, fun _ ↦ ⟨hu, hz, hP⟩⟩
    choose u z huz using h6
    have h7 := h5.mono fun i hi ↦ huz i hi
    obtain ⟨u', z', hu', hz', hP'⟩ := hf.transfer h (h'.up U) c.P hcE
      (u := fun j ↦ germ U fun i ↦ u i j) (z := fun j ↦ germ U fun i ↦ z i j)
      (fun j ↦ (HField.mem_up_B h'.edge).2
        ⟨c.N, germ_mem_prodSet.2 (h7.mono fun i hi ↦ hi.1 j)⟩)
      (fun j ↦ germ_mem_prodField.2 (h7.mono fun i hi ↦ hi.2.1 j)) (fun p hp ↦ by
        have h8 : Sum.elim (fun j ↦ f (c.a j)) (Sum.elim (fun j ↦ germ U fun i ↦ u i j)
            fun j ↦ germ U fun i ↦ z i j) = fun j ↦ germ U (Sum.elim (fun j ↦ rep (f (c.a j)))
              (Sum.elim (fun j i ↦ u i j) (fun j i ↦ z i j)) j) := by
          funext j
          rcases j with j | j | j
          · exact (germ_rep _).symm
          · rfl
          · rfl
        rw [h8, aeval_germ, germ_eq_zero]
        filter_upwards [h7] with i hi
        rw [← hi.2.2 p hp]
        congr 2
        funext j
        rcases j with j | j | j <;> rfl)
    exact hno u' z' hu' hz' hP'
  obtain ⟨i, h5, h6, h7, h8⟩ := (h1.and (h2.and (h3.and h4))).exists
  exact ⟨fun x ↦ rep (f x) i, h5, h6, h7, h8⟩

/-- The second step: an embedding of all constants and all vertices with a strong image extends to
the whole field. -/
theorem StrongEmb.extend_field {E : Subfield Ω} [IsAlgClosed Ω] [IsAlgClosed k₀]
    (h : IsModel G k₀ M) (h' : IsModel G k₀' M') (hg : StrongEmb G M M' E M.k M.vert g)
    (hE : G.Adm E M.K) :
    ∃ (ι : Type) (U : Ultrafilter ι) (ψ : Ω → UP U Ω'),
      StrongEmb G M (M'.up U) M.K M.k M.vert ψ ∧ ∀ x ∈ E, ψ x = cst U (g x) := by
  classical
  let I := Finset Ω × Finset (Datum Ω)
  let U : Ultrafilter I := Ultrafilter.of atTop
  have hU : ∀ S : I, ∀ᶠ i in (U : Filter I), S ≤ i := fun S ↦
    (eventually_ge_atTop S).filter_mono (Ultrafilter.of_le _)
  choose f hfK hfg hfh hfN using fun i : I ↦ hg.exists_function h h' hE i.1 i.2
  let ψ : Ω → UP U Ω' := fun x ↦ germ U fun i ↦ f i x
  have hX : ∀ x : Ω, ∀ᶠ i in (U : Filter I), x ∈ i.1 := fun x ↦
    (hU ({x}, ∅)).mono fun i hi ↦ hi.1 (Finset.mem_singleton_self x)
  have hψg : ∀ x ∈ E, ψ x = cst U (g x) := fun x hx ↦
    germ_eq.2 ((hX x).mono fun i hi ↦ hfg i x hi hx)
  have hψ : HomOn ψ (M.K : Set Ω) := by
    refine ⟨?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [hψg 1 E.one_mem, hg.hom.one, map_one]
    · refine (germ_eq.2 ?_).trans (map_add _ _ _)
      filter_upwards [hX x, hX y] with i h1 h2
      exact (hfh i x h1 y h2 hx hy).1
    · refine (germ_eq.2 ?_).trans (map_mul _ _ _)
      filter_upwards [hX x, hX y] with i h1 h2
      exact (hfh i x h1 y h2 hx hy).2
  have hψK : ∀ x ∈ M.K, ψ x ∈ (M'.up U).K := fun x hx ↦
    germ_mem_prodField.2 ((hX x).mono fun i hi ↦ hfK i x hi hx)
  have hemb := (hg.toEmb.comp_cst U).extend hψ hg.le le_rfl hψg
  have hBE : M.B ≤ E := hg.BS_le
  have S := hg.strong.up U h'
  have hk : img ψ M.k = (img g M.k).map (cst U) := by
    rw [img_congr fun x hx ↦ hψg x (hg.kS_le hx)]
    exact img_comp (cst U) g M.k
  have hV : ψ '' M.vert = cst U '' (g '' M.vert) := by
    rw [← Set.image_comp]
    exact Set.image_congr fun x hx ↦ hψg x (hg.VS_sub hx)
  have hBS : (M'.up U).BS (img ψ M.k) (ψ '' M.vert) = img ψ M.B := hemb.BS_image h (h'.up U)
  have hBB : img ψ M.B ≤ (M'.up U).B := by
    rw [← hBS, hk, hV]
    exact HField.BS_le_B S.k_le S.vert_le
  have hdesc : SolutionsDescend (M'.up U).K (M'.up U).B (img ψ M.K) (img ψ M.B) := by
    intro r s q P a u z ha hu hz hP
    choose b hb hba using fun j ↦ hψ.mem_img.1 (ha j)
    have h1 : ∃ N, ∀ j, u j ∈ prodSet U fun _ ↦ gen N M'.gens := by
      choose N hN using fun j ↦ (HField.mem_up_B h'.edge).1 (hu j)
      exact ⟨Finset.univ.sup N, fun j ↦ prodSet_mono (Eventually.of_forall fun _ ↦
        gen_subset_of_le (Finset.le_sup (Finset.mem_univ j)) _) (hN j)⟩
    obtain ⟨N, hN⟩ := h1
    by_cases hno : NoSol M.K M.B P b
    · exfalso
      have h2 : ∀ᶠ i in (U : Filter I), (⟨r, s, q, P, b, N⟩ : Datum Ω) ∈ i.2 :=
        (hU (∅, {⟨r, s, q, P, b, N⟩})).mono fun i hi ↦ hi.2 (Finset.mem_singleton_self _)
      have h3 : ∀ᶠ i in (U : Filter I), ∀ p ∈ P, aeval (Sum.elim (fun j ↦ f i (b j))
          (Sum.elim (fun j ↦ rep (u j) i) (fun j ↦ rep (z j) i))) p = 0 := by
        refine (Filter.eventually_all_finset P).2 fun p hp ↦ ?_
        have h3 := hP p hp
        have h4 : Sum.elim a (Sum.elim u z) = fun j ↦ germ U (Sum.elim (fun j i ↦ f i (b j))
            (Sum.elim (fun j ↦ rep (u j)) (fun j ↦ rep (z j))) j) := by
          funext j
          rcases j with j | j | j
          · exact (hba j).symm
          · exact (germ_rep _).symm
          · exact (germ_rep _).symm
        rw [h4, aeval_germ, germ_eq_zero] at h3
        filter_upwards [h3] with i hi
        rw [← hi]
        congr 2
        funext j
        rcases j with j | j | j <;> rfl
      obtain ⟨i, h4, h5, h6, h7⟩ := (h2.and (h3.and ((eventually_forall.2 fun j ↦
        mem_prodSet.1 (hN j)).and (eventually_forall.2 fun j ↦ mem_prodField.1 (hz j))))).exists
      exact hfN i _ h4 hb hno (fun j ↦ rep (u j) i) (fun j ↦ rep (z j) i) h6 h7 h5
    · obtain ⟨u', z', hu', hz', hP'⟩ := not_noSol.1 hno
      refine ⟨fun j ↦ ψ (u' j), fun j ↦ ψ (z' j), fun j ↦ apply_mem_img ψ (hu' j),
        fun j ↦ apply_mem_img ψ (hz' j), fun p hp ↦ ?_⟩
      have h2 := hψ.toSubring.aeval_eq (x := Sum.elim b (Sum.elim u' z')) (by
        rintro (j | j | j)
        · exact hb j
        · exact h.B_le (hu' j)
        · exact hz' j) p
      rw [hP' p hp, hψ.zero] at h2
      rw [← h2]
      congr 2
      funext j
      rcases j with j | j | j
      · exact (hba j).symm
      · rfl
      · rfl
  have h1 := G.criterion (M'.up U).K (M'.up U).B (img ψ M.K) (img ψ M.B) (img_le hψK)
    (img_mono ψ h.B_le) hBB (h'.up U).adm hdesc
  refine ⟨I, U, ψ, ⟨hemb, ?_⟩, hψg⟩
  refine ⟨hk.le.trans S.k_le, hV.le.trans S.vert_le, ?_, img_le hψK, ?_, h1.2⟩
  · rw [hBS]
    exact img_mono ψ h.B_le
  · rw [hBS]
    exact h1.1

end P0096
