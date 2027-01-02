module

public import Formalized.P0096.Ambient
public import Formalized.P0096.Tower
public import Formalized.P0096.GeneralType.AdmOpen

/-!
# P0096: the admissible varieties in a family form a constructible set

This file proves the statement on families of hypersurfaces in `P0096.GeneralTypeFacts` from the
facts of `P0096.GeneralTypeCrit` and the uniform theorem on pluricanonical forms. The proof is a
compactness argument with ultrapowers. Whether a hypersurface is irreducible and admissible depends
only on the polynomial relations between its coefficients. If no finite number of polynomials
decided this, then there would be an ultrapower of a field and two tuples of coefficients with the
same relations, such that the hypersurface of the first one is the limit of admissible hypersurfaces
and that of the second one is a limit of hypersurfaces that are not. By `P0096.Adm.prod` the first
one is admissible, and by `P0096.eventually_adm` the second one is not.

## Main definitions

* `P0096.IsAdmPt`: a generic point of an admissible hypersurface.

## Main statements

* `P0096.IsAdmPt.transfer`: this depends only on the relations between the coefficients.
* `P0096.exists_family`: the statement on families.
-/

@[expose] public section

namespace P0096

open Filter

variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {r d s : ℕ} {α : Fin s → Fin r → ℕ} {κ : Fin s → Fin d}

/-! ### Invariance -/

/-- The point `(t, w)` is a generic point over `F` of the hypersurface with the coefficients `e`,
and its function field is an admissible extension of `F`. -/
def IsAdmPt (G : GeneralTypeCore) (F : Subfield Ω) (α : Fin s → Fin r → ℕ) (κ : Fin s → Fin d)
    (e : Fin s → Ω) (t : Fin r → Ω) (w : Ω) : Prop :=
  GenPt F α κ e t w ∧ G.Adm F (F ⊔ Subfield.closure (insert w (Set.range t)))

namespace GeneralTypeCore

/-- Admissible extensions are mapped to admissible extensions by isomorphisms. -/
theorem Adm.image {G : GeneralTypeCore} [CharZero Ω] {F N : Subfield Ω} (h : G.Adm F N)
    {g : Ω → Ω'} (hg : HomOn g (N : Set Ω)) : G.Adm (hg.mono h.1).image hg.image := by
  let F₀ : Subfield N := F.comap N.subtype
  have h1 : F₀.map N.subtype = F := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, h.1 hx⟩, hx, rfl⟩⟩
  have h2 : (⊤ : Subfield N).map N.subtype = N := by
    ext x
    exact ⟨fun ⟨y, _, hyx⟩ ↦ hyx ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  have h3 : G.Adm F₀ ⊤ := Adm.of_map N.subtype (by rwa [h1, h2])
  have h4 := h3.map hg.toFieldHom
  have h5 : F₀.map hg.toFieldHom = (hg.mono h.1).image := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, h.1 hx⟩, hx, hxy⟩⟩
  have h6 : (⊤ : Subfield N).map hg.toFieldHom = hg.image := by
    ext y
    exact ⟨fun ⟨x, _, hxy⟩ ↦ ⟨x, x.2, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, trivial, hxy⟩⟩
  rwa [h5, h6] at h4

end GeneralTypeCore

variable {G : GeneralTypeCore} [CharZero Ω]

/-- Extension of the base field. -/
theorem IsAdmPt.extend {F L : Subfield Ω} {e : Fin s → Ω} {t : Fin r → Ω} {w : Ω}
    (h : IsAdmPt G F α κ e t w) (hL : F ≤ L) (ht : AlgebraicIndependent L t) :
    IsAdmPt G L α κ e t w := by
  have h1 := h.1.extend hL (fun x hx hxa ↦ h.2.mem_of_isAlgebraic hx hxa) ht
  refine ⟨h1, ?_⟩
  have h2 := h.2.sup hL (h1.linDisj hL h.1.coef)
  have h3 : (F ⊔ Subfield.closure (insert w (Set.range t))) ⊔ L =
      L ⊔ Subfield.closure (insert w (Set.range t)) := by
    rw [sup_comm, ← sup_assoc, sup_eq_left.2 hL]
  rwa [h3] at h2

/-- Restriction of the base field. -/
theorem IsAdmPt.restrict {F L : Subfield Ω} {e : Fin s → Ω} {t : Fin r → Ω} {w : Ω}
    (h : IsAdmPt G L α κ e t w) (hL : F ≤ L) (he : ∀ j, e j ∈ F) : IsAdmPt G F α κ e t w := by
  refine ⟨h.1.mono hL he, le_sup_left, fun E hE hGE x hx ↦ ?_⟩
  refine (h.1.linDisj hL he).mem_of_mem (hE hx) ?_
  exact h.2.le_of_gt hL hGE (hE.trans (sup_le_sup_right hL _)) hx

/-- A generic point over `F` is mapped to a given generic point over the image of `F`. -/
theorem IsAdmPt.image [IsAlgClosed Ω'] {F : Subfield Ω} {e : Fin s → Ω} {t : Fin r → Ω} {w : Ω}
    (h : IsAdmPt G F α κ e t w) {g : Ω → Ω'} (hg : HomOn g (F : Set Ω)) {t' : Fin r → Ω'} {w' : Ω'}
    (ht' : AlgebraicIndependent hg.image t') (hw' : hyp α κ (fun j ↦ g (e j)) t' w' = 0) :
    IsAdmPt G hg.image α κ (fun j ↦ g (e j)) t' w' := by
  have : CharZero Ω' := charZero_of_injective_ringHom hg.toFieldHom.injective
  let T := F ⊔ Subfield.closure (insert 0 (Set.range t))
  let N := F ⊔ Subfield.closure (insert w (Set.range t))
  have hgF : ∀ x ∈ F, g x ∈ hg.image := fun x hx ↦ ⟨x, hx, rfl⟩
  -- the homomorphism on `F(t)`
  have h0 : ∀ {Ω₁ : Type} [Field Ω₁] {F₁ : Subfield Ω₁} {t₁ : Fin r → Ω₁},
      AlgebraicIndependent F₁ t₁ → GenPt F₁ (fun _ : Fin 0 ↦ fun _ ↦ 0)
        (fun _ : Fin 0 ↦ (0 : Fin 1)) (fun _ : Fin 0 ↦ (0 : Ω₁)) t₁ 0 := by
    intro Ω₁ _ F₁ t₁ ht₁
    refine ⟨fun j ↦ j.elim0, ht₁, by simp [hyp], ?_⟩
    rw [linInd_iff]
    intro c hc hsum k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    simpa using hsum
  obtain ⟨ψ, hψ, hψF, hψt, -⟩ := (h0 h.1.ind).exists_iso hg hgF (t' := t') (w' := 0) (by
    have h1 := h0 ht'
    convert h1 using 1)
  have hTN : T ≤ N := by
    refine sup_closure_le.2 ⟨le_sup_left, ?_⟩
    rintro _ (rfl | hx)
    · exact N.zero_mem
    · exact mem_sup_closure (Set.mem_insert_of_mem _ hx)
  obtain ⟨θ, hθ, -, hθψ⟩ := hψ.exists_extend_algebraic hTN (fun x hx ↦
    isAlgebraic_mono (sup_le_sup_left (Subfield.closure_mono (Set.subset_insert _ _)) F)
      (isAlgebraic_of_hyp h.1.coef h.1.root hx)) (P := acl ⊤) fun x _ ↦
        le_acl _ (trivial : ψ x ∈ (⊤ : Subfield Ω'))
  have hFN : F ≤ N := le_sup_left
  have htN : ∀ i, t i ∈ N := fun i ↦
    mem_sup_closure (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  have hwN : w ∈ N := mem_sup_closure (Set.mem_insert _ _)
  have hθF : ∀ x ∈ F, θ x = g x := fun x hx ↦ by
    rw [hθψ x ((le_sup_left : F ≤ T) hx), hψF x hx]
  have hθt : ∀ i, θ (t i) = t' i := fun i ↦ by
    rw [hθψ _ (mem_sup_closure (Set.mem_insert_of_mem _ (Set.mem_range_self i))), hψt i]
  have himg : (hθ.mono hFN).image = hg.image := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hθF x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hθF x hx⟩
  have h1 := h.1.image hθ hFN htN hwN
  rw [himg] at h1
  have h2 : (fun j ↦ θ (e j)) = fun j ↦ g (e j) := funext fun j ↦ hθF _ (h.1.coef j)
  rw [h2, funext hθt] at h1
  have h3 := h1.of_root hw'
  refine ⟨h3, ?_⟩
  -- the isomorphism that maps `w` to `w'`
  obtain ⟨χ, hχ, hχF, hχt, hχw⟩ := h.1.exists_iso hg hgF h3
  have h4 := h.2.image hχ
  have h5 : (hχ.mono h.2.1).image = hg.image := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hχF x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hχF x hx⟩
  have h6 : hχ.image = hg.image ⊔ Subfield.closure (insert w' (Set.range t')) := by
    refine le_antisymm ?_ (sup_closure_le.2 ⟨?_, ?_⟩)
    · rintro _ ⟨x, hx, rfl⟩
      refine hχ.maps_sup_closure le_rfl (fun y hy ↦ ?_) (fun y hy ↦ ?_) hx
      · rw [hχF y hy]
        exact (le_sup_left : hg.image ≤ _) (hgF y hy)
      · rcases hy with rfl | ⟨i, rfl⟩
        · rw [hχw]
          exact mem_sup_closure (Set.mem_insert _ _)
        · rw [hχt]
          exact mem_sup_closure (Set.mem_insert_of_mem _ (Set.mem_range_self i))
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hFN hx, hχF x hx⟩
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨w, hwN, hχw⟩
      · exact ⟨t i, htN i, hχt i⟩
  rwa [h5, h6] at h4

/-- Whether a point of a hypersurface is generic and admissible depends only on the polynomial
relations between the coefficients of the hypersurface. -/
theorem IsAdmPt.transfer [IsAlgClosed Ω'] {F : Subfield Ω} {e : Fin s → Ω} {t : Fin r → Ω} {w : Ω}
    (h : IsAdmPt G F α κ e t w) {F' : Subfield Ω'} {e' : Fin s → Ω'} {t' : Fin r → Ω'} {w' : Ω'}
    (hqf : ∀ p : MvPolynomial (Fin s) ℤ, MvPolynomial.aeval e p = 0 ↔ MvPolynomial.aeval e' p = 0)
    (he' : ∀ j, e' j ∈ F') (ht' : AlgebraicIndependent F' t') (hw' : hyp α κ e' t' w' = 0) :
    IsAdmPt G F' α κ e' t' w' := by
  obtain ⟨g, hg, hge⟩ := exists_homOn_closure hqf
  have : CharZero Ω' := charZero_of_injective_ringHom hg.toFieldHom.injective
  have h1 := h.restrict (F := Subfield.closure (Set.range e))
    (Subfield.closure_le.2 (by rintro _ ⟨j, rfl⟩; exact h.1.coef j)) fun j ↦
      Subfield.subset_closure (Set.mem_range_self j)
  have hle : hg.image ≤ F' := by
    rintro _ ⟨x, hx, rfl⟩
    have h2 := hg.mem_closure Subfield.subset_closure hx
    refine (Subfield.closure_le.2 ?_ : Subfield.closure (g '' Set.range e) ≤ F') h2
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [hge]
    exact he' j
  obtain rfl : e' = fun j ↦ g (e j) := funext fun j ↦ (hge j).symm
  exact (h1.image hg (algebraicIndependent_mono hle ht') hw').extend hle ht'

/-! ### A large field -/

section Large

variable {Ω₀ : Type} [Field Ω₀] [CharZero Ω₀] {k : Subfield Ω₀} {Z : ℕ → Ω₀}

/-- Every finite tuple of a field of characteristic zero has the same polynomial relations as some
tuple of a field with infinitely many algebraically independent elements. -/
theorem exists_tuple_like [IsAlgClosed Ω₀] (hZ : AlgebraicIndependent k Z) (e : Fin s → Ω) :
    ∃ e₀ : Fin s → Ω₀, ∀ p : MvPolynomial (Fin s) ℤ,
      MvPolynomial.aeval e p = 0 ↔ MvPolynomial.aeval e₀ p = 0 := by
  classical
  obtain ⟨T, hT, hTi, hTalg⟩ := exists_algebraicIndependent_subset (⊥ : Subfield Ω)
    (Finset.univ.image e)
  obtain ⟨m, ⟨c⟩⟩ := Finite.exists_equiv_fin T
  have key : ∀ {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] {F : Subfield Ω₁} {z : T → Ω₁},
      AlgebraicIndependent F z → ∀ p : MvPolynomial T ℤ, MvPolynomial.aeval z p = 0 → p = 0 := by
    intro Ω₁ _ _ F z hz p hp
    have h1 : MvPolynomial.aeval z (MvPolynomial.map (Int.castRingHom F) p) = 0 := by
      rw [← hp, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
      congr 1
    have h2 := hz.eq_zero_of_aeval_eq_zero _ h1
    exact MvPolynomial.map_injective _ (Int.cast_injective) (h2.trans (map_zero _).symm)
  have hZ' : AlgebraicIndependent k fun x : T ↦ Z (c x) :=
    hZ.comp _ (Fin.val_injective.comp c.injective)
  obtain ⟨g, hg, -⟩ := exists_homOn_closure (x := fun x : T ↦ (x : Ω)) (x' := fun x ↦ Z (c x))
    fun p ↦ ⟨fun h ↦ by rw [key hTi p h, map_zero], fun h ↦ by rw [key hZ' p h, map_zero]⟩
  have hcl : Subfield.closure (Set.range fun x : T ↦ (x : Ω)) = ⊥ ⊔ Subfield.closure T := by
    rw [bot_sup_eq]
    simp
  rw [hcl] at hg
  obtain ⟨g', hg', -, -⟩ := hg.exists_extend_algebraic (le_acl _) (fun x hx ↦ mem_acl.1 hx)
    (P := acl ⊤) fun x _ ↦ le_acl _ (trivial : g x ∈ (⊤ : Subfield Ω₀))
  have he : ∀ j, e j ∈ acl (⊥ ⊔ Subfield.closure (T : Set Ω)) := fun j ↦
    mem_acl.2 (hTalg _ (Finset.mem_image_of_mem e (Finset.mem_univ j)))
  refine ⟨fun j ↦ g' (e j), fun p ↦ ?_⟩
  rw [hg'.toSubring.aeval_eq he p]
  exact (hg'.eq_zero (aeval_mem_subfield he p)).symm

omit [CharZero Ω₀] in
/-- In a field with infinitely many algebraically independent elements there are arbitrarily many
elements that are algebraically independent over a given finitely generated field. -/
theorem exists_independent (hZ : AlgebraicIndependent k Z) (e : Fin s → Ω₀) (r : ℕ) :
    ∃ t : Fin r → Ω₀, AlgebraicIndependent (acl (Subfield.closure (Set.range e))) t := by
  let K := Subfield.closure (Set.range e)
  have hZ0 : AlgebraicIndependent (⊥ : Subfield Ω₀) Z := algebraicIndependent_mono bot_le hZ
  let z : Fin (s + r) → Ω₀ := fun i ↦ Z i
  have h1 : ((s + r : ℕ) : ℕ∞) ≤ rk ⊥ (K : Set Ω₀) + rk K (Set.range z) := by
    refine le_trans ?_ (rk_union_le_tower ⊥ K (Set.range z))
    rw [← rk_range (hZ0.comp _ Fin.val_injective)]
    exact rk_mono _ Set.subset_union_right
  have h2 : rk ⊥ (K : Set Ω₀) ≤ s := by
    have h3 : rk ⊥ (K : Set Ω₀) ≤ rk ⊥ (Set.range e) := rk_le_of_isAlgebraic fun x hx ↦
      isAlgebraic_algebraMap (⟨x, (le_sup_right : K ≤ ⊥ ⊔ K) hx⟩ :
        ↥((⊥ : Subfield Ω₀) ⊔ Subfield.closure (Set.range e)))
    refine h3.trans ((rk_le_encard _ _).trans ?_)
    rw [← Set.image_univ]
    refine (Set.encard_image_le _ _).trans ?_
    simp
  have h3 : ((r : ℕ) : ℕ∞) ≤ rk K (Set.range z) := by
    have h4 : (s : ℕ∞) + r ≤ s + rk K (Set.range z) := by
      have h5 := h1.trans (add_le_add_left h2 _)
      exact_mod_cast h5
    exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top s)).1 h4
  obtain ⟨t, -, ht⟩ := exists_of_le_rk h3
  exact ⟨t, algebraicIndependent_of_isAlgebraic (fun x hx ↦ mem_acl.1 hx) ht⟩

end Large

/-! ### Compactness -/

section Compactness

/-- There is a generic point of an admissible hypersurface with the coefficients `e`. -/
def AdmCoef (G : GeneralTypeCore) (α : Fin s → Fin r → ℕ) (κ : Fin s → Fin d) (e : Fin s → Ω) :
    Prop := ∃ (F : Subfield Ω) (t : Fin r → Ω) (w : Ω), IsAdmPt G F α κ e t w

variable {Ω₀ : Type} [Field Ω₀] [CharZero Ω₀] [IsAlgClosed Ω₀] {k : Subfield Ω₀} {Z : ℕ → Ω₀}
  {ι : Type} {U : Ultrafilter ι}

omit [CharZero Ω₀] in
/-- Points of hypersurfaces with given coefficients over algebraically closed fields. -/
theorem exists_setting (hZ : AlgebraicIndependent k Z) (hd : 0 < d) (α : Fin s → Fin r → ℕ)
    (κ : Fin s → Fin d) (e : Fin s → ι → Ω₀) :
    ∃ (F : ι → Subfield Ω₀) (t : Fin r → ι → Ω₀) (w : ι → Ω₀), (∀ i, IsAlgClosed (F i)) ∧
      (∀ i, acl ⊥ ≤ F i) ∧ (∀ i j, e j i ∈ F i) ∧
      (∀ i, AlgebraicIndependent (F i) fun j ↦ t j i) ∧
      ∀ i, hyp α κ (fun j ↦ e j i) (fun j ↦ t j i) (w i) = 0 := by
  choose t ht using fun i ↦ exists_independent hZ (fun j ↦ e j i) r
  choose w hw using fun i ↦ exists_hyp_root hd α κ (fun j ↦ e j i) (t i)
  refine ⟨fun i ↦ acl (Subfield.closure (Set.range fun j ↦ e j i)), fun j i ↦ t i j, w,
    fun i ↦ isAlgClosed_acl _, fun i x hx ↦ ?_, fun i j ↦ ?_, ht, hw⟩
  · exact mem_acl.2 (isAlgebraic_mono bot_le (mem_acl.1 hx))
  · exact le_acl _ (Subfield.subset_closure (Set.mem_range_self j))

omit [CharZero Ω] in
theorem AdmCoef.pos {e : Fin s → Ω} (h : AdmCoef G α κ e) : 0 < d := by
  obtain ⟨F, t, w, h⟩ := h
  exact h.1.pos

/-- The coefficients of a germ are those of an admissible hypersurface if and only if this is so for
almost all indices. -/
theorem admCoef_germ (G : GeneralTypeCrit) (hU : UniformForms)
    (hG : ∀ {Ω : Type} [Field Ω] (F E : Subfield Ω), G.GT F E ↔ IsGeneralType F E)
    (hZ : AlgebraicIndependent k Z) {e : Fin s → ι → Ω₀} :
    AdmCoef G.toGeneralTypeCore α κ (fun j ↦ germ U (e j)) ↔
      ∀ᶠ i in U, AdmCoef G.toGeneralTypeCore α κ fun j ↦ e j i := by
  have hk : IsAlgClosed (acl (⊥ : Subfield Ω₀)) := isAlgClosed_acl _
  constructor
  · intro h
    obtain ⟨F, t, w, hF, hkF, heF, ht, hw⟩ := exists_setting (ι := ι) hZ h.pos α κ e
    obtain ⟨F', t', w', h⟩ := h
    have h1 : IsAdmPt G.toGeneralTypeCore (prodField U F) α κ (fun j ↦ germ U (e j))
        (fun j ↦ germ U (t j)) (germ U w) := by
      refine h.transfer (fun p ↦ Iff.rfl) (fun j ↦ ?_) ?_ ?_
      · exact germ_mem_prodField.2 (Eventually.of_forall fun i ↦ heF i j)
      · exact algebraicIndependent_germ (Eventually.of_forall ht)
      · rw [hyp_germ]
        exact germ_eq_zero.2 (Eventually.of_forall hw)
    have hgen := GeneralTypeCore.genPt_eventually G (Eventually.of_forall hkF)
      (Eventually.of_forall ht) h1.1
    have hadm := eventually_adm G hU hG hF (Eventually.of_forall hkF) hgen h1.2
    filter_upwards [hgen, hadm] with i h2 h3 using ⟨F i, _, _, h2, h3⟩
  · intro h
    obtain ⟨i₀, hi₀⟩ := h.exists
    obtain ⟨F, t, w, hF, hkF, heF, ht, hw⟩ := exists_setting (ι := ι) hZ hi₀.pos α κ e
    have h1 : ∀ᶠ i in U, IsAdmPt G.toGeneralTypeCore (F i) α κ (fun j ↦ e j i) (fun j ↦ t j i)
        (w i) := by
      filter_upwards [h] with i hi
      obtain ⟨F', t', w', hi⟩ := hi
      exact hi.transfer (fun p ↦ Iff.rfl) (heF i) (ht i) (hw i)
    refine ⟨prodField U F, _, _, GenPt.germ (h1.mono fun i hi ↦ hi.1), ?_⟩
    exact (GeneralTypeCore.Adm.prod (k₀ := acl ⊥) (Eventually.of_forall hkF)
      (h1.mono fun i hi ↦ hi.2)).of_le le_sup_left (prodField_sup_closure_insert_le F t w)

/-- Finitely many polynomials decide whether a tuple is the tuple of coefficients of an admissible
hypersurface. -/
theorem exists_decides (G : GeneralTypeCrit) (hU : UniformForms)
    (hG : ∀ {Ω : Type} [Field Ω] (F E : Subfield Ω), G.GT F E ↔ IsGeneralType F E)
    (hZ : AlgebraicIndependent k Z) (α : Fin s → Fin r → ℕ) (κ : Fin s → Fin d) :
    ∃ Δ : Finset (MvPolynomial (Fin s) ℤ), ∀ e e' : Fin s → Ω₀,
      (∀ p ∈ Δ, MvPolynomial.aeval e p = 0 ↔ MvPolynomial.aeval e' p = 0) →
        AdmCoef G.toGeneralTypeCore α κ e → AdmCoef G.toGeneralTypeCore α κ e' := by
  classical
  by_contra hcon
  push Not at hcon
  choose e e' hee he he' using hcon
  let U : Ultrafilter (Finset (MvPolynomial (Fin s) ℤ)) := Ultrafilter.of atTop
  have hU' : ∀ p : MvPolynomial (Fin s) ℤ,
      ∀ᶠ Δ in (U : Filter (Finset (MvPolynomial (Fin s) ℤ))), p ∈ Δ := fun p ↦ by
    have h1 : ∀ᶠ Δ in (atTop : Filter (Finset (MvPolynomial (Fin s) ℤ))), p ∈ Δ := by
      filter_upwards [eventually_ge_atTop ({p} : Finset (MvPolynomial (Fin s) ℤ))] with Δ hΔ
      exact hΔ (Finset.mem_singleton_self p)
    exact Ultrafilter.of_le _ h1
  have h1 : AdmCoef G.toGeneralTypeCore α κ fun j ↦ germ U fun Δ ↦ e Δ j :=
    (admCoef_germ G hU hG hZ).2 (Eventually.of_forall he)
  have hqf : ∀ p : MvPolynomial (Fin s) ℤ,
      MvPolynomial.aeval (fun j ↦ germ U fun Δ ↦ e Δ j) p = 0 ↔
        MvPolynomial.aeval (fun j ↦ germ U fun Δ ↦ e' Δ j) p = 0 := by
    intro p
    rw [aeval_germ, aeval_germ, germ_eq_zero, germ_eq_zero]
    exact ⟨fun h ↦ by filter_upwards [h, hU' p] with Δ h2 h3 using (hee Δ p h3).1 h2,
      fun h ↦ by filter_upwards [h, hU' p] with Δ h2 h3 using (hee Δ p h3).2 h2⟩
  have h2 : AdmCoef G.toGeneralTypeCore α κ fun j ↦ germ U fun Δ ↦ e' Δ j := by
    obtain ⟨F, t, w, -, -, heF, ht, hw⟩ := exists_setting hZ h1.pos α κ fun j Δ ↦ e' Δ j
    obtain ⟨F', t', w', h1⟩ := h1
    refine ⟨prodField U F, fun j ↦ germ U (t j), germ U w, h1.transfer hqf (fun j ↦ ?_) ?_ ?_⟩
    · exact germ_mem_prodField.2 (Eventually.of_forall fun i ↦ heF i j)
    · exact algebraicIndependent_germ (Eventually.of_forall ht)
    · rw [hyp_germ]
      exact germ_eq_zero.2 (Eventually.of_forall hw)
  obtain ⟨Δ, h3⟩ := ((admCoef_germ G hU hG hZ).1 h2).exists
  exact he' Δ h3

end Compactness

/-- [CFT, Lemma 4.5] for hypersurfaces: the admissible varieties in a family form a constructible
set. -/
theorem exists_family (G : GeneralTypeCrit) (hU : UniformForms)
    (hG : ∀ {Ω : Type} [Field Ω] (F E : Subfield Ω), G.GT F E ↔ IsGeneralType F E)
    (α : Fin s → Fin r → ℕ) (κ : Fin s → Fin d) :
    ∃ θ : Finset (Finset (MvPolynomial (Fin s) ℤ) × MvPolynomial (Fin s) ℤ),
      ∀ {Ω : Type} [Field Ω] [CharZero Ω] (F : Subfield Ω) (e : Fin s → Ω), (∀ j, e j ∈ F) →
        ∀ (t : Fin r → Ω) (w : Ω), AlgebraicIndependent F t → hyp α κ e t w = 0 →
          ((∃ c ∈ θ, Holds c e) ↔
            LinearIndependent ↥(F ⊔ Subfield.closure (Set.range t)) (fun i : Fin d ↦ w ^ (i : ℕ)) ∧
              AdmFor G.GT F (F ⊔ Subfield.closure (insert w (Set.range t)))) := by
  classical
  obtain ⟨Ω₀, _, _, _, _, k, Z, -, hZ⟩ := exists_ambient ℕ
  obtain ⟨Δ, hΔ⟩ := exists_decides G hU hG hZ α κ
  let θ : Finset (Finset (MvPolynomial (Fin s) ℤ) × MvPolynomial (Fin s) ℤ) :=
    (Δ.powerset.filter fun S ↦ ∃ e : Fin s → Ω₀, AdmCoef G.toGeneralTypeCore α κ e ∧
      ∀ p ∈ Δ, MvPolynomial.aeval e p = 0 ↔ p ∈ S).image fun S ↦ (S, ∏ p ∈ Δ \ S, p)
  have hθ : ∀ e : Fin s → Ω₀, (∃ c ∈ θ, Holds c e) ↔ AdmCoef G.toGeneralTypeCore α κ e := by
    intro e
    constructor
    · rintro ⟨c, hc, h1, h2⟩
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨hSΔ, e', he', hS'⟩ := Finset.mem_filter.1 hS
      refine hΔ e' e (fun p hp ↦ (hS' p hp).trans ⟨fun h3 ↦ h1 p h3, fun h3 ↦ ?_⟩) he'
      by_contra h4
      rw [map_prod] at h2
      exact Finset.prod_ne_zero_iff.1 h2 p (Finset.mem_sdiff.2 ⟨hp, h4⟩) h3
    · intro he
      let S := Δ.filter fun p ↦ MvPolynomial.aeval e p = 0
      have hS : (S, ∏ p ∈ Δ \ S, p) ∈ θ := Finset.mem_image_of_mem _ (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), e, he, fun p hp ↦
          ⟨fun h ↦ Finset.mem_filter.2 ⟨hp, h⟩, fun h ↦ (Finset.mem_filter.1 h).2⟩⟩)
      refine ⟨_, hS, fun p hp ↦ (Finset.mem_filter.1 hp).2, ?_⟩
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.2 fun p hp h ↦ ?_
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
      exact h2 (Finset.mem_filter.2 ⟨h1, h⟩)
  refine ⟨θ, fun {Ω} _ _ F e he t w ht hw ↦ ?_⟩
  obtain ⟨e₀, hqf⟩ := exists_tuple_like hZ e
  have h1 : (∃ c ∈ θ, Holds c e) ↔ ∃ c ∈ θ, Holds c e₀ := by
    have h2 : ∀ c : Finset (MvPolynomial (Fin s) ℤ) × MvPolynomial (Fin s) ℤ,
        Holds c e ↔ Holds c e₀ := fun c ↦
      and_congr (forall₂_congr fun p _ ↦ hqf p) (not_congr (hqf c.2))
    exact exists_congr fun c ↦ and_congr_right fun _ ↦ h2 c
  have h2 : AdmCoef G.toGeneralTypeCore α κ e₀ ↔ IsAdmPt G.toGeneralTypeCore F α κ e t w := by
    constructor
    · rintro ⟨F', t', w', h⟩
      -- the algebraic closure of `Ω`
      let j := algebraMap Ω (AlgebraicClosure Ω)
      have h3 : IsAdmPt G.toGeneralTypeCore (F.map j) α κ (fun i ↦ j (e i)) (fun i ↦ j (t i))
          (j w) := by
        refine h.transfer (fun p ↦ ?_) (fun i ↦ ⟨_, he i, rfl⟩)
          ((algebraicIndependent_map_iff j).2 ht) (by rw [hyp_hom, hw, map_zero])
        rw [← hqf p, aeval_hom]
        exact (map_eq_zero j).symm
      refine ⟨(GenPt.map_iff j).1 h3.1, GeneralTypeCore.Adm.of_map j ?_⟩
      have h4 : (F ⊔ Subfield.closure (insert w (Set.range t))).map j =
          F.map j ⊔ Subfield.closure (insert (j w) (Set.range fun i ↦ j (t i))) := by
        rw [map_sup_closure, Set.image_insert_eq, ← Set.range_comp]
        rfl
      rw [h4]
      exact h3.2
    · intro h
      obtain ⟨F', t', w', -, -, heF, ht', hw'⟩ := exists_setting (ι := Unit) hZ h.1.pos α κ
        fun i _ ↦ e₀ i
      exact ⟨F' (), _, _, h.transfer hqf (heF ()) (ht' ()) (hw' ())⟩
  rw [h1, hθ, h2]
  exact ⟨fun h ↦ ⟨h.1.irr, h.2⟩, fun h ↦ ⟨⟨he, ht, hw, h.1⟩, h.2⟩⟩

end P0096
