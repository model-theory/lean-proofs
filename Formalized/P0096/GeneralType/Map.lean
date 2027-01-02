module

public import Formalized.P0096.GeneralType.Defs

/-!
# P0096: general type and isomorphisms

The property that an extension `E` of `F` is of general type depends only on the isomorphism type
of the extension.

## Main definitions

* `P0096.FldIso F E F' E' φ ψ`: the functions `φ` and `ψ` are inverse isomorphisms between the
  extensions `E` of `F` and `E'` of `F'`.

## Main statements

* `P0096.IsGeneralType.of_iso`.
* `P0096.isGeneralType_map`.
-/

@[expose] public section

namespace P0096

open MvPolynomial

variable {Ω Ω' : Type} [Field Ω] [Field Ω']

/-- The functions `φ` and `ψ` are inverse isomorphisms between the extensions `E` of `F` and `E'` of
`F'`. -/
structure FldIso (F E : Subfield Ω) (F' E' : Subfield Ω') (φ : Ω → Ω') (ψ : Ω' → Ω) : Prop where
  hom : HomOn φ (E : Set Ω)
  hom' : HomOn ψ (E' : Set Ω')
  maps : ∀ x ∈ E, φ x ∈ E'
  maps' : ∀ y ∈ E', ψ y ∈ E
  left : ∀ x ∈ E, ψ (φ x) = x
  right : ∀ y ∈ E', φ (ψ y) = y
  base : ∀ x ∈ F, φ x ∈ F'
  base' : ∀ y ∈ F', ψ y ∈ F
  le : F ≤ E
  le' : F' ≤ E'

namespace FldIso

variable {F E : Subfield Ω} {F' E' : Subfield Ω'} {φ : Ω → Ω'} {ψ : Ω' → Ω}
  (h : FldIso F E F' E' φ ψ)

include h

theorem symm : FldIso F' E' F E ψ φ :=
  ⟨h.hom', h.hom, h.maps', h.maps, h.right, h.left, h.base', h.base, h.le', h.le⟩

theorem isAlgebraic {K : Subfield Ω} {K' : Subfield Ω'} (hK : K ≤ E) (hKK : ∀ x ∈ K, φ x ∈ K')
    {x : Ω} (hx : x ∈ E) (hxK : IsAlgebraic K x) : IsAlgebraic K' (φ x) := by
  obtain ⟨p, hp, hpx⟩ := hxK
  let j : K →+* K' :=
    { toFun := fun a ↦ ⟨φ a, hKK a a.2⟩
      map_one' := Subtype.ext h.hom.one
      map_zero' := Subtype.ext h.hom.zero'
      map_add' := fun a b ↦ Subtype.ext (h.hom.add a (hK a.2) b (hK b.2))
      map_mul' := fun a b ↦ Subtype.ext (h.hom.mul a (hK a.2) b (hK b.2)) }
  refine ⟨p.map j, (Polynomial.map_ne_zero_iff j.injective).2 hp, ?_⟩
  let J : E.toSubring →+* Ω' := h.hom.toSubring.toHom
  let i : K →+* E.toSubring := (Subfield.subtype K).codRestrict E.toSubring fun a ↦ hK a.2
  have h1 : p.eval₂ i ⟨x, hx⟩ = 0 := by
    refine Subtype.ext ?_
    have h2 := Polynomial.hom_eval₂ p i E.toSubring.subtype ⟨x, hx⟩
    exact h2.trans hpx
  have h2 := Polynomial.hom_eval₂ p i J ⟨x, hx⟩
  rw [h1, map_zero] at h2
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact h2.symm

theorem fg {S : Finset Ω} (hS : E = F ⊔ Subfield.closure S) :
    ∃ S' : Finset Ω', E' = F' ⊔ Subfield.closure S' := by
  classical
  have hSE : (S : Set Ω) ⊆ E := by
    intro z hz
    rw [hS]
    exact mem_sup_closure hz
  refine ⟨S.image φ, le_antisymm (fun y hy ↦ ?_) (sup_closure_le.2 ⟨h.le', ?_⟩)⟩
  · rw [← h.right y hy]
    refine h.hom.maps_sup_closure (F := F) (S := S) hS.ge
      (fun x hx ↦ (le_sup_left : F' ≤ _) (h.base x hx)) (fun x hx ↦ mem_sup_closure ?_) ?_
    · exact Finset.mem_coe.2 (Finset.mem_image_of_mem φ hx)
    · rw [← hS]
      exact h.maps' y hy
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact h.maps x (hSE hx)

variable {d : ℕ} {t : Fin d → Ω} {δ : Fin d → Ω → Ω}

theorem coord (hC : Coord F E t δ) :
    Coord F' E' (fun i ↦ φ (t i)) fun i y ↦ φ (δ i (ψ y)) where
  le := h.le'
  mem i := h.maps _ (hC.mem i)
  alg y hy := by
    rw [← h.right y hy]
    have hle : F ⊔ Subfield.closure (Set.range t) ≤ E := sup_closure_le.2 ⟨hC.le, hC.range_subset⟩
    refine h.isAlgebraic hle (fun x hx ↦ ?_) (h.maps' y hy) (hC.alg _ (h.maps' y hy))
    refine h.hom.maps_sup_closure hle (fun x hx ↦ (le_sup_left : F' ≤ _) (h.base x hx)) ?_ hx
    rintro _ ⟨i, rfl⟩
    exact mem_sup_closure ⟨i, rfl⟩
  der i := by
    refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
    · have hx' := h.maps' x hx
      have hy' := h.maps' y hy
      rw [h.hom'.add x hx y hy, (hC.der i).add _ hx' _ hy',
        h.hom.add _ (hC.maps i _ hx') _ (hC.maps i _ hy')]
    · have hx' := h.maps' x hx
      have hy' := h.maps' y hy
      have hx'' := hC.maps i _ hx'
      have hy'' := hC.maps i _ hy'
      rw [h.hom'.mul x hx y hy, (hC.der i).mul _ hx' _ hy',
        h.hom.add _ (E.mul_mem hx' hy'') _ (E.mul_mem hy' hx''), h.hom.mul _ hx' _ hy'',
        h.hom.mul _ hy' _ hx'', h.right x hx, h.right y hy]
    · rw [(hC.der i).const _ (h.base' x hx), h.hom.zero']
  maps i y hy := h.maps _ (hC.maps i _ (h.maps' y hy))
  dual i j := by
    rw [h.left _ (hC.mem j), hC.dual]
    split_ifs
    · exact h.hom.one
    · exact h.hom.zero'

theorem jac_eq (hC : Coord F E t δ) {u : Fin d → Ω} (hu : ∀ j, u j ∈ E) :
    jac (fun i y ↦ φ (δ i (ψ y))) (fun j ↦ φ (u j)) = φ (jac δ u) := by
  let J : E.toSubring →+* Ω' := h.hom.toSubring.toHom
  let M : Matrix (Fin d) (Fin d) E.toSubring :=
    Matrix.of fun i j ↦ ⟨δ i (u j), hC.maps i _ (hu j)⟩
  have h1 : ((M.det : E.toSubring) : Ω) = jac δ u := RingHom.map_det E.toSubring.subtype M
  have h2 : J M.det = (J.mapMatrix M).det := RingHom.map_det J M
  rw [← h1]
  refine Eq.trans ?_ h2.symm
  rw [jac]
  congr 1
  ext i j
  simp only [Matrix.of_apply, h.left _ (hu j)]
  rfl

/-- The inverse image of a prime divisor. -/
theorem exists_isPrimeDiv {V' : Subring Ω'} (hV : IsPrimeDiv F' E' d V') :
    ∃ V : Subring Ω, IsPrimeDiv F E d V ∧ ∀ x ∈ V, φ x ∈ V' := by
  let V : Subring Ω :=
    { carrier := {x | x ∈ E ∧ φ x ∈ V'}
      mul_mem' := fun {x y} hx hy ↦ ⟨E.mul_mem hx.1 hy.1, by
        rw [h.hom.mul x hx.1 y hy.1]
        exact V'.mul_mem hx.2 hy.2⟩
      one_mem' := ⟨E.one_mem, by
        rw [h.hom.one]
        exact V'.one_mem⟩
      add_mem' := fun {x y} hx hy ↦ ⟨E.add_mem hx.1 hy.1, by
        rw [h.hom.add x hx.1 y hy.1]
        exact V'.add_mem hx.2 hy.2⟩
      zero_mem' := ⟨E.zero_mem, by
        rw [h.hom.zero']
        exact V'.zero_mem⟩
      neg_mem' := fun {x} hx ↦ ⟨E.neg_mem hx.1, by
        rw [h.hom.toSubring.neg hx.1]
        exact V'.neg_mem hx.2⟩ }
  have hV0 : ∀ x, x ∈ V ↔ x ∈ E ∧ φ x ∈ V' := fun x ↦ Iff.rfl
  refine ⟨V, ⟨⟨fun x hx ↦ hx.1, fun x hx ↦ ?_⟩, fun x hx ↦ ?_, ?_, ?_⟩, fun x hx ↦ hx.2⟩
  · rcases hV.val.total (φ x) (h.maps x hx) with h1 | h1
    · exact Or.inl ⟨hx, h1⟩
    · refine Or.inr ⟨E.inv_mem hx, ?_⟩
      rwa [h.hom.inv hx]
  · exact ⟨h.le hx, hV.const _ (h.base x hx)⟩
  · obtain ⟨y, hy, hyV⟩ := hV.ne
    refine ⟨ψ y, h.maps' y hy, fun h1 ↦ hyV ?_⟩
    rw [← h.right y hy]
    exact h1.2
  · obtain ⟨n, hn, w, hw⟩ := hV.res
    have hwE : ∀ i, w i ∈ E' := fun i ↦ hV.val.le _ (hw.1 i)
    refine ⟨n, hn, fun i ↦ ψ (w i), fun i ↦ ⟨h.maps' _ (hwE i), ?_⟩, fun p hp ↦ ?_⟩
    · rw [h.right _ (hwE i)]
      exact hw.1 i
    · let j : F →+* F' :=
        { toFun := fun a ↦ ⟨φ a, h.base a a.2⟩
          map_one' := Subtype.ext h.hom.one
          map_zero' := Subtype.ext h.hom.zero'
          map_add' := fun a b ↦ Subtype.ext (h.hom.add a (h.le a.2) b (h.le b.2))
          map_mul' := fun a b ↦ Subtype.ext (h.hom.mul a (h.le a.2) b (h.le b.2)) }
      let J : E.toSubring →+* Ω' := h.hom.toSubring.toHom
      let i : F →+* E.toSubring := (Subfield.subtype F).codRestrict E.toSubring fun a ↦ h.le a.2
      let a : E.toSubring := eval₂ i (fun k ↦ ⟨ψ (w k), h.maps' _ (hwE k)⟩) p
      have h1 : (a : Ω) = aeval (fun k ↦ ψ (w k)) p := by
        have h2 := MvPolynomial.hom_eval₂ p i E.toSubring.subtype
          fun k ↦ ⟨ψ (w k), h.maps' _ (hwE k)⟩
        exact h2
      have h2 : φ a = aeval w (MvPolynomial.map j p) := by
        have h3 := MvPolynomial.hom_eval₂ p i J fun k ↦ ⟨ψ (w k), h.maps' _ (hwE k)⟩
        rw [aeval_def, eval₂_map]
        refine h3.trans ?_
        congr 1
        funext k
        exact h.right _ (hwE k)
      obtain ⟨h3, h4⟩ := hw.2 (MvPolynomial.map j p) fun h5 ↦
        hp (MvPolynomial.map_injective j j.injective (by rw [h5, map_zero]))
      rw [← h2] at h3 h4
      rw [← h1]
      refine ⟨fun h5 ↦ h3 (by rw [h5, h.hom.zero']), E.inv_mem a.2, ?_⟩
      rwa [h.hom.inv a.2]

theorem regForm (hC : Coord F E t δ) {m : ℕ} {g : Ω} (hg : RegForm F E δ m g) :
    RegForm F' E' (fun i y ↦ φ (δ i (ψ y))) m (φ g) := by
  refine ⟨h.maps g hg.1, fun V' hV' ↦ ?_⟩
  obtain ⟨V, hV, hVV⟩ := h.exists_isPrimeDiv hV'
  obtain ⟨a, ha, u, hu, h1⟩ := hg.2 V hV
  have hu' : ∀ j, u j ∈ E := fun j ↦ hV.val.le _ (hu j)
  refine ⟨φ a, hVV a ha, fun j ↦ φ (u j), fun j ↦ hVV _ (hu j), ?_⟩
  rw [h.jac_eq hC hu', h1, h.hom.mul _ (hV.val.le a ha) _ (E.pow_mem (hC.jac_mem hu') m),
    h.hom.toSubring.pow (hC.jac_mem hu')]

end FldIso

variable {F E : Subfield Ω}

theorem formField_le {d : ℕ} {δ : Fin d → Ω → Ω} (hF : F ≤ E) (m : ℕ) :
    formField F E δ m ≤ E := by
  refine sup_closure_le.2 ⟨hF, ?_⟩
  rintro _ ⟨g, g', hg, hg', -, rfl⟩
  exact E.div_mem hg.1 hg'.1

/-- General type is preserved by isomorphisms. -/
theorem IsGeneralType.of_iso {F' E' : Subfield Ω'} {φ : Ω → Ω'} {ψ : Ω' → Ω}
    (h : FldIso F E F' E' φ ψ) (hG : IsGeneralType F E) : IsGeneralType F' E' := by
  obtain ⟨⟨S, hS⟩, d, t, δ, hC, m, hm, halg⟩ := hG
  refine ⟨h.fg hS, d, _, _, h.coord hC, m, hm, fun y hy ↦ ?_⟩
  rw [← h.right y hy]
  refine h.isAlgebraic (formField_le h.le m) (fun x hx ↦ ?_) (h.maps' y hy) (halg _ (h.maps' y hy))
  refine h.hom.maps_sup_closure (formField_le h.le m)
    (fun x hx ↦ (le_sup_left : F' ≤ _) (h.base x hx)) ?_ hx
  rintro _ ⟨g, g', hg, hg', h0, rfl⟩
  refine mem_sup_closure ⟨φ g, φ g', h.regForm hC hg, h.regForm hC hg',
    fun h1 ↦ h0 ((h.hom.eq_zero hg'.1).1 h1), ?_⟩
  rw [div_eq_mul_inv, h.hom.mul _ hg.1 _ (E.inv_mem hg'.1), h.hom.inv hg'.1, div_eq_mul_inv]

theorem fldIso_map (j : Ω →+* Ω') (hF : F ≤ E) :
    FldIso F E (F.map j) (E.map j) j (Function.invFun j) := by
  have h1 : ∀ x, Function.invFun j (j x) = x := Function.leftInverse_invFun j.injective
  refine ⟨homOn_of_hom j _, ⟨?_, ?_, ?_⟩, fun x hx ↦ ⟨x, hx, rfl⟩, ?_, fun x _ ↦ h1 x, ?_,
    fun x hx ↦ ⟨x, hx, rfl⟩, ?_, hF, ?_⟩
  · rw [← map_one j, h1]
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    rw [← map_add, h1, h1, h1]
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    rw [← map_mul, h1, h1, h1]
  · rintro _ ⟨x, hx, rfl⟩
    rw [h1]
    exact hx
  · rintro _ ⟨x, -, rfl⟩
    rw [h1]
  · rintro _ ⟨x, hx, rfl⟩
    rw [h1]
    exact hx
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hF hx, rfl⟩

/-- General type depends only on the isomorphism type of the extension. -/
theorem isGeneralType_map (j : Ω →+* Ω') (F E : Subfield Ω) :
    IsGeneralType (F.map j) (E.map j) ↔ IsGeneralType F E := by
  constructor
  · intro h
    have hF : F ≤ E := by
      obtain ⟨-, d, t, δ, hC, -⟩ := h
      intro x hx
      obtain ⟨y, hy, hyx⟩ := hC.le ⟨x, hx, rfl⟩
      rwa [← j.injective hyx]
    exact IsGeneralType.of_iso (fldIso_map j hF).symm h
  · intro h
    have hF : F ≤ E := by
      obtain ⟨-, d, t, δ, hC, -⟩ := h
      exact hC.le
    exact IsGeneralType.of_iso (fldIso_map j hF) h

end P0096
