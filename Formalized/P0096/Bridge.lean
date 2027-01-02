module

public import Formalized.P0096.FunctionField
public import Formalized.P0096.GeneralType.Birational
public import Formalized.P0096.GeneralType.Deep
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# P0096: the two descriptions of general type

In the proofs an extension of fields is a pair of subfields `F ≤ E` of one field, and derivations
and isomorphisms are total functions on this field. Here this is compared with the definitions of
`P0096.FunctionField`, and the four theorems of algebraic geometry that are stated there are
transferred.

## Main statements

* `P0096.generalType_iff`: if `j` is an embedding of `E` into a field, then `E` is of general type
  over `F` in the sense of `P0096.GeneralType` if and only if the image of `E` is so over the image
  of `F` in the sense of `P0096.IsGeneralType`.
* `P0096.deepFacts`: the hypotheses of `P0096.main_of_deepFacts` from the four theorems.
-/

@[expose] public section

namespace P0096

open MvPolynomial

/-! ### General type -/

section Compare

variable {F E : Type} [Field F] [Field E] [Algebra F E] {d : ℕ}

theorem adjoin_toSubfield (S : Set E) : (IntermediateField.adjoin F S).toSubfield =
    (algebraMap F E).fieldRange ⊔ Subfield.closure S := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union, ← RingHom.coe_fieldRange,
    Subfield.closure_eq]

theorem isAlgebraic_toSubfield (K : IntermediateField F E) (x : E) :
    IsAlgebraic K x ↔ IsAlgebraic K.toSubfield x := Iff.rfl

theorem Coordinates.coord (c : Coordinates F E d) :
    Coord (algebraMap F E).fieldRange ⊤ c.x (fun i ↦ c.partialDeriv i) where
  le := le_top
  mem _ := trivial
  alg x _ := by
    rw [← adjoin_toSubfield]
    exact c.isTranscendenceBasis.isAlgebraic_field.isAlgebraic x
  der i := ⟨fun x _ y _ ↦ map_add _ x y, fun x _ y _ ↦ by simp [Derivation.leibniz], by
    rintro _ ⟨a, rfl⟩
    exact (c.partialDeriv i).map_algebraMap a⟩
  maps _ _ _ := trivial
  dual := c.partialDeriv_apply

/-- Polynomials over the image of `F` come from polynomials over `F`. -/
theorem exists_map_fieldRange {σ : Type*} (p : MvPolynomial σ (algebraMap F E).fieldRange) :
    ∃ q : MvPolynomial σ F, (p = 0 ↔ q = 0) ∧ ∀ w : σ → E, aeval w p = aeval w q := by
  let f : F →+* (algebraMap F E).fieldRange := (algebraMap F E).rangeRestrictField
  have hf : Function.Bijective f := (algebraMap F E).rangeRestrictField_bijective
  obtain ⟨q, rfl⟩ := map_surjective f hf.2 p
  refine ⟨q, map_eq_zero_iff _ (map_injective f hf.1), fun w ↦ ?_⟩
  rw [aeval_def, eval₂_map, aeval_def]
  rfl

theorem exists_map_fieldRange' {σ : Type*} (q : MvPolynomial σ F) :
    ∃ p : MvPolynomial σ (algebraMap F E).fieldRange,
      (p = 0 ↔ q = 0) ∧ ∀ w : σ → E, aeval w p = aeval w q := by
  let f : F →+* (algebraMap F E).fieldRange := (algebraMap F E).rangeRestrictField
  have hf : Function.Bijective f := (algebraMap F E).rangeRestrictField_bijective
  refine ⟨map f q, map_eq_zero_iff _ (map_injective f hf.1), fun w ↦ ?_⟩
  rw [aeval_def, eval₂_map, aeval_def]
  rfl

theorem exists_coordinates [CharZero E] {t : Fin d → E} {δ : Fin d → E → E}
    (h : Coord (algebraMap F E).fieldRange ⊤ t δ) :
    ∃ c : Coordinates F E d, c.x = t ∧ (fun i ↦ ⇑(c.partialDeriv i)) = δ := by
  have hind : AlgebraicIndependent F t := by
    rw [algebraicIndependent_iff]
    intro q hq
    obtain ⟨p, h1, h2⟩ := exists_map_fieldRange' (E := E) q
    exact h1.1 (algebraicIndependent_iff.1 h.algebraicIndependent p ((h2 t).trans hq))
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range t)) E := ⟨fun x ↦ by
    rw [isAlgebraic_toSubfield, adjoin_toSubfield]
    exact h.alg x trivial⟩
  have hbas : IsTranscendenceBasis F t := by
    refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨hind, ?_⟩
    open scoped IntermediateField.algebraAdjoinAdjoin in
    exact (IsFractionRing.comap_isAlgebraic_iff (A := Algebra.adjoin F (Set.range t))
      (K := IntermediateField.adjoin F (Set.range t)) (C := E)).2 halg
  have hc : ∀ i (a : F), δ i (algebraMap F E a) = 0 := fun i a ↦ (h.der i).const _ ⟨a, rfl⟩
  let D : Fin d → Derivation F E E := fun i ↦ Derivation.mk'
    { toFun := δ i
      map_add' := fun x y ↦ (h.der i).add x trivial y trivial
      map_smul' := fun a x ↦ by
        rw [Algebra.smul_def, (h.der i).mul _ trivial _ trivial, hc, mul_zero, add_zero,
          RingHom.id_apply, Algebra.smul_def] }
    fun x y ↦ (h.der i).mul x trivial y trivial
  exact ⟨⟨t, hbas, D, h.dual⟩, rfl, rfl⟩

/-! ### Regular forms -/

theorem valuation_eq_one_iff {V : ValuationSubring E} {x : E} :
    V.valuation x = 1 ↔ x ∈ V ∧ x ≠ 0 ∧ x⁻¹ ∈ V := by
  constructor
  · intro h
    refine ⟨(V.valuation_le_one_iff x).1 h.le, ?_, (V.valuation_le_one_iff _).1 ?_⟩
    · rintro rfl
      simp at h
    · rw [map_inv₀, h, inv_one]
  · rintro ⟨h1, h2, h3⟩
    refine le_antisymm ((V.valuation_le_one_iff x).2 h1) ?_
    have h4 := (V.valuation_le_one_iff _).2 h3
    rw [map_inv₀] at h4
    exact (inv_le_one₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 h2))).1 h4

theorem isPrimeDivisor_iff {V : ValuationSubring E} : IsPrimeDivisor F d V ↔
    IsPrimeDiv (algebraMap F E).fieldRange ⊤ d V.toSubring := by
  constructor
  · intro h
    refine ⟨⟨fun _ _ ↦ trivial, fun x _ ↦ V.mem_or_inv_mem x⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact h.algebraMap_mem a
    · by_contra hcon
      push Not at hcon
      exact h.ne_top (top_le_iff.1 fun x _ ↦ hcon x trivial)
    · obtain ⟨n, w, hn, hw⟩ := h.exists_residues
      refine ⟨n, hn, w, fun i ↦ ?_, fun p hp ↦ ?_⟩
      · have h1 := (valuation_eq_one_iff.1 (hw (X i) (X_ne_zero i))).1
        rwa [aeval_X] at h1
      · obtain ⟨q, h1, h2⟩ := exists_map_fieldRange p
        rw [h2]
        exact (valuation_eq_one_iff.1 (hw q fun h3 ↦ hp (h1.2 h3))).2
  · intro h
    refine ⟨fun a ↦ h.const _ ⟨a, rfl⟩, ?_, ?_⟩
    · rintro rfl
      obtain ⟨x, -, hx⟩ := h.ne
      exact hx trivial
    · obtain ⟨n, hn, w, hw, hwp⟩ := h.res
      refine ⟨n, w, hn, fun q hq ↦ valuation_eq_one_iff.2 ?_⟩
      obtain ⟨p, h1, h2⟩ := exists_map_fieldRange' (E := E) q
      refine ⟨?_, ?_⟩
      · rw [aeval_def, eval₂_eq']
        refine V.toSubring.sum_mem fun m _ ↦ V.toSubring.mul_mem (h.const _ ⟨_, rfl⟩) ?_
        exact V.toSubring.prod_mem fun i _ ↦ V.toSubring.pow_mem (hw i) _
      · rw [← h2]
        exact hwp p fun h3 ↦ hq (h1.1 h3)

theorem Coordinates.isRegular_iff (c : Coordinates F E d) {m : ℕ} {g : E} : c.IsRegular m g ↔
    RegForm (algebraMap F E).fieldRange ⊤ (fun i ↦ c.partialDeriv i) m g := by
  constructor
  · intro h
    refine ⟨trivial, fun V hV ↦ ?_⟩
    let V' : ValuationSubring E := ⟨V, fun x ↦ hV.val.total x trivial⟩
    exact h V' (isPrimeDivisor_iff.2 hV)
  · intro h V hV
    exact h.2 _ (isPrimeDivisor_iff.1 hV)

theorem Coordinates.formField_toSubfield (c : Coordinates F E d) (m : ℕ) :
    (c.formField m).toSubfield =
      P0096.formField (algebraMap F E).fieldRange ⊤ (fun i ↦ c.partialDeriv i) m := by
  rw [Coordinates.formField, adjoin_toSubfield]
  simp only [Coordinates.isRegular_iff]
  rfl

theorem Coordinates.isAlgebraic_formField_iff (c : Coordinates F E d) (m : ℕ) :
    Algebra.IsAlgebraic (c.formField m) E ↔ ∀ x ∈ (⊤ : Subfield E), IsAlgebraic
      (P0096.formField (algebraMap F E).fieldRange ⊤ (fun i ↦ c.partialDeriv i) m) x := by
  rw [← c.formField_toSubfield]
  exact ⟨fun h x _ ↦ h.isAlgebraic x, fun h ↦ ⟨fun x ↦ h x trivial⟩⟩

theorem fg_iff : (⊤ : IntermediateField F E).FG ↔
    ∃ S : Finset E, (⊤ : Subfield E) = (algebraMap F E).fieldRange ⊔ Subfield.closure S := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_⟩
    rw [← adjoin_toSubfield, hS]
    rfl
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_⟩
    rw [← adjoin_toSubfield] at hS
    refine top_le_iff.1 fun x _ ↦ ?_
    have h1 : x ∈ (⊤ : Subfield E) := trivial
    rwa [hS] at h1

/-- It is enough that the function field is algebraic over the field that is generated by the
quotients of regular forms. -/
theorem generalType_iff_algebraic [CharZero E] : GeneralType F E ↔ (⊤ : IntermediateField F E).FG ∧
    ∃ (d : ℕ) (c : Coordinates F E d) (m : ℕ), 0 < m ∧ Algebra.IsAlgebraic (c.formField m) E := by
  constructor
  · rintro ⟨hfg, d, c, m, hm, h⟩
    refine ⟨hfg, d, c, m, hm, ⟨fun x ↦ ?_⟩⟩
    have hx : x ∈ c.formField m := h ▸ IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : c.formField m)
  · rintro ⟨hfg, d, c, m, hm, h⟩
    have hG : IsGeneralType (algebraMap F E).fieldRange ⊤ :=
      ⟨fg_iff.1 hfg, d, c.x, _, c.coord, m, hm, (c.isAlgebraic_formField_iff m).1 h⟩
    obtain ⟨M, hM, hME⟩ := hG.exists_formField_eq c.coord
    refine ⟨hfg, d, c, M, hM, top_le_iff.1 fun x _ ↦ ?_⟩
    have hx : x ∈ (c.formField M).toSubfield := by
      rw [c.formField_toSubfield, hME]
      trivial
    exact hx

theorem generalType_iff_top [CharZero E] :
    GeneralType F E ↔ IsGeneralType (algebraMap F E).fieldRange ⊤ := by
  rw [generalType_iff_algebraic]
  constructor
  · rintro ⟨hfg, d, c, m, hm, h⟩
    exact ⟨fg_iff.1 hfg, d, c.x, _, c.coord, m, hm, (c.isAlgebraic_formField_iff m).1 h⟩
  · rintro ⟨hfg, d, t, δ, hC, m, hm, h⟩
    obtain ⟨c, rfl, rfl⟩ := exists_coordinates hC
    exact ⟨fg_iff.2 hfg, d, c, m, hm, (c.isAlgebraic_formField_iff m).2 h⟩

/-- The two definitions of general type agree. -/
theorem generalType_iff {Ω : Type} [Field Ω] [CharZero Ω] (j : E →+* Ω) :
    GeneralType F E ↔ IsGeneralType (j.comp (algebraMap F E)).fieldRange j.fieldRange := by
  have : CharZero E := charZero_of_injective_ringHom (f := Nat.castRingHom E) (by
    intro a b hab
    have h1 := congrArg j hab
    simpa using h1)
  rw [generalType_iff_top, ← isGeneralType_map j, ← RingHom.fieldRange_eq_map,
    RingHom.map_fieldRange]

end Compare

/-! ### The four theorems -/

section Transfer

variable {Ω : Type} [Field Ω] [CharZero Ω]

omit [CharZero Ω] in
theorem IsGeneralType.base_le {F E : Subfield Ω} (h : IsGeneralType F E) : F ≤ E := by
  obtain ⟨-, d, t, δ, hC, -⟩ := h
  exact hC.le

/-- For subfields the first definition is used with the inclusion. -/
theorem isGeneralType_iff_generalType {F E : Subfield Ω} (h : F ≤ E) :
    letI := (Subfield.inclusion h).toAlgebra
    IsGeneralType F E ↔ GeneralType F E := by
  let := (Subfield.inclusion h).toAlgebra
  have h1 := generalType_iff (F := F) (E := E) E.subtype
  have h2 : (E.subtype.comp (algebraMap F E)).fieldRange = F := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [h2, Subfield.fieldRange_subtype] at h1
  exact h1.symm

theorem Additivity.fibre (h : Additivity) (k : Subfield Ω) [IsAlgClosed k] {E E' : Subfield Ω}
    (h1 : IsGeneralType k E) (h2 : IsGeneralType E E') : IsGeneralType k E' := by
  have hkE : k ≤ E := h1.base_le
  have hEE' : E ≤ E' := h2.base_le
  let := (Subfield.inclusion hkE).toAlgebra
  let := (Subfield.inclusion hEE').toAlgebra
  let := (Subfield.inclusion (hkE.trans hEE')).toAlgebra
  have : IsScalarTower k E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (isGeneralType_iff_generalType (hkE.trans hEE')).2 (h k E E'
    ((isGeneralType_iff_generalType hkE).1 h1) ((isGeneralType_iff_generalType hEE').1 h2))

theorem generalType_adjoin_iff {k : Type} [Field k] [Algebra k Ω] (S : Set Ω) :
    GeneralType k (IntermediateField.adjoin k S) ↔
      IsGeneralType (algebraMap k Ω).fieldRange ((algebraMap k Ω).fieldRange ⊔
        Subfield.closure S) := by
  rw [generalType_iff (IntermediateField.adjoin k S).val.toRingHom, ← adjoin_toSubfield]
  have h1 : (IntermediateField.adjoin k S).val.toRingHom.fieldRange =
      (IntermediateField.adjoin k S).toSubfield := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [h1]
  rfl

theorem GeometricLang.isOpen (h : GeometricLang) {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Algebra k Ω] {m : ℕ} (a : Fin m → Ω) (ha : IsGeneralType (algebraMap k Ω).fieldRange
      ((algebraMap k Ω).fieldRange ⊔ Subfield.closure (Set.range a))) :
    ∃ c : Finset (MvPolynomial (Fin m) k) × MvPolynomial (Fin m) k, Holds c a ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (a' : Fin m → Ω'), Holds c a' →
        IsGeneralType (algebraMap k Ω').fieldRange
          ((algebraMap k Ω').fieldRange ⊔ Subfield.closure (Set.range a')) := by
  obtain ⟨q, hq, hopen⟩ := h k Ω m a ((generalType_adjoin_iff _).2 ha)
  obtain ⟨P, hP⟩ := (isNoetherianRing_iff_ideal_fg _).1 inferInstance
    (RingHom.ker (aeval a : MvPolynomial (Fin m) k →ₐ[k] Ω).toRingHom)
  refine ⟨(P, q), ⟨fun p hp ↦ ?_, hq⟩, fun Ω' _ _ a' ha' ↦ ?_⟩
  · have h1 : p ∈ RingHom.ker (aeval a : MvPolynomial (Fin m) k →ₐ[k] Ω).toRingHom := by
      rw [← hP]
      exact Ideal.subset_span hp
    exact h1
  · have : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap k Ω').injective
    refine (generalType_adjoin_iff _).1 (hopen Ω' a' (fun p hp ↦ ?_) ha'.2)
    have h1 : Ideal.span (P : Set (MvPolynomial (Fin m) k)) ≤
        RingHom.ker (aeval a' : MvPolynomial (Fin m) k →ₐ[k] Ω').toRingHom :=
      Ideal.span_le.2 fun p hp ↦ ha'.1 p hp
    have h2 : p ∈ RingHom.ker (aeval a : MvPolynomial (Fin m) k →ₐ[k] Ω).toRingHom := hp
    rw [← hP] at h2
    exact h1 h2

theorem UniformPluricanonicalMaps.uniformForms (h : UniformPluricanonicalMaps) :
    UniformForms := by
  intro d
  obtain ⟨m, hm, h⟩ := h d
  refine ⟨m, hm, fun {Ω} _ _ k E _ t δ hC hG ↦ ?_⟩
  let := (Subfield.inclusion hC.le).toAlgebra
  let K := (algebraMap k E).fieldRange
  have h1 : K.map E.subtype = k := by
    ext x
    exact ⟨fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩⟩
  have h2 : (⊤ : Subfield E).map E.subtype = E := by
    rw [← RingHom.fieldRange_eq_map, Subfield.fieldRange_subtype]
  have hiso := fldIso_map (F := K) (E := ⊤) E.subtype le_top
  rw [h1, h2] at hiso
  obtain ⟨c, -, -⟩ := exists_coordinates (F := k) (E := E) (hiso.symm.coord hC)
  have h3 := (c.isAlgebraic_formField_iff m).1
    (h k E c ((isGeneralType_iff_generalType hC.le).1 hG))
  intro x hx
  let δ' : Fin d → Ω → Ω := fun i y ↦ E.subtype (c.partialDeriv i (Function.invFun E.subtype y))
  have h4 : ∀ y ∈ formField K ⊤ (fun i ↦ c.partialDeriv i) m,
      E.subtype y ∈ formField k E δ' m := by
    intro y hy
    refine hiso.hom.maps_sup_closure (formField_le le_top m)
      (fun x hx ↦ (le_sup_left : k ≤ _) (hiso.base x hx)) ?_ hy
    rintro _ ⟨g, g', hg, hg', h0, rfl⟩
    exact mem_sup_closure ⟨g, g', hiso.regForm c.coord hg, hiso.regForm c.coord hg',
      fun h1 ↦ h0 (Subtype.ext h1), rfl⟩
  have h5 : IsAlgebraic (formField k E δ' m) x :=
    hiso.isAlgebraic (formField_le le_top m) h4 (x := ⟨x, hx⟩) trivial (h3 _ trivial)
  exact isAlgebraic_mono (formField_change (hiso.coord c.coord) hC) h5

omit [CharZero Ω] in
theorem fg_of_eq_sup {k F : Subfield Ω} (hkF : k ≤ F) {S : Finset Ω}
    (hF : F = k ⊔ Subfield.closure (S : Set Ω)) :
    letI := (Subfield.inclusion hkF).toAlgebra
    (⊤ : IntermediateField k F).FG := by
  classical
  let := (Subfield.inclusion hkF).toAlgebra
  let S' : Finset F := S.subtype (· ∈ F)
  refine fg_iff.2 ⟨S', (top_le_iff.1 ?_).symm⟩
  rintro ⟨x, hx⟩ -
  let K := (algebraMap k F).fieldRange ⊔ Subfield.closure (S' : Set F)
  have h1 : F ≤ K.map F.subtype := by
    conv_lhs => rw [hF]
    refine sup_closure_le.2 ⟨fun y hy ↦ ⟨⟨y, hkF hy⟩, ?_, rfl⟩, fun y hy ↦ ?_⟩
    · exact (le_sup_left : (algebraMap k F).fieldRange ≤ K) ⟨⟨y, hy⟩, rfl⟩
    · have h2 : y ∈ F := by
        rw [hF]
        exact mem_sup_closure hy
      exact ⟨⟨y, h2⟩, mem_sup_closure (Finset.mem_coe.2 (Finset.mem_subtype.2 hy)), rfl⟩
  obtain ⟨y, hy, hyx⟩ := h1 hx
  have h2 : y = ⟨x, hx⟩ := Subtype.ext hyx
  exact h2 ▸ hy

omit [CharZero Ω] in
/-- Linear disjointness in the sense of `P0096.LinDisj` and in that of the library. -/
theorem linearDisjoint_of_linDisj {F L : Type} [Field F] [Field L] [Algebra F L] (j : L →+* Ω)
    {A B : IntermediateField F L} (h : LinDisj (j.comp (algebraMap F L)).fieldRange
      (A.toSubfield.map j) (B.toSubfield.map j)) : A.LinearDisjoint B := by
  classical
  let a := Module.Basis.ofVectorSpace F A
  refine IntermediateField.LinearDisjoint.of_basis_left a ?_
  refine linearIndependent_iff_linearIndepOn_finset.2 fun s ↦ ?_
  change LinearIndependent B fun i : s ↦ ((a i : A) : L)
  have h1 : LinearIndependent (j.comp (algebraMap F L)).fieldRange
      fun i : s ↦ j ((a i : A) : L) := by
    rw [linInd_iff]
    intro g hg hs i
    choose x hx using hg
    have h2 : LinearIndependent F fun i : s ↦ a i :=
      linearIndependent_iff_linearIndepOn_finset.1 a.linearIndependent s
    rw [Fintype.linearIndependent_iff] at h2
    have h3 : ∑ i : s, x i • (a i : A) = 0 := by
      refine Subtype.ext (j.injective ?_)
      rw [ZeroMemClass.coe_zero, map_zero, ← hs, IntermediateField.coe_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hx i, IntermediateField.coe_smul, Algebra.smul_def, map_mul]
      rfl
    have h4 := h2 x h3 i
    rw [← hx i, h4, map_zero]
  have h5 := h.linInd (v := fun i : s ↦ j ((a i : A) : L)) (fun i ↦ ⟨_, (a i : A).2, rfl⟩) h1
  rw [linInd_iff] at h5
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h6 := h5 (fun i ↦ j (g i : L)) (fun i ↦ ⟨_, (g i).2, rfl⟩) (by
    have h7 := congrArg j hg
    rw [map_sum, map_zero] at h7
    rw [← h7]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul]
    rfl) i
  exact Subtype.ext ((map_eq_zero j).1 h6)

/-- The theorem on fibered powers for embeddings `ψ i` of a field `E` into a large field. -/
theorem FiberedPowers.exists_subfield (h : FiberedPowers) {k F E : Subfield Ω} [IsAlgClosed k]
    (hkF : k ≤ F) {S : Finset Ω} (hS : F = k ⊔ Subfield.closure (S : Set Ω))
    (hG : IsGeneralType F E) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ {Ω' : Type} [Field Ω'] [CharZero Ω'] (j : Ω →+* Ω') (ψ : Fin m → E →+* Ω'),
      (∀ i (x : E), (x : Ω) ∈ F → ψ i x = j x) →
      (∀ i, LinDisj (F.map j) (ψ i).fieldRange (F.map j ⊔ ⨆ l, ⨆ _ : l < i, (ψ l).fieldRange)) →
      ∃ E₀ : Subfield Ω', E₀ ≤ ⨆ i, (ψ i).fieldRange ∧ IsGeneralType (k.map j) E₀ ∧
        ∀ i l, (ψ i).fieldRange ≤ (F.map j ⊔ E₀) ⊔ (ψ l).fieldRange := by
  have hFE : F ≤ E := hG.base_le
  let := (Subfield.inclusion hkF).toAlgebra
  let := (Subfield.inclusion hFE).toAlgebra
  obtain ⟨m, hm, hm'⟩ := h k F E (fg_of_eq_sup hkF hS) ((isGeneralType_iff_generalType hFE).1 hG)
  refine ⟨m, hm, fun {Ω'} _ _ j ψ hψ hdisj ↦ ?_⟩
  let L : Subfield Ω' := ⨆ i, (ψ i).fieldRange
  have hψL : ∀ i x, ψ i x ∈ L := fun i x ↦ (le_iSup (fun i ↦ (ψ i).fieldRange) i) ⟨x, rfl⟩
  have hjL : ∀ x : F, j x ∈ L := fun x ↦ by
    rw [← hψ ⟨0, by lia⟩ ⟨x, hFE x.2⟩ x.2]
    exact hψL _ _
  let jF : F →+* L := (j.comp F.subtype).codRestrict L hjL
  let := jF.toAlgebra
  let := (jF.comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let σ : Fin m → E →ₐ[F] L := fun i ↦
    { toRingHom := (ψ i).codRestrict L (hψL i)
      commutes' := fun x ↦ Subtype.ext (hψ i ⟨x, hFE x.2⟩ x.2) }
  have hσ : ∀ i, (σ i).fieldRange.toSubfield.map L.subtype = (ψ i).fieldRange := by
    intro i
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, rfl⟩
  have hFj : (L.subtype.comp (algebraMap F L)).fieldRange = F.map j := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, y.2, hy⟩, fun ⟨y, hy, hyx⟩ ↦ ⟨⟨y, hy⟩, hyx⟩⟩
  have hkj : ∀ x : k, L.subtype (algebraMap k L x) = j x := fun _ ↦ rfl
  have hsup : ⨆ i, (σ i).fieldRange = ⊤ := by
    refine top_le_iff.1 fun x _ ↦ ?_
    have h1 : L ≤ (⨆ i, (σ i).fieldRange).toSubfield.map L.subtype := iSup_le fun i ↦ by
      rw [← hσ i]
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, (le_iSup (fun i ↦ (σ i).fieldRange) i) hy, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h1 x.2
    rwa [← Subtype.ext hyx]
  have hlin : ∀ i, (σ i).fieldRange.LinearDisjoint
      ↥(⨆ l : Fin m, ⨆ _ : l < i, (σ l).fieldRange) := by
    intro i
    refine linearDisjoint_of_linDisj L.subtype ?_
    rw [hσ, hFj]
    refine (hdisj i).mono_right ?_
    let B := F.map j ⊔ ⨆ l, ⨆ _ : l < i, (ψ l).fieldRange
    let B' : IntermediateField F L := (B.comap L.subtype).toIntermediateField fun x ↦
      (le_sup_left : F.map j ≤ B) ⟨x, x.2, rfl⟩
    have h1 : (⨆ l : Fin m, ⨆ _ : l < i, (σ l).fieldRange) ≤ B' := by
      refine iSup_le fun l ↦ iSup_le fun hl ↦ ?_
      rintro _ ⟨y, rfl⟩
      exact (le_sup_right : _ ≤ B) ((le_iSup₂ (f := fun l (_ : l < i) ↦ (ψ l).fieldRange) l hl)
        ⟨y, rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    exact h1 hx
  obtain ⟨W, hW, hWσ⟩ := hm' L σ hsup hlin
  let j₀ : W →+* Ω' := L.subtype.comp W.val.toRingHom
  have h1 := (generalType_iff j₀).1 hW
  have h2 : (j₀.comp (algebraMap k W)).fieldRange = k.map j := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, y.2, hy⟩, fun ⟨y, hy, hyx⟩ ↦ ⟨⟨y, hy⟩, hyx⟩⟩
  rw [h2] at h1
  refine ⟨j₀.fieldRange, ?_, h1, fun i l ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact (y : L).2
  · let B := (F.map j ⊔ j₀.fieldRange) ⊔ (ψ l).fieldRange
    let B' : IntermediateField F L := (B.comap L.subtype).toIntermediateField fun x ↦
      ((le_sup_left.trans le_sup_left : F.map j ≤ B)) ⟨x, x.2, rfl⟩
    have h3 : IntermediateField.adjoin F ((W : Set L) ∪ (σ l).fieldRange) ≤ B' := by
      refine IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_)
      · intro x hx
        exact (le_sup_right.trans le_sup_left : j₀.fieldRange ≤ B) ⟨⟨x, hx⟩, rfl⟩
      · rintro _ ⟨y, rfl⟩
        exact (le_sup_right : _ ≤ B) ⟨y, rfl⟩
    rintro _ ⟨y, rfl⟩
    exact h3 (hWσ i l ⟨y, rfl⟩)

theorem FiberedPowers.fiberedPowerFor (h : FiberedPowers) : FiberedPowerFor IsGeneralType := by
  classical
  intro Ω _ _ k F _ r d s α κ e t w hF hp hG
  have hkF : k ≤ F := hF ▸ le_sup_left
  obtain ⟨m, hm, hm'⟩ := h.exists_subfield hkF (S := Finset.univ.image e) (by simpa using hF) hG
  refine ⟨m, hm, fun {Ω'} _ _ j T W hgen ↦ ?_⟩
  let P : ℕ → Subfield Ω' := fun i ↦ F.map j ⊔
    Subfield.closure (insert (W i) (Set.range (T i)))
  have h1 : ∀ i : Fin m, ∃ ψ : Ω → Ω', ∃ hψ : HomOn ψ ((F ⊔ Subfield.closure
      (insert w (Set.range t)) : Subfield Ω) : Set Ω), (∀ x ∈ F, ψ x = j x) ∧
        hψ.toFieldHom.fieldRange = P i := by
    intro i
    have h2 := (hgen i i.2).mono (le_sup_left : F.map j ≤ _) fun l ↦ ⟨e l, hp.coef l, rfl⟩
    obtain ⟨ψ, hψ, hψF, hψt, hψw⟩ := hp.exists_iso (homOn_of_hom j _)
      (L' := F.map j) (fun x hx ↦ ⟨x, hx, rfl⟩) h2
    refine ⟨ψ, hψ, hψF, le_antisymm ?_ (sup_closure_le.2 ⟨?_, ?_⟩)⟩
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      refine hψ.maps_sup_closure le_rfl (fun y hy ↦ ?_) (fun y hy ↦ ?_) hx
      · rw [hψF y hy]
        exact (le_sup_left : F.map j ≤ P i) ⟨y, hy, rfl⟩
      · rcases hy with rfl | ⟨b, rfl⟩
        · rw [hψw]
          exact mem_sup_closure (Set.mem_insert _ _)
        · rw [hψt]
          exact mem_sup_closure (Set.mem_insert_of_mem _ (Set.mem_range_self b))
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, (le_sup_left : F ≤ _) hx⟩, hψF x hx⟩
    · rintro _ (rfl | ⟨b, rfl⟩)
      · exact ⟨⟨w, mem_sup_closure (Set.mem_insert _ _)⟩, hψw⟩
      · exact ⟨⟨t b, mem_sup_closure (Set.mem_insert_of_mem _ (Set.mem_range_self b))⟩, hψt b⟩
  choose ψ hψ hψF hψP using h1
  have hle : ∀ n l : ℕ, l < n → P l ≤ F.map j ⊔
      Subfield.closure (⋃ l < n, insert (W l) (Set.range (T l))) := fun n l hl ↦
    sup_le_sup_left (Subfield.closure_mono (Set.subset_iUnion₂
      (s := fun l (_ : l < n) ↦ insert (W l) (Set.range (T l))) l hl)) _
  obtain ⟨E₀, h2, h3, h4⟩ := hm' j (fun i ↦ (hψ i).toFieldHom) (fun i x hx ↦ hψF i x hx)
    fun i ↦ by
      simp only [hψP]
      refine ((hgen i i.2).linDisj (le_sup_left : F.map j ≤ _) fun l ↦
        ⟨e l, hp.coef l, rfl⟩).mono_right (sup_le le_sup_left (iSup_le fun l ↦ iSup_le fun hl ↦ ?_))
      exact hle i l hl
  simp only [hψP] at h2 h4
  refine ⟨E₀, h2.trans (iSup_le fun i ↦ hle m i i.2), h3, fun i hi l hl x hx ↦ ?_⟩
  have h5 : (F.map j ⊔ E₀) ⊔ P l ≤
      (F.map j ⊔ E₀) ⊔ Subfield.closure (insert (W l) (Set.range (T l))) :=
    sup_le le_sup_left (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  exact h5 (h4 ⟨i, hi⟩ ⟨l, hl⟩ (mem_sup_closure hx))

end Transfer

/-- The hypotheses of `P0096.main_of_deepFacts` from the four theorems. -/
theorem deepFacts (h₁ : Additivity) (h₂ : GeometricLang) (h₃ : UniformPluricanonicalMaps)
    (h₄ : FiberedPowers) : DeepFacts where
  fibre k _ _ _ := h₁.fibre k
  isOpen {k Ω} _ _ _ _ _ m a := by
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
    exact h₂.isOpen a
  uniform := h₃.uniformForms
  fiberedPower := h₄.fiberedPowerFor

end P0096
