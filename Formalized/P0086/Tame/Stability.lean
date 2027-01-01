module

public import Formalized.P0086.Tame.BaseTransport
public import Formalized.P0086.Tame.Basic
public import Formalized.P0086.Tame.GaussOrthogonal
public import Formalized.P0086.Tame.LocalGlobal
import Mathlib.FieldTheory.Normal.Closure

/-!
# P0086: the generalized stability theorem for one element

Let `(C, v)` be a henselian and defectless field, and let `t` be value transcendental or residue
transcendental over `C`. Then the henselization of `C(t)` is defectless
(`ValuationSubring.IsDefectless.henselization`).

For an algebraically closed field `C` this follows from
`ValuationSubring.finrank_le_sum_localDegree`. In general let `K₁` be the algebraic closure of `C`.
A finite extension of `H = C(t)ʰ` has an orthogonal basis after a change to the field `H K₁`. The
basis is defined over a finite extension of `C`, which has an orthogonal basis over `C`, because `C`
is defectless.
-/

@[expose] public section

open IsLocalRing Module IntermediateField P0086.Tame

universe u

namespace ValuationSubring

/-- **Orthogonal bases over a henselian immediate extension.** Assume that the degrees of the finite
normal extensions of `F` are bounded by the sums of the local degrees. Let `H` be a henselian
immediate extension of `F`. Then every finite set lies in the span over `H` of a finite orthogonal
family. -/
theorem exists_isOrthogonal_forall_mem_span {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] (O : ValuationSubring Ω)
    (hstab : ∀ (N : IntermediateField F Ω) [FiniteDimensional F N] [Normal F N], finrank F N ≤
      ∑ W ∈ (O.comap (algebraMap N Ω)).conjugates F, W.localDegree F)
    (H : IntermediateField F Ω) [HenselianLocalRing (O.comap (algebraMap H Ω))]
    (himm : ∀ x : H, x ≠ 0 → ∃ y : F,
      O.valuation (algebraMap H Ω x - algebraMap F Ω y) < O.valuation (algebraMap H Ω x))
    (S : Finset Ω) :
    ∃ (n : ℕ) (z : Fin n → Ω), IsOrthogonal (O.valuation.comap (algebraMap H Ω)) O.valuation z ∧
      ∀ x ∈ S, x ∈ Submodule.span H (Set.range z) := by
  classical
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  have : Normal F Ω := IsAlgClosure.normal F Ω
  let M := adjoin F (S : Set Ω)
  have : FiniteDimensional F M :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let N : IntermediateField F Ω := normalClosure F M Ω
  have hSN : ∀ x ∈ S, x ∈ N := fun x hx => M.le_normalClosure (subset_adjoin F _ hx)
  let W := O.comap (algebraMap N Ω)
  let E := adjoin H (N : Set Ω)
  -- all conjugates have the same local degree
  have hld : ∀ W' ∈ W.conjugates F, W'.localDegree F = W.localDegree F := by
    intro W' hW'
    have h2 := comap_algebraMap_of_mem_conjugates hW'
    obtain ⟨σ, rfl⟩ := mem_conjugates_iff.1 hW'
    have h3 : (W.comap (algebraMap F N)).valuation.HasExtension
        (W.comap (σ : N →+* N)).valuation :=
      (hasExtension_valuation_iff _ _).2 (mem_extensions_iff.2 h2)
    rw [localDegree, localDegree, ramificationIndexOver_comap_algEquiv,
      ← residueDegree_eq_residueDegreeOver (W.comap (algebraMap F N)),
      ← residueDegree_eq_residueDegreeOver (W.comap (algebraMap F N)),
      residueDegree_eq_of_comap_algEquiv (W.comap (algebraMap F N)) σ rfl]
  have h1 : finrank H E ≤ W.localDegree F := by
    have h2 := finrank_adjoin_mul_card_conjugates_le (H := H) (N := N) O
    have h3 := h2.trans (hstab N)
    rw [Finset.sum_congr rfl hld, Finset.sum_const, smul_eq_mul, mul_comm] at h3
    refine Nat.le_of_mul_le_mul_left h3 (Finset.card_pos.2 ⟨_, mem_conjugates_iff.2 ⟨1, rfl⟩⟩)
  obtain ⟨e, he⟩ := exists_isOrthogonal_localDegree (K := F) (L := N) O
  have he' := he.of_immediate himm
  refine ⟨_, _, he', fun x hx => ?_⟩
  -- the orthogonal family is a basis of the compositum
  have hli := he'.linearIndependent (isNorm_valuation _)
  have hint : ∀ n ∈ (N : Set Ω), IsIntegral H n := fun n hn => by
    have h2 : IsAlgebraic F (⟨n, hn⟩ : N) := Algebra.IsAlgebraic.isAlgebraic _
    exact (IsAlgebraic.tower_top H h2.algebraMap).isIntegral
  have hfin : FiniteDimensional H E :=
    Module.Finite.of_surjective (tensorHomTo H (1 : N ≃ₐ[F] N)).toLinearMap
      (tensorHomTo_surjective 1)
  have hle : Submodule.span H (Set.range fun i => algebraMap N Ω (e i)) ≤
      Subalgebra.toSubmodule E.toSubalgebra :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => subset_adjoin H _ (e i).2)
  have hspan := Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact h1)
  rw [hspan]
  exact subset_adjoin H _ (hSN x hx)

/-- **The henselization in a henselian field.** Let `F` be a valued field, let `Ω` be a henselian
extension of the henselization of `F`, and let `F₁` be a field between `F` and `Ω`. There is a
subfield of `Ω` that contains `F₁` and the henselization of `F` and that is an immediate extension
of `F₁`. -/
theorem exists_subfield_henselization {F : Type u} {F₁ Ω : Type*} [Field F] [Field F₁] [Field Ω]
    {A : ValuationSubring F} [Algebra F Ω] [Algebra A.HenselizationField Ω]
    [IsScalarTower F A.HenselizationField Ω] [Algebra F F₁] [Algebra F₁ Ω] [IsScalarTower F F₁ Ω]
    {O : ValuationSubring Ω} [HenselianLocalRing O]
    (hO : O.comap (algebraMap A.HenselizationField Ω) = A.henselization) :
    ∃ Φ : Subfield Ω, (∀ y : A.HenselizationField, algebraMap _ Ω y ∈ Φ) ∧
      (∀ y : F₁, algebraMap F₁ Ω y ∈ Φ) ∧ ∀ x ∈ Φ, x ≠ 0 →
        ∃ y : F₁, O.valuation (x - algebraMap F₁ Ω y) < O.valuation x := by
  have hOA : O.comap (algebraMap F Ω) = A := by
    rw [IsScalarTower.algebraMap_eq F A.HenselizationField Ω, ← comap_comap, hO,
      comap_henselization]
  let A₁ := O.comap (algebraMap F₁ Ω)
  have hA₁ : A₁.comap (algebraMap F F₁) = A := by
    rw [comap_comap, ← IsScalarTower.algebraMap_eq, hOA]
  let φ : A₁.HenselizationField →+* Ω := henselizationLift (algebraMap F₁ Ω) rfl
  have hφ : O.comap φ = A₁.henselization := comap_henselizationLift _ _
  -- by uniqueness the henselization of `F` is mapped to `Ω` through the henselization of `F₁`
  have huniq : φ.comp (henselizationMap (algebraMap F F₁) hA₁) =
      algebraMap A.HenselizationField Ω := by
    rw [eq_henselizationLift (algebraMap F Ω) hOA (algebraMap A.HenselizationField Ω)
      (IsScalarTower.algebraMap_eq _ _ _).symm hO.ge]
    refine eq_henselizationLift _ hOA _ (RingHom.ext fun x => ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, henselizationMap_algebraMap,
        henselizationLift_algebraMap, ← IsScalarTower.algebraMap_apply]
    · rw [← comap_comap, hφ, comap_henselizationMap]
  refine ⟨φ.fieldRange, fun y => ⟨henselizationMap (algebraMap F F₁) hA₁ y, ?_⟩,
    fun y => ⟨algebraMap F₁ _ y, henselizationLift_algebraMap _ _ y⟩, ?_⟩
  · exact congrFun (congrArg DFunLike.coe huniq) y
  · rintro _ ⟨x, rfl⟩ hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (map_zero φ)
    obtain ⟨y, hy⟩ := (isImmediate_henselization A₁).exists_valuation_sub_lt hx0
    refine ⟨y, ?_⟩
    let _ : Algebra A₁.HenselizationField Ω := φ.toAlgebra
    have h1 := (valuation_algebraMap_lt_iff
      (hφ : O.comap (algebraMap A₁.HenselizationField Ω) = _)).2 hy
    rw [map_sub] at h1
    have h2 : algebraMap A₁.HenselizationField Ω (algebraMap F₁ _ y) = algebraMap F₁ Ω y :=
      henselizationLift_algebraMap _ _ y
    rw [h2] at h1
    exact h1

/-- **Orthogonal bases over a defectless field.** A finite set of algebraic elements lies in the
span of a finite orthogonal family of algebraic elements. -/
theorem IsDefectless.exists_isOrthogonal_forall_mem_span {C Ω : Type u} [Field C] [Field Ω]
    [Algebra C Ω] {O : ValuationSubring Ω} [HenselianLocalRing (O.comap (algebraMap C Ω))]
    (hC : (O.comap (algebraMap C Ω)).IsDefectless) {T : Finset Ω} (hT : ∀ x ∈ T, IsAlgebraic C x) :
    ∃ (n : ℕ) (c : Fin n → Ω), (∀ i, IsAlgebraic C (c i)) ∧
      IsOrthogonal (O.valuation.comap (algebraMap C Ω)) O.valuation c ∧
      ∀ x ∈ T, x ∈ Submodule.span C (Set.range c) := by
  let C₂ := adjoin C (T : Set Ω)
  have : FiniteDimensional C C₂ := finiteDimensional_adjoin fun x hx => (hT x hx).isIntegral
  obtain ⟨e, he⟩ := exists_isOrthogonal_localDegree (K := C) (L := C₂) O
  refine ⟨_, _, fun i => ?_, he, fun x hx => ?_⟩
  · exact (Algebra.IsAlgebraic.isAlgebraic (R := C) (e i)).algebraMap
  -- the local degree is the degree
  have h1 : (O.comap (algebraMap C₂ Ω)).localDegree C = finrank C C₂ := by
    have h2 := ((isDefectless_iff_ramificationIndex_mul_residueDegree_eq _).1 hC) C₂
    have h3 : O.comap (algebraMap C₂ Ω) = (O.comap (algebraMap C Ω)).algebraicExtension C₂ :=
      (eq_algebraicExtension_iff _).2 (by rw [comap_comap, ← IsScalarTower.algebraMap_eq])
    rw [localDegree, h3, ← ramificationIndex_eq_ramificationIndexOver (O.comap (algebraMap C Ω)),
      ← residueDegree_eq_residueDegreeOver (O.comap (algebraMap C Ω))]
    exact h2
  have hli := he.linearIndependent (isNorm_valuation _)
  have hle : Submodule.span C (Set.range fun i => algebraMap C₂ Ω (e i)) ≤
      Subalgebra.toSubmodule C₂.toSubalgebra :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (e i).2)
  have hspan := Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, h1]
    rfl)
  rw [hspan]
  exact subset_adjoin C _ hx

/-- An element of the field that is generated by `H` and an algebraic extension `K₁` of `C` is a
combination of finitely many elements of `K₁`. -/
theorem exists_finset_mem_span {C H Ω : Type*} [Field C] [Field H] [Field Ω] [Algebra C H]
    [Algebra H Ω] [Algebra C Ω] [IsScalarTower C H Ω] {K₁ : IntermediateField C Ω}
    [Algebra.IsAlgebraic C K₁] {x : Ω} (hx : x ∈ adjoin H (K₁ : Set Ω)) :
    ∃ T : Finset Ω, (T : Set Ω) ⊆ K₁ ∧ x ∈ Submodule.span H (T : Set Ω) := by
  have halg : ∀ y ∈ (K₁ : Set Ω), IsAlgebraic H y := fun y hy =>
    IsAlgebraic.tower_top H (Algebra.IsAlgebraic.isAlgebraic (R := C) (⟨y, hy⟩ : K₁)).algebraMap
  have h1 : x ∈ (adjoin H (K₁ : Set Ω)).toSubalgebra := hx
  rw [adjoin_toSubalgebra_of_isAlgebraic halg, ← Subalgebra.mem_toSubmodule,
    Algebra.adjoin_eq_span] at h1
  have h2 : (Submonoid.closure (K₁ : Set Ω) : Set Ω) = K₁ :=
    congrArg SetLike.coe (Submonoid.closure_eq K₁.toSubfield.toSubmonoid)
  rw [h2] at h1
  obtain ⟨T, hT, hxT⟩ := Submodule.mem_span_finite_of_mem_span h1
  exact ⟨T, hT, hxT⟩

/-- **Orthogonal bases over the compositum with an algebraically closed field.** Let `H` be a
henselian field, let `K₁` be an algebraically closed field, and let `t` be an element of `H` that is
value or residue transcendental over `K₁`. Assume that the compositum of `H` and `K₁` lies in an
immediate extension `Φ` of `K₁(t)`. Then every finite set lies in the span over the compositum of a
finite orthogonal family. -/
theorem exists_isOrthogonal_adjoin {K₁ H Ω : Type*} [Field K₁] [IsAlgClosed K₁] [Field H]
    [Field Ω] [IsAlgClosed Ω] [Algebra K₁ Ω] [Algebra H Ω] [Algebra.IsAlgebraic H Ω]
    {O : ValuationSubring Ω} [HenselianLocalRing (O.comap (algebraMap H Ω))] {t : H}
    [Algebra.IsAlgebraic K₁⟮algebraMap H Ω t⟯ Ω]
    (ht : O.IsValueTranscendental K₁ (algebraMap H Ω t) ∨
      O.IsResidueTranscendental K₁ (algebraMap H Ω t)) {Φ : Subfield Ω}
    (hΦH : ∀ y : H, algebraMap H Ω y ∈ Φ) (hΦK : ∀ y : K₁, algebraMap K₁ Ω y ∈ Φ)
    (hΦ : ∀ x ∈ Φ, x ≠ 0 → ∃ y : K₁⟮algebraMap H Ω t⟯,
      O.valuation (x - algebraMap K₁⟮algebraMap H Ω t⟯ Ω y) < O.valuation x) (S : Finset Ω) :
    ∃ (m : ℕ) (z : Fin m → Ω),
      IsOrthogonal (O.valuation.comap (algebraMap (adjoin H (Set.range (algebraMap K₁ Ω))) Ω))
        O.valuation z ∧
        ∀ x ∈ S, x ∈ Submodule.span (adjoin H (Set.range (algebraMap K₁ Ω))) (Set.range z) := by
  let F₁ := K₁⟮algebraMap H Ω t⟯
  let H₂ := adjoin H (Set.range (algebraMap K₁ Ω))
  have hF₁H : ∀ x : F₁, algebraMap F₁ Ω x ∈ H₂.toSubfield := by
    intro x
    have h1 : F₁ ≤ H₂.toSubfield.toIntermediateField (K := K₁)
        fun y => subset_adjoin H _ ⟨y, rfl⟩ :=
      adjoin_simple_le_iff.2 (H₂.algebraMap_mem t)
    exact h1 x.2
  have hH₂Φ : ∀ x ∈ H₂, x ∈ Φ := by
    have h1 : H₂ ≤ Φ.toIntermediateField hΦH :=
      adjoin_le_iff.2 fun _ ⟨y, hy⟩ => hy ▸ hΦK y
    exact fun x hx => h1 hx
  let H₁ : IntermediateField F₁ Ω := H₂.toSubfield.toIntermediateField hF₁H
  have hint : ∀ y ∈ Set.range (algebraMap K₁ Ω), IsIntegral H y := fun y _ =>
    (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have hH₂ : Algebra.IsAlgebraic H H₂ := isAlgebraic_adjoin hint
  have hens₂ : HenselianLocalRing (O.comap (algebraMap H₂ Ω)) :=
    henselianLocalRing_of_comap_eq (O.comap (algebraMap H Ω))
      (by rw [comap_comap, ← IsScalarTower.algebraMap_eq])
  have hens₁ : HenselianLocalRing (O.comap (algebraMap H₁ Ω)) := hens₂
  have hgen : K₁⟮AdjoinSimple.gen K₁ (algebraMap H Ω t)⟯ = ⊤ := by
    refine lift_injective F₁ ?_
    rw [lift_adjoin_simple, lift_top]
    rfl
  have hstab (N : IntermediateField F₁ Ω) [FiniteDimensional F₁ N] [Normal F₁ N] :
      finrank F₁ N ≤ ∑ W ∈ (O.comap (algebraMap N Ω)).conjugates F₁, W.localDegree F₁ := by
    have hT : IsScalarTower K₁ N Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have ht' : algebraMap N Ω (algebraMap F₁ N (AdjoinSimple.gen K₁ (algebraMap H Ω t))) =
        algebraMap H Ω t := rfl
    rw [← ht'] at ht
    refine finrank_le_sum_localDegree_of_adjoin_eq_top hgen (ht.imp ?_ ?_)
    · exact (isValueTranscendental_algebraMap_iff (C := K₁) (N := N) (N' := Ω) rfl).1
    · exact (isResidueTranscendental_algebraMap_iff (C := K₁) (N := N) (N' := Ω) rfl).1
  obtain ⟨m, z, hz, hzS⟩ := ValuationSubring.exists_isOrthogonal_forall_mem_span O hstab H₁
    (fun x hx => hΦ x (hH₂Φ x x.2) fun h => hx (Subtype.ext h)) S
  refine ⟨m, z, hz.of_immediate fun x hx => ⟨⟨x, x.2⟩, ?_⟩, fun x hx => ?_⟩
  · rw [show algebraMap H₂ Ω x - algebraMap H₁ Ω ⟨x, x.2⟩ = 0 from sub_self _, map_zero]
    exact pos_iff_ne_zero.2 (O.valuation.ne_zero_iff.2 fun h => hx (Subtype.ext h))
  · obtain ⟨h, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun H₁).1 (hzS x hx)
    exact (Submodule.mem_span_range_iff_exists_fun H₂).2 ⟨fun i => ⟨h i, (h i).2⟩, rfl⟩

/-- **Descent to a defectless field.** Let `C` be a henselian and defectless subfield of the
henselian field `H`, and let `H` be an immediate extension of `C(t)` for an element `t` that is
value or residue transcendental over `C`. Let `K₁` be the algebraic closure of `C`, and assume that
the compositum of `H` and `K₁` lies in an immediate extension `Φ` of `K₁(t)`. Then every finite set
lies in the span over `H` of a finite orthogonal family. -/
theorem IsDefectless.exists_isOrthogonal_of_immediate {C H Ω : Type u} [Field C] [Field H]
    [Field Ω] [IsAlgClosed Ω] [Algebra C H] [Algebra H Ω] [Algebra C Ω] [IsScalarTower C H Ω]
    [Algebra.IsAlgebraic H Ω] {O : ValuationSubring Ω}
    [HenselianLocalRing (O.comap (algebraMap H Ω))] [HenselianLocalRing (O.comap (algebraMap C Ω))]
    (hC : (O.comap (algebraMap C Ω)).IsDefectless) {t : H}
    (ht : O.IsValueTranscendental C (algebraMap H Ω t) ∨
      O.IsResidueTranscendental C (algebraMap H Ω t))
    (himm : ∀ x : H, x ≠ 0 → ∃ y : C⟮algebraMap H Ω t⟯,
      O.valuation (algebraMap H Ω x - algebraMap C⟮algebraMap H Ω t⟯ Ω y) <
        O.valuation (algebraMap H Ω x))
    [Algebra.IsAlgebraic (algebraicClosure C Ω)⟮algebraMap H Ω t⟯ Ω] {Φ : Subfield Ω}
    (hΦH : ∀ y : H, algebraMap H Ω y ∈ Φ)
    (hΦK : ∀ y : algebraicClosure C Ω, algebraMap (algebraicClosure C Ω) Ω y ∈ Φ)
    (hΦ : ∀ x ∈ Φ, x ≠ 0 → ∃ y : (algebraicClosure C Ω)⟮algebraMap H Ω t⟯, O.valuation
      (x - algebraMap (algebraicClosure C Ω)⟮algebraMap H Ω t⟯ Ω y) < O.valuation x)
    (S : Finset Ω) :
    ∃ (n : ℕ) (e : Fin n → Ω), IsOrthogonal (O.valuation.comap (algebraMap H Ω)) O.valuation e ∧
      ∀ x ∈ S, x ∈ Submodule.span H (Set.range e) := by
  classical
  let K₁ := algebraicClosure C Ω
  have hK₁ : IsAlgClosed K₁ := IsAlgClosure.isAlgClosed (K := algebraicClosure C Ω) C
  have htK : O.IsValueTranscendental K₁ (algebraMap H Ω t) ∨
      O.IsResidueTranscendental K₁ (algebraMap H Ω t) :=
    ht.imp (fun h => h.of_isAlgebraic) fun h => h.of_isAlgebraic
  have hgauss : O.IsGauss K₁ (algebraMap H Ω t) :=
    htK.elim (fun h => h.isGauss) fun h => h.isGauss
  obtain ⟨m, z, hz, hzS⟩ := exists_isOrthogonal_adjoin htK hΦH hΦK hΦ S
  let H₂ := adjoin H (Set.range (algebraMap K₁ Ω))
  -- the coefficients are combinations of finitely many elements of `K₁`
  choose h hh using fun x : S => (Submodule.mem_span_range_iff_exists_fun H₂).1 (hzS x x.2)
  have hrange : Set.range (algebraMap K₁ Ω) = (K₁ : Set Ω) := Subtype.range_coe
  choose T hTK hT using fun p : S × Fin m => exists_finset_mem_span (C := C) (H := H) (K₁ := K₁)
    (x := (h p.1 p.2 : Ω)) (by rw [← hrange]; exact (h p.1 p.2).2)
  obtain ⟨n, c, hcalg, hc, hcT⟩ := hC.exists_isOrthogonal_forall_mem_span
    (T := Finset.univ.biUnion T) fun x hx => by
      obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hx
      exact mem_algebraicClosure_iff.1 (hTK p hp)
  -- the family `c` is orthogonal over `H`
  let c₁ (i : Fin n) : K₁ := ⟨c i, mem_algebraicClosure_iff.2 (hcalg i)⟩
  have hcH : IsOrthogonal (O.valuation.comap (algebraMap H Ω)) O.valuation c := by
    have h1 : IsOrthogonal (O.valuation.comap (algebraMap C Ω)) O.valuation
        fun i => algebraMap K₁ Ω (c₁ i) := hc
    exact (h1.adjoin_of_isGauss hgauss).of_immediate himm
  let c₂ (i : Fin n) : H₂ := ⟨c i, subset_adjoin H _ ⟨c₁ i, rfl⟩⟩
  have hprod : IsOrthogonal (O.valuation.comap (algebraMap H Ω)) O.valuation
      fun p : Fin n × Fin m => algebraMap H₂ Ω (c₂ p.1) * z p.2 :=
    IsOrthogonal.mul_tower (c := c₂) hcH hz
  refine ⟨n * m, _, hprod.comp finProdFinEquiv.symm.injective, fun x hx => ?_⟩
  have hx' : ∑ i, h ⟨x, hx⟩ i • z i = x := hh ⟨x, hx⟩
  rw [Set.range_comp, finProdFinEquiv.symm.surjective.range_eq, Set.image_univ, ← hx']
  refine Submodule.sum_mem _ fun i _ => ?_
  -- the coefficient of `z i` is a combination of the family `c`
  have h1 : (h ⟨x, hx⟩ i : Ω) ∈ Submodule.span H (Set.range c) := by
    refine Submodule.span_le.2 (fun y hy => ?_) (hT (⟨x, hx⟩, i))
    have h2 := hcT y (Finset.mem_biUnion.2 ⟨(⟨x, hx⟩, i), Finset.mem_univ _, hy⟩)
    exact Submodule.span_le_restrictScalars C H (Set.range c) h2
  have h3 : Submodule.span H (Set.range c) ≤ (Submodule.span H (Set.range
      fun p : Fin n × Fin m => algebraMap H₂ Ω (c₂ p.1) * z p.2)).comap
        (LinearMap.mulRight H (z i)) := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_)
    exact Submodule.subset_span ⟨(j, i), rfl⟩
  exact h3 h1

end ValuationSubring
