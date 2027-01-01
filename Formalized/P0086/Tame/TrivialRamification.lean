module

public import Formalized.P0086.Tame.Defect
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# P0086: fields with trivial ramification groups

Let `(C, V)` be a henselian valued field, and assume that `C` is perfect. If the ramification group
of every finite Galois extension of `C` is trivial, then `C` is defectless, and, if the residue
characteristic is `p > 0`, the value group is `p`-divisible and the residue field is perfect
(`ValuationSubring.isDefectless_of_forall_ramificationGroup_eq_bot`,
`ValuationSubring.isPerfectDivisible_of_forall_ramificationGroup_eq_bot`).
-/

@[expose] public section

open IsLocalRing Module

universe u

namespace ValuationSubring

section Galois

variable {K N : Type*} [Field K] [Field N] [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  {V : ValuationSubring K} [HenselianLocalRing V] {B : ValuationSubring N}
  (hB : B.comap (algebraMap K N) = V)

include hB

/-- If the ramification group is trivial, then the degree is the product of the ramification index
and the residue degree, the ramification index is prime to the residue characteristic, and an
element of the larger residue field lies in the smaller residue field if its `p`-th power does. -/
theorem of_ramificationGroup_eq_bot (h : B.ramificationGroup K = ⊥) :
    henselianDefect hB = 1 ∧
      (ringExpChar (ResidueField V)).Coprime (extRamificationIndex hB) ∧
        ∀ x : ResidueField B, x ^ ringExpChar (ResidueField V) ∈ (residueFieldMap hB).range →
          x ∈ (residueFieldMap hB).range := by
  let Ki := inertiaField B K
  let Kr := ramificationField B K
  let BI := B.comap (algebraMap Ki N)
  let BR := B.comap (algebraMap Kr N)
  have hBI : B.comap (algebraMap Ki N) = BI := rfl
  have hBR : B.comap (algebraMap Kr N) = BR := rfl
  have hVI : BI.comap (algebraMap K Ki) = V := comap_intermediateField hB Ki
  have hVR : BR.comap (algebraMap K Kr) = V := comap_intermediateField hB Kr
  let _ : Algebra Ki Kr :=
    (IntermediateField.inclusion (inertiaField_le_ramificationField B K)).toAlgebra
  have _ : IsScalarTower K Ki Kr := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower Ki Kr N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hIR : BR.comap (algebraMap Ki Kr) = BI := comap_ramificationField_eq_inertiaField B K
  have : FiniteDimensional Ki Kr := FiniteDimensional.left Ki Kr N
  have : HenselianLocalRing BR := henselianLocalRing_of_comap_eq V hVR
  -- the ramification field is the whole field
  have hN : finrank Kr N = 1 := by
    rw [show Kr = IntermediateField.fixedField (B.ramificationGroup K) from rfl,
      IntermediateField.finrank_fixedField_eq_card, h, Subgroup.card_bot]
  have h1 : extRamificationIndex hBR * inertiaDegree hBR = 1 :=
    Nat.dvd_one.1 (hN ▸ extRamificationIndex_mul_inertiaDegree_dvd_finrank hBR)
  have he : extRamificationIndex hBR = 1 := Nat.eq_one_of_mul_eq_one_right h1
  have hf : inertiaDegree hBR = 1 := Nat.eq_one_of_mul_eq_one_left h1
  have he' : extRamificationIndex hB = extRamificationIndex hIR := by
    rw [extRamificationIndex_tower hVI hBI hB, inertiaField_extRamificationIndex_eq_one hB, one_mul,
      extRamificationIndex_tower hIR hBR hBI, he, mul_one]
  have hfI : inertiaDegree hBI = 1 := by
    rw [inertiaDegree_tower hIR hBR hBI, hf, mul_one]
    exact ramificationField_inertiaDegree_eq_one hB
  have hf' : inertiaDegree hB = finrank K Ki := by
    rw [inertiaDegree_tower hVI hBI hB, hfI, mul_one]
    exact inertiaField_inertiaDegree_eq_finrank hB
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · have h2 := finrank_eq_henselianDefect_mul hB
    have h3 : finrank K N = finrank Ki Kr * finrank K Ki := by
      rw [← finrank_mul_finrank K Kr N, ← finrank_mul_finrank K Ki Kr, hN]
      ring
    rw [h3, he', hf', ramificationField_extRamificationIndex_eq_finrank hB] at h2
    have h4 : 0 < finrank Ki Kr := finrank_pos
    have h5 : 0 < finrank K Ki := finrank_pos
    have h6 : 1 * (finrank Ki Kr * finrank K Ki) =
        henselianDefect hB * (finrank Ki Kr * finrank K Ki) := by
      rw [one_mul, ← mul_assoc]
      exact h2
    exact (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos h4 h5) h6).symm
  · rw [he']
    exact coprime_ringExpChar_extRamificationIndex_ramificationField hB
  · -- the residue field is the residue field of the inertia field
    obtain ⟨y, rfl⟩ := (inertiaDegree_eq_one_iff_surjective hBI).1 hfI x
    obtain ⟨z, hz⟩ := hx
    rw [← residueFieldMap_apply_residueFieldMap hVI hBI hB, ← map_pow] at hz
    have hz' := (residueFieldMap hBI).injective hz
    let _ : Algebra (ResidueField V) (ResidueField BI) := (residueFieldMap hVI).toAlgebra
    have hsep : Algebra.IsSeparable (ResidueField V) (ResidueField BI) :=
      inertiaField_residueField_isSeparable hB
    have h2 : y ∈ separableClosure (ResidueField V) (ResidueField BI) ⊓
        perfectClosure (ResidueField V) (ResidueField BI) := by
      refine ⟨mem_separableClosure_iff.2 (Algebra.IsSeparable.isSeparable _ y),
        mem_perfectClosure_iff.2 ⟨1, z, ?_⟩⟩
      rw [pow_one]
      exact hz'
    rw [separableClosure_inf_perfectClosure] at h2
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.1 h2
    refine ⟨w, ?_⟩
    rw [← residueFieldMap_apply_residueFieldMap hVI hBI hB, ← hw]
    rfl

end Galois

section Ambient

variable {C Ω : Type u} [Field C] [Field Ω] [Algebra C Ω] [IsAlgClosed Ω] [PerfectField C]
  {O : ValuationSubring Ω} [HenselianLocalRing (O.comap (algebraMap C Ω))]

/-- A finite set of algebraic elements lies in a finite Galois extension. -/
theorem _root_.P0086.Tame.exists_isGalois_forall_mem {C Ω : Type*} [Field C] [Field Ω]
    [Algebra C Ω] [IsAlgClosed Ω] [PerfectField C] {T : Set Ω} (hT : T.Finite)
    (h : ∀ x ∈ T, IsAlgebraic C x) :
    ∃ N : IntermediateField C Ω, FiniteDimensional C N ∧ IsGalois C N ∧ T ⊆ N := by
  let E := IntermediateField.adjoin C T
  have : Finite T := hT
  have : FiniteDimensional C E :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (h x hx).isIntegral
  let N : IntermediateField C Ω := IntermediateField.normalClosure C E Ω
  have : Normal C N :=
    (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := C) (K := E) (L := Ω)
      fun _ => IsAlgClosed.splits _).normal
  exact ⟨N, inferInstance, ⟨⟩, (IntermediateField.subset_adjoin C T).trans E.le_normalClosure⟩

/-- If every finite set of algebraic elements belongs to a finite Galois extension with a trivial
ramification group, then the field is defectless. -/
theorem isDefectless_of_forall_exists_ramificationGroup_eq_bot
    (h : ∀ T : Set Ω, T.Finite → (∀ x ∈ T, IsAlgebraic C x) → ∃ N : IntermediateField C Ω,
      FiniteDimensional C N ∧ IsGalois C N ∧ T ⊆ N ∧
        (O.comap (algebraMap N Ω)).ramificationGroup C = ⊥) :
    (O.comap (algebraMap C Ω)).IsDefectless := by
  rw [isDefectless_iff_henselianDefect_eq_one]
  intro L _ _ _
  let ι : L →ₐ[C] Ω := IsAlgClosed.lift
  obtain ⟨N, hN, hG, hLN, hram⟩ := h (Set.range fun i => ι (finBasis C L i))
    (Set.finite_range _) (by
      rintro _ ⟨i, rfl⟩
      exact (Algebra.IsAlgebraic.isAlgebraic (finBasis C L i)).algHom ι)
  have hιN (x : L) : ι x ∈ N := by
    rw [← (finBasis C L).sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul]
    exact N.smul_mem (hLN ⟨i, rfl⟩)
  let ι' : L →ₐ[C] N := ι.codRestrict N.toSubalgebra hιN
  let _ : Algebra L N := ι'.toAlgebra
  have hT : IsScalarTower C L N := IsScalarTower.of_algebraMap_eq fun x => (ι'.commutes x).symm
  have : FiniteDimensional L N := FiniteDimensional.right C L N
  have hN' : (O.comap (algebraMap N Ω)).comap (algebraMap C N) = O.comap (algebraMap C Ω) := by
    rw [comap_comap, ← IsScalarTower.algebraMap_eq]
  have hL : (O.comap (algebraMap N Ω)).comap (algebraMap L N) =
      (O.comap (algebraMap C Ω)).algebraicExtension L :=
    (eq_algebraicExtension_iff _).2 (by rw [comap_comap, ← IsScalarTower.algebraMap_eq, hN'])
  have h1 := henselianDefect_tower (O.comap (algebraMap C Ω)).comap_algebraicExtension hL hN'
  rw [(of_ramificationGroup_eq_bot hN' hram).1] at h1
  exact Nat.eq_one_of_mul_eq_one_right h1.symm

/-- If all ramification groups of finite Galois extensions are trivial, then the field is
defectless. -/
theorem isDefectless_of_forall_ramificationGroup_eq_bot
    (h : ∀ N : IntermediateField C Ω, FiniteDimensional C N → IsGalois C N →
      (O.comap (algebraMap N Ω)).ramificationGroup C = ⊥) :
    (O.comap (algebraMap C Ω)).IsDefectless :=
  isDefectless_of_forall_exists_ramificationGroup_eq_bot fun T hT hTC => by
    obtain ⟨N, hN, hG, hTN⟩ := P0086.Tame.exists_isGalois_forall_mem (C := C) hT hTC
    exact ⟨N, hN, hG, hTN, h N hN hG⟩

/-- If all ramification groups of finite Galois extensions are trivial, and the residue
characteristic is `p > 0`, then the value group is `p`-divisible and the residue field is
perfect. -/
theorem isPerfectDivisible_of_forall_ramificationGroup_eq_bot
    (h : ∀ N : IntermediateField C Ω, FiniteDimensional C N → IsGalois C N →
      (O.comap (algebraMap N Ω)).ramificationGroup C = ⊥) :
    (O.comap (algebraMap C Ω)).IsPerfectDivisible := by
  intro p hp hchar
  have : Fact p.Prime := ⟨hp⟩
  set V := O.comap (algebraMap C Ω) with hV
  have hexp : ringExpChar (ResidueField V) = p := by
    have : ExpChar (ResidueField V) p := .prime hp
    exact ringExpChar.eq (ResidueField V) p
  -- a finite Galois extension that contains a `p`-th root of a given element
  have key (x : C) : ∃ N : IntermediateField C Ω, FiniteDimensional C N ∧ IsGalois C N ∧
      ∃ b : N, b ^ p = algebraMap C N x := by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap C Ω x) hp.pos
    have halg : IsAlgebraic C b := by
      refine IsAlgebraic.of_pow hp.pos ?_
      rw [hb]
      exact isAlgebraic_algebraMap x
    obtain ⟨N, hN, hG, hbN⟩ := P0086.Tame.exists_isGalois_forall_mem (Set.finite_singleton b)
      (fun y hy => by rwa [Set.mem_singleton_iff.1 hy])
    exact ⟨N, hN, hG, ⟨b, hbN rfl⟩, Subtype.ext hb⟩
  constructor
  · intro γ
    obtain ⟨x, rfl⟩ := V.valuation_surjective γ
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by rw [map_zero, zero_pow hp.ne_zero]⟩
    obtain ⟨N, hN, hG, b, hb⟩ := key x
    have hB : (O.comap (algebraMap N Ω)).comap (algebraMap C N) = V := by
      rw [comap_comap, ← IsScalarTower.algebraMap_eq]
    have hcop := (of_ramificationGroup_eq_bot hB (h N hN hG)).2.1
    rw [hexp, extRamificationIndex_def] at hcop
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [zero_pow hp.ne_zero, eq_comm, _root_.map_eq_zero] at hb
      exact hx hb
    have hx0 : V.valuation x ≠ 0 := V.valuation.ne_zero_iff.2 hx
    let g := Units.mk0 ((O.comap (algebraMap N Ω)).valuation b) (Valuation.ne_zero_iff _ |>.2 hb0)
    have hg : g ^ p = mapValueGroupUnits hB (Units.mk0 (V.valuation x) hx0) := by
      rw [mapValueGroupUnits_mk0]
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, ← map_pow, hb]
    have hg' : g ∈ (mapValueGroupUnits hB).range := by
      have h1 : g ^ p ∈ (mapValueGroupUnits hB).range := hg ▸ ⟨_, rfl⟩
      have h2 : g ^ (mapValueGroupUnits hB).range.index ∈ (mapValueGroupUnits hB).range :=
        Subgroup.pow_index_mem _ g
      have h3 := Nat.gcd_eq_gcd_ab p (mapValueGroupUnits hB).range.index
      rw [hcop.gcd_eq_one, Nat.cast_one] at h3
      rw [← zpow_one g, h3, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ h1 _) (Subgroup.zpow_mem _ h2 _)
    obtain ⟨δ, hδ⟩ := hg'
    refine ⟨δ, ?_⟩
    rw [← hδ, ← map_pow] at hg
    exact congrArg Units.val (mapValueGroupUnits_injective hB hg)
  · have : ExpChar (ResidueField V) p := .prime hp
    have hsurj : Function.Surjective (frobenius (ResidueField V) p) := by
      intro y
      obtain ⟨x, rfl⟩ := residue_surjective y
      obtain ⟨N, hN, hG, b, hb⟩ := key x
      have hB : (O.comap (algebraMap N Ω)).comap (algebraMap C N) = V := by
        rw [comap_comap, ← IsScalarTower.algebraMap_eq]
      have hbB : b ∈ O.comap (algebraMap N Ω) := by
        have h1 : b ^ p ∈ O.comap (algebraMap N Ω) := by
          rw [hb, ← mem_comap, hB]
          exact x.2
        rw [← valuation_le_one_iff, map_pow] at h1
        exact (valuation_le_one_iff _ _).1 ((pow_le_one_iff_of_nonneg zero_le hp.ne_zero).1 h1)
      have hb' : (⟨b, hbB⟩ : O.comap (algebraMap N Ω)) ^ p = restrictAlgebraMap hB x :=
        Subtype.ext hb
      obtain ⟨z, hz⟩ := (of_ramificationGroup_eq_bot hB (h N hN hG)).2.2 (residue _ ⟨b, hbB⟩)
        ⟨residue V x, by rw [hexp, residueFieldMap_residue, ← map_pow, hb']⟩
      refine ⟨z, (residueFieldMap hB).injective ?_⟩
      rw [frobenius_def, map_pow, hz, residueFieldMap_residue, ← map_pow, hb']
    have : PerfectRing (ResidueField V) p := PerfectRing.ofSurjective _ p hsurj
    exact PerfectRing.toPerfectField (ResidueField V) p

end Ambient

end ValuationSubring
