module

public import Formalized.P0086.Tame.Defs
public import PaperLib.RingTheory.Valuation.Defectless
public import PaperLib.RingTheory.Valuation.Ramification.Ostrowski
import Mathlib.FieldTheory.Perfect

/-!
# P0086: the defect and the ramification group

Let `(K, V)` be a henselian valued field. If the residue field has characteristic `p > 0`, we assume
that the value group is `p`-divisible and that the residue field is perfect
(`ValuationSubring.IsPerfectDivisible`). Let `N` be a finite Galois extension of `K` with the group
`G` and the ramification group `R`, which consists of all automorphisms that move no element `y ≠ 0`
by an element of the value of `y`.

* `ValuationSubring.henselianDefect_eq_card_ramificationGroup`: the defect of `N` over `K` is the
  order of `R`.
* `ValuationSubring.henselianDefect_fixedField_eq_finrank_iff`: the fixed field of a subgroup `Y` of
  `G` is an immediate extension of `K` if and only if `Y` and `R` generate `G`.
* `ValuationSubring.exists_mem_ramificationGroup_restrictNormalHom_eq`: the ramification group of
  `N` is mapped onto the ramification group of every Galois extension of `K` in `N`.
-/

@[expose] public section

open IsLocalRing Module

universe u

namespace ValuationSubring

/-- Two elements of a valuation ring have the same residue if and only if their difference has a
value smaller than `1`. -/
theorem residue_eq_residue_iff {L : Type*} [Field L] {W : ValuationSubring L} (a b : W) :
    residue W a = residue W b ↔ W.valuation (a - b : L) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, valuation_lt_one_iff]
  rfl

/-- If the residue field of `V` has a characteristic `p > 0`, then the value group is `p`-divisible
and the residue field is perfect. In residue characteristic `0` nothing is required. -/
def IsPerfectDivisible {K : Type*} [Field K] (V : ValuationSubring K) : Prop :=
  ∀ p : ℕ, p.Prime → CharP (ResidueField V) p →
    (∀ γ : V.ValueGroup, ∃ δ : V.ValueGroup, δ ^ p = γ) ∧ PerfectField (ResidueField V)

/-- The residue field is perfect. -/
theorem IsPerfectDivisible.perfectField {K : Type*} [Field K] {V : ValuationSubring K}
    (h : V.IsPerfectDivisible) : PerfectField (ResidueField V) := by
  obtain ⟨p, hp⟩ := CharP.exists (ResidueField V)
  rcases CharP.char_is_prime_or_zero (ResidueField V) p with hp' | rfl
  · exact (h p hp' hp).2
  · have := CharP.charP_to_charZero (ResidueField V)
    infer_instance

section Finite

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {V : ValuationSubring K} {W : ValuationSubring L}

/-- The ramification index of a finite extension is not divisible by `p` if the value group is
`p`-divisible. -/
theorem not_dvd_extRamificationIndex (hW : W.comap (algebraMap K L) = V) {p : ℕ} (hp : p.Prime)
    (h : ∀ γ : V.ValueGroup, ∃ δ : V.ValueGroup, δ ^ p = γ) : ¬ p ∣ extRamificationIndex hW := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  rw [extRamificationIndex_def] at hdvd
  have hfin : (mapValueGroupUnits hW).range.FiniteIndex :=
    ⟨by rw [← extRamificationIndex_def]; exact (extRamificationIndex_pos hW).ne'⟩
  rw [Subgroup.index] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hg : g ^ p ∈ (mapValueGroupUnits hW).range := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hx, pow_orderOf_eq_one]
  obtain ⟨γ, hγ⟩ := hg
  obtain ⟨δ, hδ⟩ := h γ
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hδ
    exact γ.ne_zero hδ.symm
  have hδ' : Units.mk0 δ hδ0 ^ p = γ := Units.ext (by simpa using hδ)
  have hgδ : g = mapValueGroupUnits hW (Units.mk0 δ hδ0) :=
    pow_left_injective hp.ne_zero (by simp only [← map_pow, hδ', hγ])
  have h1 : (QuotientGroup.mk g : (W.ValueGroup)ˣ ⧸ (mapValueGroupUnits hW).range) = 1 := by
    rw [QuotientGroup.eq_one_iff, hgδ]
    exact ⟨_, rfl⟩
  rw [h1, orderOf_one] at hx
  exact hp.one_lt.ne hx

/-- The condition `IsPerfectDivisible` passes to finite extensions. -/
theorem IsPerfectDivisible.of_comap_eq (h : V.IsPerfectDivisible)
    (hW : W.comap (algebraMap K L) = V) : W.IsPerfectDivisible := by
  intro p hp hcharp
  let _ : Algebra (ResidueField V) (ResidueField W) := (residueFieldMap hW).toAlgebra
  have hcharp' : CharP (ResidueField V) p :=
    (RingHom.charP_iff (algebraMap (ResidueField V) (ResidueField W))
      (algebraMap (ResidueField V) (ResidueField W)).injective p).2 hcharp
  obtain ⟨h1, h2⟩ := h p hp hcharp'
  have := finiteDimensional_residueField_of_comap_eq hW
  refine ⟨fun γ => ?_, Algebra.IsAlgebraic.perfectField (ResidueField V)⟩
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact ⟨0, zero_pow hp.ne_zero⟩
  -- a power of `γ` with an exponent prime to `p` is a value of an element of `K`
  set H := (mapValueGroupUnits hW).range with hH
  have hn : ¬ p ∣ H.index := not_dvd_extRamificationIndex hW hp h1
  obtain ⟨β, hβ⟩ : Units.mk0 γ hγ ^ H.index ∈ H := Subgroup.pow_index_mem H _
  obtain ⟨δ, hδ⟩ := h1 β
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hδ
    exact β.ne_zero hδ.symm
  have hδ' : Units.mk0 δ hδ0 ^ p = β := Units.ext (by simpa using hδ)
  have hcop : IsCoprime (p : ℤ) (H.index : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  obtain ⟨a, b, hab⟩ := hcop
  set g : (W.ValueGroup)ˣ := Units.mk0 γ hγ
  refine ⟨((g ^ a * mapValueGroupUnits hW (Units.mk0 δ hδ0) ^ b : (W.ValueGroup)ˣ) :
    W.ValueGroup), ?_⟩
  have key : (g ^ a * mapValueGroupUnits hW (Units.mk0 δ hδ0) ^ b) ^ p = g := by
    calc (g ^ a * mapValueGroupUnits hW (Units.mk0 δ hδ0) ^ b) ^ p
        = (g ^ p) ^ a * (mapValueGroupUnits hW (Units.mk0 δ hδ0 ^ p)) ^ b := by
          rw [mul_pow, map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
            ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm a, mul_comm b]
      _ = g ^ (a * p + b * H.index) := by
          rw [hδ', hβ, zpow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
            mul_comm a, mul_comm b]
      _ = g := by rw [hab, zpow_one]
  rw [← Units.val_pow_eq_pow_val, key]
  rfl

end Finite

section Galois

variable {K N : Type*} [Field K] [Field N] [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  {V : ValuationSubring K} [HenselianLocalRing V] {B : ValuationSubring N}
  (hB : B.comap (algebraMap K N) = V)

/-- **The defect of a finite Galois extension is the order of its ramification group.** -/
theorem henselianDefect_eq_card_ramificationGroup (h : V.IsPerfectDivisible) :
    henselianDefect hB = Nat.card (B.ramificationGroup K) := by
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
  -- the residue field does not grow above the inertia field
  have hf : inertiaDegree hBI = 1 := by
    rw [inertiaDegree_eq_one_iff_surjective]
    let _ : Algebra (ResidueField BI) (ResidueField B) := (residueFieldMap hBI).toAlgebra
    have := isPurelyInseparable_residueField_over_inertiaField hB
    have := (h.of_comap_eq hVI).perfectField
    exact IsPurelyInseparable.surjective_algebraMap_of_isSeparable (ResidueField BI)
      (ResidueField B)
  -- the value group does not grow above the ramification field
  have he : extRamificationIndex hBR = 1 := by
    obtain ⟨k, hk⟩ := exists_extRamificationIndex_over_ramificationField_eq_pow_ringExpChar hB
    rcases ringExpChar_cases (ResidueField V) with ⟨h1, _⟩ | ⟨hp, hchar⟩
    · rw [hk, h1, one_pow]
    · have hnot := not_dvd_extRamificationIndex hB hp (h _ hp hchar).1
      rw [extRamificationIndex_tower hVR hBR hB, hk] at hnot
      rcases k with _ | k
      · rw [hk, pow_zero]
      · exact absurd (dvd_mul_of_dvd_right (dvd_pow_self _ k.succ_ne_zero) _) hnot
  have h1 := finrank_eq_henselianDefect_mul hB
  have hN : finrank Kr N = Nat.card (B.ramificationGroup K) := by
    rw [show Kr = IntermediateField.fixedField (B.ramificationGroup K) from rfl,
      IntermediateField.finrank_fixedField_eq_card]
  have he' : extRamificationIndex hB = finrank Ki Kr := by
    rw [extRamificationIndex_tower hVI hBI hB, inertiaField_extRamificationIndex_eq_one hB, one_mul,
      extRamificationIndex_tower hIR hBR hBI, he, mul_one]
    exact ramificationField_extRamificationIndex_eq_finrank hB
  have hf' : inertiaDegree hB = finrank K Ki := by
    rw [inertiaDegree_tower hVI hBI hB, hf, mul_one]
    exact inertiaField_inertiaDegree_eq_finrank hB
  have h2 : finrank K N = Nat.card (B.ramificationGroup K) * finrank Ki Kr * finrank K Ki := by
    rw [← finrank_mul_finrank K Kr N, ← finrank_mul_finrank K Ki Kr, hN]
    ring
  rw [he', hf', h2] at h1
  have h3 : 0 < finrank Ki Kr := finrank_pos
  have h4 : 0 < finrank K Ki := finrank_pos
  exact (Nat.eq_of_mul_eq_mul_right h3 (Nat.eq_of_mul_eq_mul_right h4 h1)).symm

omit [IsGalois K N] in
/-- The ramification group over an intermediate field consists of the elements of the ramification
group over `K` that fix the intermediate field. -/
theorem card_ramificationGroup_fixedField (Y : Subgroup (N ≃ₐ[K] N)) :
    Nat.card (B.ramificationGroup (IntermediateField.fixedField Y)) =
      Nat.card (Y ⊓ B.ramificationGroup K : Subgroup (N ≃ₐ[K] N)) := by
  have hY : (IntermediateField.fixedField Y).fixingSubgroup = Y :=
    IntermediateField.fixingSubgroup_fixedField Y
  refine Nat.card_congr
    { toFun := fun σ => ⟨σ.1.restrictScalars K, ?_, ?_⟩
      invFun := fun σ => ⟨IntermediateField.fixingSubgroupEquiv (IntermediateField.fixedField Y)
        ⟨σ.1, by rw [hY]; exact σ.2.1⟩, ?_⟩
      left_inv := fun σ => Subtype.ext (AlgEquiv.ext fun _ => rfl)
      right_inv := fun σ => Subtype.ext (AlgEquiv.ext fun _ => rfl) }
  · exact hY.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
      σ.1.commutes ⟨x, hx⟩)
  · exact σ.2
  · exact σ.2.2

/-- **Immediate subextensions.** The fixed field of `Y` is an immediate extension of `K`, that is,
its defect is its degree, if and only if `Y` and the ramification group generate the Galois
group. -/
theorem henselianDefect_fixedField_eq_finrank_iff (h : V.IsPerfectDivisible)
    (Y : Subgroup (N ≃ₐ[K] N)) :
    henselianDefect (comap_intermediateField hB (IntermediateField.fixedField Y)) =
      finrank K (IntermediateField.fixedField Y) ↔ Y ⊔ B.ramificationGroup K = ⊤ := by
  set E := IntermediateField.fixedField Y
  set R := B.ramificationGroup K
  have hE := comap_intermediateField hB E
  have := henselianLocalRing_of_comap_eq V hE
  have : IsGalois E N := IsGalois.tower_top_of_isGalois K E N
  have : R.Normal := ramificationGroup_normal hB
  have h1 := henselianDefect_tower hE rfl hB
  rw [henselianDefect_eq_card_ramificationGroup hB h,
    henselianDefect_eq_card_ramificationGroup rfl (h.of_comap_eq hE),
    card_ramificationGroup_fixedField] at h1
  have h2 : finrank K E = Y.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField]
  have h3 : 0 < Nat.card (Y ⊓ R : Subgroup (N ≃ₐ[K] N)) := Nat.card_pos
  have h4 : henselianDefect hE = Y.relIndex R :=
    Nat.eq_of_mul_eq_mul_right h3 (h1.symm.trans (Subgroup.relIndex_mul_card Y R).symm)
  -- the order of the group that is generated by `Y` and `R`
  have h5 : Nat.card (Y ⊔ R : Subgroup (N ≃ₐ[K] N)) * Nat.card (Y ⊓ R : Subgroup (N ≃ₐ[K] N)) =
      Nat.card Y * Nat.card R := by
    have h6 := Subgroup.relIndex_mul_card R (Y ⊔ R)
    have h7 := Subgroup.relIndex_mul_card R Y
    rw [Subgroup.relIndex_sup_right, inf_eq_left.2 (le_sup_right : R ≤ Y ⊔ R)] at h6
    rw [inf_comm] at h7
    rw [← h6, ← h7]
    ring
  have h8 := Subgroup.relIndex_mul_card Y R
  have h9 := Subgroup.card_mul_index Y
  have hY : 0 < Nat.card Y := Nat.card_pos
  rw [h4, h2, ← Subgroup.card_eq_iff_eq_top]
  constructor
  · intro h
    refine Nat.eq_of_mul_eq_mul_right h3 ?_
    rw [h5, ← h8, h, ← h9]
    ring
  · intro h
    refine Nat.eq_of_mul_eq_mul_right h3 (Nat.eq_of_mul_eq_mul_left hY ?_)
    rw [h8, ← h5, h, ← h9]
    ring

omit [FiniteDimensional K N] in
include hB in
/-- An element of the inertia group whose order is a power of the residue characteristic lies in the
ramification group. -/
theorem mem_ramificationGroup_of_pow_eq_one {σ : N ≃ₐ[K] N}
    (hσ : σ ∈ B.inertiaGroup (N ≃ₐ[K] N)) {k : ℕ}
    (h : σ ^ (ringExpChar (ResidueField V)) ^ k = 1) : σ ∈ B.ramificationGroup K := by
  have key : (⟨σ, hσ⟩ : B.inertiaGroup (N ≃ₐ[K] N)) ∈ (ramificationPairing hB).ker := by
    rw [MonoidHom.mem_ker]
    refine MonoidHom.ext fun q => Units.ext ?_
    have h1 : (ramificationPairing hB ⟨σ, hσ⟩ q) ^ (ringExpChar (ResidueField V)) ^ k = 1 := by
      have h2 : (⟨σ, hσ⟩ : B.inertiaGroup (N ≃ₐ[K] N)) ^ (ringExpChar (ResidueField V)) ^ k = 1 :=
        Subtype.ext h
      rw [← MonoidHom.pow_apply, ← map_pow, h2, map_one]
      rfl
    rw [← ringExpChar_residueField_eq hB] at h1
    have h3 := congrArg Units.val h1
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h3
    have h4 := (ExpChar.pow_prime_pow_mul_eq_one_iff (ringExpChar (ResidueField B)) k 1
      ((ramificationPairing hB ⟨σ, hσ⟩ q : (ResidueField B)ˣ) : ResidueField B)).1
      (by rwa [mul_one])
    rwa [pow_one] at h4
  rw [ker_ramificationPairing, Subgroup.mem_subgroupOf] at key
  exact key

include hB in
/-- **The ramification group is mapped onto the ramification group of a smaller extension.** -/
theorem exists_mem_ramificationGroup_restrictNormalHom_eq {E : Type*} [Field E] [Algebra K E]
    [Algebra E N] [IsScalarTower K E N] [IsGalois K E] {g : E ≃ₐ[K] E}
    (hg : g ∈ (B.comap (algebraMap E N)).ramificationGroup K) :
    ∃ g' ∈ B.ramificationGroup K, AlgEquiv.restrictNormalHom E g' = g := by
  have := FiniteDimensional.left K E N
  have := FiniteDimensional.right K E N
  set C := B.comap (algebraMap E N) with hC
  have hE : C.comap (algebraMap K E) = V := by
    rw [hC, comap_comap, ← IsScalarTower.algebraMap_eq, hB]
  have := henselianLocalRing_of_comap_eq V hE
  have : IsGalois E N := IsGalois.tower_top_of_isGalois K E N
  obtain ⟨g₁, hg₁⟩ := AlgEquiv.restrictNormalHom_surjective N g
  -- the automorphism of the residue field of `N` that `g₁` induces fixes the residue field of `E`
  let _ : Algebra (ResidueField V) (ResidueField B) := (residueFieldMap hB).toAlgebra
  let _ : Algebra (ResidueField C) (ResidueField B) := (residueFieldMap hC.symm).toAlgebra
  have hg₁E (x : E) : g₁ (algebraMap E N x) = algebraMap E N (g x) := by
    rw [← hg₁]
    exact (AlgEquiv.restrictNormal_commutes g₁ E x).symm
  have hfix (r : ResidueField C) :
      residueAutHom hB g₁ (algebraMap (ResidueField C) (ResidueField B) r) =
        algebraMap (ResidueField C) (ResidueField B) r := by
    obtain ⟨x, rfl⟩ := residue_surjective r
    change residueAutHom hB g₁ (residueFieldMap hC.symm (residue C x)) =
      residueFieldMap hC.symm (residue C x)
    rw [residueFieldMap_residue]
    refine (residueAutHom_residue hB g₁ (restrictAlgebraMap hC.symm x)).trans ?_
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, valuation_lt_one_iff]
    change B.valuation (g₁ (algebraMap E N x) - algebraMap E N x) < 1
    have h1 := (mem_inertiaGroup_iff_valuation_lt_one hE).1
      (ramificationGroup_le_inertiaGroup C K hg) x.1 x.2
    rw [hg₁E, ← map_sub]
    rw [← map_one C.valuation, ← valuation_algebraMap_lt_iff hC.symm] at h1
    simpa using h1
  let τ : ResidueField B ≃ₐ[ResidueField C] ResidueField B :=
    AlgEquiv.ofCommutes (residueAutHom hB g₁).toRingEquiv hfix
  obtain ⟨h₁, hh₁⟩ := residueAutHom_surjective (hC.symm : B.comap (algebraMap E N) = C) τ
  -- `g₂` acts trivially on the residue field of `N`, and it extends `g`
  let g₂ : N ≃ₐ[K] N := (h₁.restrictScalars K)⁻¹ * g₁
  have hg₂ : g₂ ∈ B.inertiaGroup (N ≃ₐ[K] N) := by
    rw [mem_inertiaGroup_iff_valuation_lt_one hB]
    intro x hx
    have h1 : residueAutHom hB g₁ (residue B ⟨x, hx⟩) =
        residueAutHom (hC.symm : B.comap (algebraMap E N) = C) h₁ (residue B ⟨x, hx⟩) := by
      rw [hh₁]
      rfl
    rw [residueAutHom_residue, residueAutHom_residue, ← sub_eq_zero, ← map_sub,
      residue_eq_zero_iff, valuation_lt_one_iff] at h1
    have h2 : g₂ x - x = (h₁.restrictScalars K)⁻¹ (g₁ x - h₁ x) := by
      rw [map_sub]
      have h3 : (h₁.restrictScalars K)⁻¹ (h₁ x) = x := (h₁.restrictScalars K).symm_apply_apply x
      rw [h3]
      rfl
    rw [h2, valuation_algEquiv hB]
    exact h1
  have hg₂E : AlgEquiv.restrictNormalHom E g₂ = g := by
    have h1 : AlgEquiv.restrictNormalHom E (h₁.restrictScalars K) = 1 := by
      ext x
      refine (algebraMap E N).injective ?_
      refine (AlgEquiv.restrictNormal_commutes (h₁.restrictScalars K) E x).trans ?_
      exact h₁.commutes x
    rw [map_mul, map_inv, h1, hg₁, inv_one, one_mul]
  -- a power of `g₂` that still extends `g` has an order that is a power of `p`
  set p := ringExpChar (ResidueField V) with hp
  obtain ⟨m, hm⟩ := isPGroup_ramificationGroup hE ⟨g, hg⟩
  have hgm : g ^ p ^ m = 1 := congrArg Subtype.val hm
  rcases ringExpChar_cases (ResidueField V) with ⟨h1, _⟩ | ⟨hp', _⟩
  · rw [hp, h1, one_pow, pow_one] at hgm
    exact ⟨1, Subgroup.one_mem _, by rw [map_one, hgm]⟩
  · obtain ⟨e, q, hq, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g₂).ne' p hp'.ne_one
    have hcop : Nat.Coprime q (p ^ m) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp').2 hq).symm
    obtain ⟨k, hk0, hk1⟩ := Nat.chineseRemainder hcop 0 1
    refine ⟨g₂ ^ k, mem_ramificationGroup_of_pow_eq_one hB (pow_mem hg₂ k) (k := e) ?_, ?_⟩
    · rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hn, mul_comm]
      exact mul_dvd_mul_right ((Nat.modEq_zero_iff_dvd).1 hk0) _
    · rw [map_pow, hg₂E]
      conv_rhs => rw [← pow_one g]
      exact pow_eq_pow_iff_modEq.2 (hk1.of_dvd (orderOf_dvd_of_pow_eq_one hgm))

include hB in
/-- The image of the ramification group in the Galois group of a smaller Galois extension is the
ramification group of the smaller extension. -/
theorem map_restrictNormalHom_ramificationGroup (E : Type*) [Field E] [Algebra K E]
    [Algebra E N] [IsScalarTower K E N] [IsGalois K E] :
    (B.ramificationGroup K).map (AlgEquiv.restrictNormalHom E) =
      (B.comap (algebraMap E N)).ramificationGroup K := by
  have := FiniteDimensional.left K E N
  have hE : (B.comap (algebraMap E N)).comap (algebraMap K E) = V := by
    rw [comap_comap, ← IsScalarTower.algebraMap_eq, hB]
  refine le_antisymm ?_ fun g hg => ?_
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [mem_ramificationGroup_iff_of_henselian hE]
    intro x hx
    rw [← valuation_algebraMap_lt_iff (rfl : B.comap (algebraMap E N) = _), map_sub]
    have h1 : algebraMap E N (AlgEquiv.restrictNormalHom E σ x) = σ (algebraMap E N x) :=
      AlgEquiv.restrictNormal_commutes σ E x
    rw [h1]
    exact (mem_ramificationGroup_iff_of_henselian hB).1 hσ _
      ((map_ne_zero_iff _ (algebraMap E N).injective).2 hx)
  · obtain ⟨g', hg', rfl⟩ := exists_mem_ramificationGroup_restrictNormalHom_eq hB hg
    exact ⟨g', hg', rfl⟩

end Galois

end ValuationSubring
