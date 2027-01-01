module

public import Formalized.P0086.Tame.TrivialRamification
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Nilpotent

/-!
# P0086: Artin–Schreier closed residue fields

Let `(K, V)` be a henselian field whose residue field has characteristic `p > 0` and is
Artin–Schreier closed, that is, every element of the residue field is of the form `z ^ p - z`. We
show that a Galois extension of `K` of degree `p` has a nontrivial ramification group
(`ValuationSubring.finrank_ne_of_ramificationGroup_eq_bot`). It follows that the Galois group of a
finite Galois extension with a trivial ramification group has no nontrivial quotient that is a
`p`-group (`ValuationSubring.map_eq_one_of_ramificationGroup_eq_bot`).
-/

@[expose] public section

open IsLocalRing Module

namespace P0086.Tame

/-- **Additive Hilbert 90.** Let `σ` be an automorphism of order `p` of a field of characteristic
`p`. Then `σ b = b + 1` for some element `b`. -/
theorem exists_apply_eq_add_one {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {σ : k ≃+* k} (h1 : σ ≠ 1) (hp : σ ^ p = 1) : ∃ b, σ b = b + 1 := by
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let E := Module.End (ZMod p) k
  let S : E := (σ : k →+ k).toZModLinearMap p
  have hS (n : ℕ) (x : k) : (S ^ n) x = (σ ^ n) x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, mul_apply_eq_comp, ih]
      rfl
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  -- the endomorphism `σ - 1` is nilpotent
  let N : E := S - 1
  have hN (x : k) : N x = σ x - x := rfl
  have hNp : N ^ p = 0 := by
    have h2 : S ^ p = 1 := LinearMap.ext fun x => by rw [hS, hp]; rfl
    rw [sub_pow_char_of_commute p (Commute.one_right S), h2, one_pow, sub_self]
  classical
  have hex : ∃ m, N ^ m = 0 := ⟨p, hNp⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 2 := by
    have h2 : Nat.find hex ≠ 0 := fun h => by
      have h3 := Nat.find_spec hex
      rw [h, pow_zero] at h3
      exact one_ne_zero h3
    have h3 : Nat.find hex ≠ 1 := fun h => by
      have h3 := Nat.find_spec hex
      rw [h, pow_one] at h3
      refine h1 (RingEquiv.ext fun x => ?_)
      have h4 := hN x
      rw [h3] at h4
      exact sub_eq_zero.1 h4.symm
    exact ⟨Nat.find hex - 2, by omega⟩
  have h2 : N ^ (m + 1) ≠ 0 := Nat.find_min hex (by omega)
  have h3 : N ^ (m + 2) = 0 := hm ▸ Nat.find_spec hex
  obtain ⟨x, hx⟩ : ∃ x, (N ^ (m + 1)) x ≠ 0 := by
    by_contra! h
    exact h2 (LinearMap.ext h)
  have h4 : σ ((N ^ (m + 1)) x) = (N ^ (m + 1)) x := by
    rw [← sub_eq_zero, ← hN, ← mul_apply_eq_comp, ← pow_succ', h3]
    rfl
  refine ⟨(N ^ m) x / (N ^ (m + 1)) x, ?_⟩
  have h5 : σ ((N ^ m) x) = (N ^ m) x + (N ^ (m + 1)) x := by
    rw [pow_succ', mul_apply_eq_comp, hN]
    ring
  rw [map_div₀, h4, h5, add_div, div_self hx]

end P0086.Tame

namespace ValuationSubring

/-- Let `L` be a Galois extension of degree `p` of a henselian field with a trivial ramification
group. Then some automorphism `τ` of the residue field of `L` that is induced by an automorphism of
`L` satisfies `τ b = b + 1` for an element `b` such that `b ^ p - b` lies in the residue field of
`K`. -/
theorem exists_residueAutHom_apply_eq_add_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {V : ValuationSubring K} [HenselianLocalRing V]
    {B : ValuationSubring L} (hB : B.comap (algebraMap K L) = V) {p : ℕ} [Fact p.Prime]
    [CharP (ResidueField V) p] (hR : B.ramificationGroup K = ⊥) (hpL : finrank K L = p) :
    letI := (residueFieldMap hB).toAlgebra
    ∃ (σ : L ≃ₐ[K] L) (b : ResidueField B) (c : ResidueField V),
      residueAutHom hB σ b = b + 1 ∧ residueFieldMap hB c = b ^ p - b := by
  have hp : p.Prime := Fact.out
  have hexp : ringExpChar (ResidueField V) = p := by
    have : ExpChar (ResidueField V) p := .prime hp
    exact ringExpChar.eq (ResidueField V) p
  -- the residue extension has degree `p`
  let _ : Algebra (ResidueField V) (ResidueField B) := (residueFieldMap hB).toAlgebra
  have hf : finrank (ResidueField V) (ResidueField B) = p := by
    obtain ⟨hd, he, -⟩ := of_ramificationGroup_eq_bot hB hR
    have h1 := finrank_eq_henselianDefect_mul hB
    rw [hd, one_mul, hpL] at h1
    rw [hexp] at he
    have h2 : extRamificationIndex hB = 1 :=
      Nat.eq_one_of_dvd_coprimes he (h1 ▸ dvd_mul_right _ _) dvd_rfl
    rw [h2, one_mul, inertiaDegree_def] at h1
    exact h1.symm
  have : FiniteDimensional (ResidueField V) (ResidueField B) :=
    finiteDimensional_residueField_of_comap_eq hB
  -- an automorphism of order `p` that does not lie in the inertia group
  have hcard : Nat.card (L ≃ₐ[K] L) = p := by rw [IsGalois.card_aut_eq_finrank, hpL]
  have : Nontrivial (L ≃ₐ[K] L) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    exact hp.one_lt
  obtain ⟨σ, hσ⟩ := exists_ne (1 : L ≃ₐ[K] L)
  have hσp : σ ^ p = 1 := by rw [← hcard, pow_card_eq_one']
  have hinert : σ ∉ B.inertiaGroup (L ≃ₐ[K] L) := by
    intro h
    have h1 := mem_ramificationGroup_of_pow_eq_one hB h (k := 1) (by rw [hexp, pow_one, hσp])
    rw [hR, Subgroup.mem_bot] at h1
    exact hσ h1
  rw [mem_inertiaGroup_iff_valuation_lt_one hB] at hinert
  push Not at hinert
  obtain ⟨y, hy, hσy⟩ := hinert
  let τ := residueAutHom hB σ
  have hτ : (τ : ResidueField B ≃+* ResidueField B) ≠ 1 := by
    intro h
    have h1 : τ (residue B ⟨y, hy⟩) = residue B ⟨y, hy⟩ := DFunLike.congr_fun h (residue B ⟨y, hy⟩)
    rw [residueAutHom_residue, residue_eq_residue_iff] at h1
    exact absurd h1 (not_lt.2 hσy)
  have hτp : τ ^ p = 1 := by rw [← map_pow, hσp, map_one]
  have hτp' : (τ : ResidueField B ≃+* ResidueField B) ^ p = 1 := by
    have h1 (n : ℕ) (x : ResidueField B) :
        ((τ : ResidueField B ≃+* ResidueField B) ^ n) x = (τ ^ n) x := by
      induction n generalizing x with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, pow_succ, RingAut.mul_apply, AlgEquiv.mul_apply, ih]
        rfl
    refine RingEquiv.ext fun x => ?_
    rw [h1, hτp]
    rfl
  have : CharP (ResidueField B) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField V) (ResidueField B)).injective p
  obtain ⟨b, hb⟩ := P0086.Tame.exists_apply_eq_add_one hτ hτp'
  have hb' : τ b = b + 1 := hb
  -- the element `b ^ p - b` is fixed by `τ`, so it lies in the residue field of `K`
  let F : IntermediateField (ResidueField V) (ResidueField B) :=
    IntermediateField.fixedField (Subgroup.zpowers τ)
  have hF (x : ResidueField B) : x ∈ F ↔ τ x = x := by
    rw [IntermediateField.mem_fixedField_iff]
    refine ⟨fun h => h τ (Subgroup.mem_zpowers τ), fun h g hg => ?_⟩
    have h1 : Subgroup.zpowers τ ≤ MulAction.stabilizer _ x := Subgroup.zpowers_le.2 h
    exact h1 hg
  have hFbot : F = ⊥ := by
    have h1 : finrank (ResidueField V) F * finrank F (ResidueField B) = p := by
      rw [finrank_mul_finrank, hf]
    rcases (Nat.dvd_prime hp).1 (Dvd.intro_left _ h1) with h2 | h2
    · have h3 : b ∈ F := by
        rw [IntermediateField.finrank_eq_one_iff_eq_top.1 h2]
        exact IntermediateField.mem_top
      rw [hF, hb'] at h3
      exact absurd h3 (by simp)
    · rw [h2] at h1
      exact IntermediateField.finrank_eq_one_iff.1 (Nat.eq_of_mul_eq_mul_right hp.pos (by omega))
  have hbF : b ^ p - b ∈ F := by
    rw [hF, map_sub, map_pow, hb', add_pow_char, one_pow]
    ring
  rw [hFbot, IntermediateField.mem_bot] at hbF
  obtain ⟨c, hc⟩ := hbF
  exact ⟨σ, b, c, hb', hc⟩

/-- Let the residue field of a henselian field be Artin–Schreier closed. Then the degree of a Galois
extension with a trivial ramification group is not the residue characteristic. -/
theorem finrank_ne_of_ramificationGroup_eq_bot {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {V : ValuationSubring K} [HenselianLocalRing V]
    {B : ValuationSubring L} (hB : B.comap (algebraMap K L) = V) {p : ℕ} [Fact p.Prime]
    [CharP (ResidueField V) p] (hAS : ∀ x : ResidueField V, ∃ z, z ^ p - z = x)
    (hR : B.ramificationGroup K = ⊥) : finrank K L ≠ p := by
  intro hpL
  have hp : p.Prime := Fact.out
  let _ : Algebra (ResidueField V) (ResidueField B) := (residueFieldMap hB).toAlgebra
  have : CharP (ResidueField B) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField V) (ResidueField B)).injective p
  obtain ⟨σ, b, c, hb, hc⟩ := exists_residueAutHom_apply_eq_add_one hB hR hpL
  obtain ⟨z, rfl⟩ := hAS c
  -- the element `b - z` lies in the prime field
  have h1 : b - residueFieldMap hB z ∈ (⊥ : Subfield (ResidueField B)) := by
    rw [Subfield.mem_bot_iff_pow_eq_self (ResidueField B) p, sub_pow_char, ← map_pow]
    rw [map_sub] at hc
    linear_combination -hc
  have h2 : (⊥ : Subfield (ResidueField B)) ≤
      ((residueAutHom hB σ : ResidueField B ≃ₐ[ResidueField V] ResidueField B) :
        ResidueField B →+* ResidueField B).eqLocusField (RingHom.id _) := bot_le
  have h3 : residueAutHom hB σ (b - residueFieldMap hB z) = b - residueFieldMap hB z := h2 h1
  have h4 : residueAutHom hB σ (residueFieldMap hB z) = residueFieldMap hB z :=
    AlgEquiv.commutes _ z
  rw [map_sub, h4, hb] at h3
  exact one_ne_zero (α := ResidueField B) (by linear_combination h3)

/-- Let the residue field of a henselian field be Artin–Schreier closed, and let `L` be a finite
Galois extension with a trivial ramification group. Then the Galois group of `L` has no nontrivial
quotient that is a `p`-group. -/
theorem map_eq_one_of_ramificationGroup_eq_bot {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {V : ValuationSubring K} [HenselianLocalRing V]
    {B : ValuationSubring L} (hB : B.comap (algebraMap K L) = V) {p : ℕ} [Fact p.Prime]
    [CharP (ResidueField V) p] (hAS : ∀ x : ResidueField V, ∃ z, z ^ p - z = x)
    (hR : B.ramificationGroup K = ⊥) {Q : Type*} [Group Q] (φ : (L ≃ₐ[K] L) →* Q)
    (hφ : ∀ g, ∃ k : ℕ, φ g ^ p ^ k = 1) (g : L ≃ₐ[K] L) : φ g = 1 := by
  by_contra hg
  have hP : IsPGroup p φ.range := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨k, hk⟩ := hφ g
    exact ⟨k, Subtype.ext hk⟩
  have : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
  have : Nontrivial φ.range := ⟨⟨⟨φ g, g, rfl⟩, 1, fun h => hg (congrArg Subtype.val h)⟩⟩
  have : Group.IsNilpotent φ.range := hP.isNilpotent
  -- a normal subgroup of index `p`
  obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup φ.range)).resolve_left bot_ne_top
  have hMn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  have hMp : M.index = p := (hP.isCoatom_iff_index_eq_prime).1 hM
  let M' : Subgroup (L ≃ₐ[K] L) := M.comap φ.rangeRestrict
  have hM'n : M'.Normal := hMn.comap _
  have hM'p : M'.index = p := by
    rw [Subgroup.index_comap_of_surjective _ φ.rangeRestrict_surjective, hMp]
  let L₃ := IntermediateField.fixedField M'
  have hL₃ : IsGalois K L₃ := IsGalois.of_fixedField_normal_subgroup M'
  have hB₃ : (B.comap (algebraMap L₃ L)).comap (algebraMap K L₃) = V :=
    comap_intermediateField hB L₃
  refine finrank_ne_of_ramificationGroup_eq_bot hB₃ hAS ?_ ?_
  · rw [← map_restrictNormalHom_ramificationGroup hB L₃, hR, Subgroup.map_bot]
  · have h1 : finrank K L₃ * finrank L₃ L = finrank K L := finrank_mul_finrank K L₃ L
    rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank K L,
      ← M'.index_mul_card, hM'p] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1

end ValuationSubring
