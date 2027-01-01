module

public import Formalized.P0086.Tame.ArtinSchreierFinite
public import Formalized.P0086.Tame.ImmediateSubfield
import Mathlib.GroupTheory.Nilpotent

/-!
# P0086: finite quotients of the Galois group of a tame field

Let `(K, V)` be a tame field with a residue field of characteristic `p` that is Artin–Schreier
finite, and let `Ω` be its algebraic closure. We show that for every number `n` there is a finite
set `T` of elements of `Ω` with the following property: if `𝒦` is an open normal subgroup of the
Galois group of `Ω` whose index is a power of `p` and at most `n`, then every automorphism that
fixes the elements of `T` lies in `𝒦` (`P0086.Tame.exists_finite_forall_mem_of_index_le`).
-/

@[expose] public section

open IntermediateField IsLocalRing Module Polynomial ValuationSubring

universe u

namespace P0086.Tame

/-- **Artin–Schreier generators.** Let `L` be a Galois extension of degree `p` of a henselian field
`K` with a trivial ramification group. Let `C` be a set of elements of the valuation ring whose
residues represent all classes modulo the elements `z ^ p - z`. Then some `c ∈ C` has a root `ϑ` of
`X ^ p - X - c` in `L` that does not lie in `K`. -/
theorem exists_pow_sub_eq_and_notMem_range {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {V : ValuationSubring K} [HenselianLocalRing V]
    {B : ValuationSubring L} (hB : B.comap (algebraMap K L) = V) {p : ℕ} [Fact p.Prime]
    [CharP (ResidueField V) p] (hR : B.ramificationGroup K = ⊥) (hpL : finrank K L = p) {C : Set V}
    (hC : ∀ x : ResidueField V, ∃ c ∈ C, ∃ z, z ^ p - z = x - residue V c) :
    ∃ c ∈ C, ∃ ϑ : L, ϑ ^ p - ϑ = algebraMap K L (c : V) ∧ ϑ ∉ (algebraMap K L).range := by
  have hp : p.Prime := Fact.out
  let _ : Algebra (ResidueField V) (ResidueField B) := (residueFieldMap hB).toAlgebra
  have : CharP (ResidueField B) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField V) (ResidueField B)).injective p
  have : HenselianLocalRing B := henselianLocalRing_of_comap_eq V hB
  obtain ⟨σ, b, x, hb, hx⟩ := exists_residueAutHom_apply_eq_add_one hB hR hpL
  obtain ⟨c, hcC, z, hz⟩ := hC x
  -- a root in the residue field
  let b' := b - residueFieldMap hB z
  have hb' : b' ^ p - b' = residueFieldMap hB (residue V c) := by
    have h1 : residueFieldMap hB (z ^ p - z) = residueFieldMap hB (x - residue V c) :=
      congrArg _ hz
    rw [map_sub, map_sub, map_pow] at h1
    rw [show b' = b - residueFieldMap hB z from rfl, sub_pow_char]
    linear_combination -hx - h1
  have hσb' : residueAutHom hB σ b' = b' + 1 := by
    have h1 : residueAutHom hB σ (residueFieldMap hB z) = residueFieldMap hB z :=
      AlgEquiv.commutes _ z
    rw [show b' = b - residueFieldMap hB z from rfl, map_sub, h1, hb]
    ring
  obtain ⟨β, hβ⟩ := residue_surjective b'
  -- the root in `L`
  let c' : B := restrictAlgebraMap hB c
  have hc' : residue B c' = residueFieldMap hB (residue V c) := (residueFieldMap_residue hB c).symm
  obtain ⟨ϑ, hϑ, hϑb⟩ := HenselianLocalRing.is_henselian (X ^ p - X - Polynomial.C c')
    (by
      have h1 : (X ^ p - X - Polynomial.C c' : B[X]) = X ^ p - (X + Polynomial.C c') := by ring
      rw [h1]
      exact monic_X_pow_sub (by
        rw [degree_X_add_C]
        exact_mod_cast hp.one_lt)) β
    (by
      rw [← residue_eq_zero_iff]
      simp only [eval_sub, eval_pow, eval_X, eval_C, map_sub, map_pow, hβ, hc', hb', sub_self])
    (by
      rw [← residue_ne_zero_iff_isUnit]
      simp [derivative_X_pow])
  refine ⟨c, hcC, ϑ, ?_, ?_⟩
  · have h1 : (ϑ : B) ^ p - ϑ = c' := by
      have h2 : eval ϑ (X ^ p - X - Polynomial.C c' : B[X]) = 0 := hϑ
      rw [eval_sub, eval_sub, eval_pow, eval_X, eval_C] at h2
      exact sub_eq_zero.1 h2
    exact congrArg B.subtype h1
  · rintro ⟨y, hy⟩
    have hyV : y ∈ V := by
      rw [← hB, ValuationSubring.mem_comap, hy]
      exact ϑ.2
    have h1 : residue B ϑ = residueFieldMap hB (residue V ⟨y, hyV⟩) := by
      rw [residueFieldMap_residue]
      exact congrArg _ (Subtype.ext hy.symm)
    have h2 : residue B ϑ = b' := by
      rw [← hβ, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      exact hϑb
    have h3 : residueAutHom hB σ b' = b' := by
      rw [← h2, h1]
      exact AlgEquiv.commutes _ _
    rw [h3] at hσb'
    exact one_ne_zero (left_eq_add.1 hσb')

/-- The field that is fixed by the powers of an automorphism. -/
theorem mem_fixedField_zpowers_iff {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {g : Ω ≃ₐ[K] Ω} {x : Ω} : x ∈ fixedField (Subgroup.zpowers g) ↔ g x = x := by
  rw [mem_fixedField_iff]
  refine ⟨fun h => h g (Subgroup.mem_zpowers g), fun h g' hg' => ?_⟩
  have h1 : Subgroup.zpowers g ≤ MulAction.stabilizer _ x := Subgroup.zpowers_le.2 h
  exact h1 hg'

section Galois

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
  {O : ValuationSubring Ω} {p : ℕ} [Fact p.Prime]

/-- A subgroup of the Galois group is *open* if it contains all automorphisms that fix the elements
of some finite set. -/
def IsOpenSubgroup {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (𝒦 : Subgroup (Ω ≃ₐ[K] Ω)) :
    Prop :=
  ∃ T : Set Ω, T.Finite ∧ ∀ g : Ω ≃ₐ[K] Ω, (∀ x ∈ T, g x = x) → g ∈ 𝒦

/-- **Quotients of order `p`.** Let `(K, V)` be a tame field with an Artin–Schreier finite residue
field of characteristic `p`. Then there is a finite set `T` such that every open normal subgroup of
index `p` contains all automorphisms that fix the elements of `T`. -/
theorem exists_finite_forall_mem_of_index_eq (hK : (O.comap (algebraMap K Ω)).IsTame)
    (hAF : IsArtinSchreierFinite (ResidueField (O.comap (algebraMap K Ω))))
    [CharP (ResidueField (O.comap (algebraMap K Ω))) p] :
    ∃ T : Set Ω, T.Finite ∧ ∀ 𝒦 : Subgroup (Ω ≃ₐ[K] Ω), 𝒦.Normal → 𝒦.index = p →
      IsOpenSubgroup 𝒦 → ∀ g : Ω ≃ₐ[K] Ω, (∀ x ∈ T, g x = x) → g ∈ 𝒦 := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨hh, hd, hpd⟩ := isTame_iff.1 hK
  have : PerfectField K := hd.isAlgebraicallyMaximal.perfectField_field hpd
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : Normal K Ω := IsAlgClosure.normal K Ω
  let V := O.comap (algebraMap K Ω)
  -- representatives of the finitely many classes modulo the elements `z ^ p - z`
  have hfin : Finite (ResidueField V ⧸ artinSchreierGroup (ResidueField V) p) :=
    hAF (ResidueField V) p
  choose c hc using fun q : ResidueField V ⧸ artinSchreierGroup (ResidueField V) p =>
    residue_surjective (R := V) q.out
  have hC (x : ResidueField V) : ∃ c' ∈ Set.range c, ∃ z, z ^ p - z = x - residue V c' := by
    refine ⟨c x, ⟨x, rfl⟩, mem_artinSchreierGroup_iff.1 ?_⟩
    rw [hc]
    have h1 := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq'
      (x : ResidueField V ⧸ artinSchreierGroup (ResidueField V) p))
    rwa [neg_add_eq_sub] at h1
  let P (c' : V) : Polynomial Ω := X ^ p - X - Polynomial.C (algebraMap K Ω c')
  have hP (c' : V) : P c' ≠ 0 := by
    have h1 : P c' = X ^ p - (X + Polynomial.C (algebraMap K Ω c')) := by ring
    rw [h1]
    exact (monic_X_pow_sub (by
      rw [degree_X_add_C]
      exact_mod_cast hp.one_lt)).ne_zero
  refine ⟨⋃ q, (P (c q)).rootSet Ω, Set.finite_iUnion fun q => rootSet_finite _ _,
    fun 𝒦 hn hi ⟨T₃, hT₃, h𝒦⟩ g hg => ?_⟩
  -- a finite Galois extension that determines the subgroup
  obtain ⟨N, hN, hNG, hTN⟩ := exists_isGalois_forall_mem (C := K) hT₃
    fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  let ρ : (Ω ≃ₐ[K] Ω) →* (N ≃ₐ[K] N) := AlgEquiv.restrictNormalHom N
  have hρ : Function.Surjective ρ := AlgEquiv.restrictNormalHom_surjective Ω
  have hρx (g : Ω ≃ₐ[K] Ω) (x : N) : ((ρ g x : N) : Ω) = g x :=
    AlgEquiv.restrictNormal_commutes g N x
  have hker : ρ.ker ≤ 𝒦 := fun h hh => h𝒦 h fun x hx => by
    have h1 := hρx h ⟨x, hTN hx⟩
    rw [MonoidHom.mem_ker.1 hh] at h1
    exact h1.symm
  let M := 𝒦.map ρ
  have hMn : M.Normal := hn.map ρ hρ
  have hMi : M.index = p := by rw [Subgroup.index_map_eq _ hρ hker, hi]
  let L := fixedField M
  have hL : IsGalois K L := IsGalois.of_fixedField_normal_subgroup M
  have hBN : (O.comap (algebraMap N Ω)).comap (algebraMap K N) = V := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hB : ((O.comap (algebraMap N Ω)).comap (algebraMap L N)).comap (algebraMap K L) = V :=
    comap_intermediateField hBN L
  have hLp : finrank K L = p := by
    have h1 : finrank K L * finrank L N = finrank K N := finrank_mul_finrank K L N
    rw [finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank K N, ← M.index_mul_card,
      hMi] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  -- an element of the finite set that generates the extension
  obtain ⟨_, ⟨q, rfl⟩, ϑ, hϑ, hϑK⟩ := exists_pow_sub_eq_and_notMem_range hB
    (hK.ramificationGroup_eq_bot hB) hLp hC
  have hgϑ : ρ g ϑ = ϑ := by
    refine Subtype.ext ((hρx g ϑ).trans (hg _ (Set.mem_iUnion.2 ⟨q, ?_⟩)))
    rw [mem_rootSet_of_ne (hP _)]
    have h1 := congrArg (fun x : L => ((x : N) : Ω)) hϑ
    simp only [P, map_sub, map_pow, aeval_X, aeval_C]
    refine sub_eq_zero.2 (Eq.trans ?_ h1)
    rfl
  by_contra hgk
  have hgM : ρ g ∉ M := by
    rintro ⟨g', hg', h1⟩
    refine hgk ?_
    have h2 : g'⁻¹ * g ∈ ρ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h1, inv_mul_cancel]
    have h3 := 𝒦.mul_mem hg' (hker h2)
    rwa [mul_inv_cancel_left] at h3
  -- the stabilizer of the generator is the whole group
  let S : Subgroup (N ≃ₐ[K] N) := MulAction.stabilizer _ (ϑ : N)
  have hMS : M ≤ S := fun h hh => ϑ.2 ⟨h, hh⟩
  have hgS : ρ g ∈ S := hgϑ
  have hS : S = ⊤ := by
    have h1 := Subgroup.relIndex_mul_index hMS
    rw [hMi] at h1
    rcases (Nat.dvd_prime hp).1 (Dvd.intro_left _ h1) with h2 | h2
    · exact Subgroup.index_eq_one.1 h2
    · rw [h2] at h1
      have h3 : M.relIndex S = 1 := Nat.eq_of_mul_eq_mul_right hp.pos (h1.trans (one_mul p).symm)
      exact absurd (Subgroup.relIndex_eq_one.1 h3 hgS) hgM
  refine hϑK ?_
  obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (ϑ : N)).2 fun h => by
    have h1 : h ∈ S := hS ▸ Subgroup.mem_top h
    exact h1
  exact ⟨y, Subtype.ext hy⟩

/-- Algebraic extensions of tame fields are tame. -/
theorem isTame_comap_intermediateField (hK : (O.comap (algebraMap K Ω)).IsTame)
    (F : IntermediateField K Ω) : (O.comap (algebraMap F Ω)).IsTame := by
  obtain ⟨hh, hd, hpd⟩ := isTame_iff.1 hK
  have : PerfectField K := hd.isAlgebraicallyMaximal.perfectField_field hpd
  have : Algebra.IsAlgebraic K F := inferInstance
  have : PerfectField F := Algebra.IsAlgebraic.perfectField (K := K)
  have hF : (O.comap (algebraMap F Ω)).comap (algebraMap K F) = O.comap (algebraMap K Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have : HenselianLocalRing (O.comap (algebraMap F Ω)) :=
    henselianLocalRing_of_comap_eq (O.comap (algebraMap K Ω)) hF
  have hram (N : IntermediateField F Ω) (h1 : FiniteDimensional F N) (h2 : IsGalois F N) :
      (O.comap (algebraMap N Ω)).ramificationGroup F = ⊥ :=
    ramificationGroup_eq_bot_of_isTame hK F N
  exact isTame_iff.2 ⟨inferInstance, isDefectless_of_forall_ramificationGroup_eq_bot hram,
    isPerfectDivisible_of_forall_ramificationGroup_eq_bot hram⟩

/-- Finite extensions of Artin–Schreier finite fields are Artin–Schreier finite. -/
theorem IsArtinSchreierFinite.of_finiteDimensional {k l : Type u} [Field k] [Field l] [Algebra k l]
    [FiniteDimensional k l] (h : IsArtinSchreierFinite k) : IsArtinSchreierFinite l := by
  intro l' _ _ _ p _ _
  let _ : Algebra k l' := ((algebraMap l l').comp (algebraMap k l)).toAlgebra
  have : IsScalarTower k l l' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional k l' := Module.Finite.trans l l'
  exact h l' p

end Galois

/-- A normal subgroup of finite index `≠ 1` whose quotient is a `p`-group lies in a normal subgroup
of index `p`. -/
theorem exists_normal_index_eq {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    [H.Normal] (hH : H.index ≠ 0) (hH1 : H.index ≠ 1) (h : ∀ g, ∃ k : ℕ, g ^ p ^ k ∈ H) :
    ∃ H₁ : Subgroup G, H₁.Normal ∧ H ≤ H₁ ∧ H₁.index = p := by
  have hP : IsPGroup p (G ⧸ H) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk⟩ := h g
    exact ⟨k, (QuotientGroup.eq_one_iff _).2 hk⟩
  have hfin : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hH
  have : Nontrivial (G ⧸ H) := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    exact lt_of_le_of_ne (Nat.pos_of_ne_zero hH) (Ne.symm hH1)
  have : Group.IsNilpotent (G ⧸ H) := hP.isNilpotent
  obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup (G ⧸ H))).resolve_left bot_ne_top
  have hMn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  have hMp : M.index = p := (hP.isCoatom_iff_index_eq_prime).1 hM
  refine ⟨M.comap (QuotientGroup.mk' H), hMn.comap _, fun g hg => ?_, ?_⟩
  · rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).2 hg]
    exact M.one_mem
  · rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective H), hMp]

/-- **Quotients that are `p`-groups.** Let `(K, V)` be a tame field with an Artin–Schreier finite
residue field of characteristic `p`. Then for every number `n` there is a finite set `T` such that
every open normal subgroup of index at most `n` whose quotient is a `p`-group contains all
automorphisms that fix the elements of `T`. -/
theorem exists_finite_forall_mem_of_index_le {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {O : ValuationSubring Ω} {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p] (n : ℕ) :
    ∀ (K : Type u) [Field K] [Algebra K Ω] [Algebra.IsAlgebraic K Ω],
      (O.comap (algebraMap K Ω)).IsTame →
      IsArtinSchreierFinite (ResidueField (O.comap (algebraMap K Ω))) →
        ∃ T : Set Ω, T.Finite ∧ ∀ 𝒦 : Subgroup (Ω ≃ₐ[K] Ω), 𝒦.Normal → 𝒦.index ≠ 0 →
          𝒦.index ≤ n → (∀ g : Ω ≃ₐ[K] Ω, ∃ k : ℕ, g ^ p ^ k ∈ 𝒦) → IsOpenSubgroup 𝒦 →
            ∀ g : Ω ≃ₐ[K] Ω, (∀ x ∈ T, g x = x) → g ∈ 𝒦 := by
  have hp : p.Prime := Fact.out
  have hchar (K : Type u) [Field K] [Algebra K Ω] :
      CharP (ResidueField (O.comap (algebraMap K Ω))) p :=
    (RingHom.charP_iff (residueFieldMap (rfl : O.comap (algebraMap K Ω) = _))
      (RingHom.injective _) p).2 inferInstance
  induction n with
  | zero =>
    intro K _ _ _ _ _
    exact ⟨∅, Set.finite_empty, fun 𝒦 _ h0 h _ _ => absurd (Nat.le_zero.1 h) h0⟩
  | succ n ih =>
    intro K _ _ _ hK hAF
    have := hchar K
    obtain ⟨T₁, hT₁, h₁⟩ := exists_finite_forall_mem_of_index_eq (p := p) hK hAF
    -- the extension that is generated by the first finite set
    let K₁ := adjoin K T₁
    have : Finite T₁ := hT₁
    have : FiniteDimensional K K₁ :=
      finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have hB : (O.comap (algebraMap K₁ Ω)).comap (algebraMap K K₁) = O.comap (algebraMap K Ω) := by
      rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    have hAF₁ : IsArtinSchreierFinite (ResidueField (O.comap (algebraMap K₁ Ω))) := by
      let _ : Algebra (ResidueField (O.comap (algebraMap K Ω)))
        (ResidueField (O.comap (algebraMap K₁ Ω))) := (residueFieldMap hB).toAlgebra
      have : FiniteDimensional (ResidueField (O.comap (algebraMap K Ω)))
        (ResidueField (O.comap (algebraMap K₁ Ω))) := finiteDimensional_residueField_of_comap_eq hB
      exact hAF.of_finiteDimensional
    obtain ⟨T₂, hT₂, h₂⟩ := ih K₁ (isTame_comap_intermediateField hK K₁) hAF₁
    refine ⟨T₁ ∪ T₂, hT₁.union hT₂, fun 𝒦 hn h0 hle hpow hopen g hg => ?_⟩
    by_cases hi : 𝒦.index = 1
    · rw [Subgroup.index_eq_one.1 hi]
      exact Subgroup.mem_top g
    obtain ⟨𝒦₁, hn₁, h𝒦₁, hi₁⟩ := exists_normal_index_eq h0 hi hpow
    have hopen₁ : IsOpenSubgroup 𝒦₁ := by
      obtain ⟨T, hT, h⟩ := hopen
      exact ⟨T, hT, fun g hg => h𝒦₁ (h g hg)⟩
    -- the restriction to the automorphisms over the larger field
    let f : (Ω ≃ₐ[K₁] Ω) →* (Ω ≃ₐ[K] Ω) := AlgEquiv.restrictScalarsHom K
    have hf : f.range ≤ 𝒦₁ := by
      rintro _ ⟨h, rfl⟩
      refine h₁ 𝒦₁ hn₁ hi₁ hopen₁ _ fun x hx => ?_
      exact h.commutes ⟨x, subset_adjoin K T₁ hx⟩
    have hrel : 𝒦.relIndex 𝒦₁ * p = 𝒦.index := by
      rw [← hi₁]
      exact Subgroup.relIndex_mul_index h𝒦₁
    have hrel0 : 𝒦.relIndex 𝒦₁ ≠ 0 := fun h => h0 (by rw [← hrel, h, zero_mul])
    have hle₁ : 𝒦.relIndex f.range ≤ 𝒦.relIndex 𝒦₁ := Subgroup.relIndex_le_of_le_right hf hrel0
    have h3 : 𝒦.relIndex 𝒦₁ ≤ n := by
      have h4 := Nat.mul_le_mul_left (𝒦.relIndex 𝒦₁) hp.two_le
      have h5 := Nat.pos_of_ne_zero hrel0
      omega
    have h4 : 𝒦.relIndex f.range ≠ 0 := fun h => by
      have h5 := Subgroup.relIndex_dvd_index_of_normal 𝒦 f.range
      rw [h] at h5
      exact h0 (Nat.eq_zero_of_zero_dvd h5)
    have hgK (x : K₁) : g x = x := by
      have h6 : K₁ ≤ fixedField (Subgroup.zpowers g) := adjoin_le_iff.2 fun x hx =>
        mem_fixedField_zpowers_iff.2 (hg x (Or.inl hx))
      exact mem_fixedField_zpowers_iff.1 (h6 x.2)
    let g' : Ω ≃ₐ[K₁] Ω := AlgEquiv.ofCommutes (g : Ω ≃+* Ω) hgK
    have hg' : f g' = g := AlgEquiv.ext fun _ => rfl
    have h7 := h₂ (𝒦.comap f) (hn.comap f) (by rwa [Subgroup.index_comap])
      (by rw [Subgroup.index_comap]; exact hle₁.trans h3)
      (fun h => by
        obtain ⟨k, hk⟩ := hpow (f h)
        exact ⟨k, by rwa [Subgroup.mem_comap, map_pow]⟩)
      (by
        obtain ⟨T, hT, h⟩ := hopen
        exact ⟨T, hT, fun g hg => h (f g) hg⟩) g' fun x hx => hg x (Or.inr hx)
    rwa [Subgroup.mem_comap, hg'] at h7

end P0086.Tame
