module

public import Formalized.P0086.Tame.ValueTranscendental
public import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.FieldTheory.Normal.FixedField

/-!
# P0086: values of integral elements

Let `t` be value transcendental over `C`, and let `N` be a finite normal extension of `C(t)`. Let
`y` be an element of `N` that is integral over `C[t]` and such that `y / t ^ D` is integral over
`C[t⁻¹]`. Then a power, say the `k`-th power, of the greatest value of a conjugate of `y` is the
value of `c * t ^ s` with `c` in `C` and `0 ≤ s ≤ k * D`
(`ValuationSubring.IsValueTranscendental.exists_hasExponent_of_isIntegral`). To see this, look at
the elementary symmetric function of the conjugates of `y` whose degree is the number of conjugates
with the greatest value.
-/

@[expose] public section

open IsLocalRing Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace ValuationSubring

variable {C N : Type*} [Field C] [Field N] [Algebra C N] {V : ValuationSubring N} {t : N}

theorem IsValueTranscendental.transcendental (ht : V.IsValueTranscendental C t) :
    Transcendental C t := by
  rintro ⟨P, hP, h⟩
  obtain ⟨c, hc, n, hn⟩ := ht.exists_valuation_aeval_sub_lt hP
  rw [h, map_zero] at hn
  exact not_lt_zero hn

theorem IsValueTranscendental.inv (ht : V.IsValueTranscendental C t) :
    V.IsValueTranscendental C t⁻¹ := by
  intro n c hn h
  refine ht n c⁻¹ hn ?_
  rw [map_inv₀, map_inv₀, ← h, inv_pow, map_inv₀, inv_inv]

/-- The elements of `C(t)` that are integral over `C[t]` have an exponent that is not negative. -/
theorem IsValueTranscendental.exists_hasExponent_natCast (ht : V.IsValueTranscendental C t) {z : N}
    (hz : z ∈ C⟮t⟯) (hz0 : z ≠ 0) (hint : IsIntegral (Algebra.adjoin C {t}) z) :
    ∃ n : ℕ, V.HasExponent C t (V.valuation z) n := by
  have : IsIntegrallyClosed (Algebra.adjoin C {t}) :=
    IsIntegrallyClosed.of_equiv (algEquivOfTranscendental C t ht.transcendental).toRingEquiv
  have h1 : IsIntegral (Algebra.adjoin C {t}) (⟨z, hz⟩ : C⟮t⟯) := by
    rw [← isIntegral_algebraMap_iff (B := N)]
    exact hint
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  have hw' : (w : N) = z := congrArg Subtype.val hw
  obtain ⟨P, hP⟩ : ∃ P : C[X], aeval t P = z := by
    have h2 : (w : N) ∈ (aeval (R := C) t).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact w.2
    obtain ⟨P, hP⟩ := h2
    exact ⟨P, hP.trans hw'⟩
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hz0 (by rw [← hP, map_zero])
  obtain ⟨c, hc, n, hn⟩ := ht.exists_valuation_aeval_sub_lt hP0
  refine ⟨n, c, hc, ?_⟩
  rw [hP] at hn
  rw [zpow_natCast]
  conv_rhs => rw [← sub_sub_cancel z (algebraMap C N c * t ^ n)]
  exact (V.valuation.map_sub_eq_of_lt_left hn).symm

/-- The elements of `C(t)` that are integral over `C[t⁻¹]` have an exponent that is not
positive. -/
theorem IsValueTranscendental.exists_hasExponent_neg_natCast (ht : V.IsValueTranscendental C t)
    {z : N} (hz : z ∈ C⟮t⟯) (hz0 : z ≠ 0) (hint : IsIntegral (Algebra.adjoin C {t⁻¹}) z) :
    ∃ n : ℕ, V.HasExponent C t (V.valuation z) (-n) := by
  have h1 : z ∈ C⟮t⁻¹⟯ := by
    refine (adjoin_simple_le_iff.2 ?_ : C⟮t⟯ ≤ C⟮t⁻¹⟯) hz
    have h2 := inv_mem (mem_adjoin_simple_self C t⁻¹)
    rwa [inv_inv] at h2
  obtain ⟨n, c, hc, hn⟩ := ht.inv.exists_hasExponent_natCast h1 hz0 hint
  exact ⟨n, c, hc, by rw [hn, inv_zpow', zpow_neg]⟩

section Normal

variable [FiniteDimensional C⟮t⟯ N] [Normal C⟮t⟯ N]

omit [FiniteDimensional C⟮t⟯ N] in
/-- An element that is fixed by all automorphisms has a power in the ground field. -/
theorem exists_pow_mem_of_forall_eq {z : N} (hz : ∀ σ : N ≃ₐ[C⟮t⟯] N, σ z = z) :
    ∃ n : ℕ, n ≠ 0 ∧ z ^ n ∈ C⟮t⟯ := by
  have h1 := TauCeti.IntermediateField.isPurelyInseparable_fixedField_top C⟮t⟯ N
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem C⟮t⟯ (ringExpChar C⟮t⟯)
    (⟨z, fun σ => hz σ⟩ : fixedField (⊤ : Subgroup (N ≃ₐ[C⟮t⟯] N)))
  have h2 : (a : N) = z ^ ringExpChar C⟮t⟯ ^ n := congrArg Subtype.val ha
  exact ⟨ringExpChar C⟮t⟯ ^ n, pow_ne_zero _ (expChar_pos C⟮t⟯ (ringExpChar C⟮t⟯)).ne', h2 ▸ a.2⟩

omit [FiniteDimensional C⟮t⟯ N] [Normal C⟮t⟯ N] in
/-- The conjugates of an integral element are integral. -/
theorem isIntegral_apply {A : Subalgebra C N} (hA : ∀ a ∈ A, a ∈ C⟮t⟯) {y : N}
    (hy : IsIntegral A y) (σ : N ≃ₐ[C⟮t⟯] N) : IsIntegral A (σ y) := by
  obtain ⟨p, hp, h⟩ := hy
  refine ⟨p, hp, ?_⟩
  have h1 : (σ : N →+* N).comp (algebraMap A N) = algebraMap A N :=
    RingHom.ext fun a => σ.commutes ⟨a, hA a a.2⟩
  have h2 := congrArg (σ : N →+* N) h
  rw [hom_eval₂, h1, map_zero] at h2
  exact h2

/-- **Newton's formula for the greatest value.** Let `y` be integral over `C[t]`, and let
`y / t ^ D` be integral over `C[t⁻¹]`. Then a power of the greatest value of a conjugate of `y` has
an exponent between `0` and `D` times the power. -/
theorem IsValueTranscendental.exists_hasExponent_of_isIntegral (ht : V.IsValueTranscendental C t)
    {y : N} (hy0 : y ≠ 0) {D : ℕ} (h0 : IsIntegral (Algebra.adjoin C {t}) y)
    (hD : IsIntegral (Algebra.adjoin C {t⁻¹}) (y / t ^ D)) {σ₀ : N ≃ₐ[C⟮t⟯] N}
    (hmax : ∀ σ : N ≃ₐ[C⟮t⟯] N, V.valuation (σ y) ≤ V.valuation (σ₀ y)) :
    ∃ K : ℕ, K ≠ 0 ∧ ∃ s : ℕ, s ≤ K * D ∧ V.HasExponent C t (V.valuation (σ₀ y) ^ K) s := by
  classical
  let Γ := N ≃ₐ[C⟮t⟯] N
  let _ : Fintype Γ := AlgEquiv.fintype C⟮t⟯ N
  have ht0 := ht.ne_zero
  -- the elementary symmetric functions of the conjugates
  let E (k : ℕ) (x : N) : N := ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset Γ), ∏ σ ∈ T, σ x
  have hE (k : ℕ) (x : N) (τ : Γ) : τ (E k x) = E k x := by
    let f : Γ ↪ Γ := (Equiv.mulLeft τ).toEmbedding
    have h1 : τ (E k x) = ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset Γ),
        ∏ σ ∈ T.map f, σ x := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [map_prod, Finset.prod_map]
      rfl
    have h2 : (Finset.univ : Finset Γ).map f = Finset.univ :=
      Finset.map_univ_equiv (Equiv.mulLeft τ)
    rw [h1]
    conv_rhs => rw [show E k x = ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset Γ),
      ∏ σ ∈ T, σ x from rfl, ← h2, Finset.powersetCard_map, Finset.sum_map]
    rfl
  have hEint (k : ℕ) {A : Subalgebra C N} (hA : ∀ a ∈ A, a ∈ C⟮t⟯) {x : N} (hx : IsIntegral A x) :
      IsIntegral A (E k x) :=
    IsIntegral.sum _ fun T _ => IsIntegral.prod _ fun σ _ => isIntegral_apply hA hx σ
  -- the number of conjugates with the greatest value
  let S : Finset Γ := Finset.univ.filter fun σ => V.valuation (σ y) = V.valuation (σ₀ y)
  have hσ₀ : V.valuation (σ₀ y) ≠ 0 :=
    V.valuation.ne_zero_iff.2 ((map_ne_zero_iff σ₀ σ₀.injective).2 hy0)
  have hval : V.valuation (E S.card y) = V.valuation (σ₀ y) ^ S.card := by
    have h1 : V.valuation (∏ σ ∈ S, σ y) = V.valuation (σ₀ y) ^ S.card := by
      rw [map_prod, Finset.prod_congr rfl fun σ hσ => (Finset.mem_filter.1 hσ).2,
        Finset.prod_const]
    rw [← h1]
    refine V.valuation.map_sum_eq_of_lt
      (Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, rfl⟩) fun T hT => ?_
    rw [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_singleton] at hT
    obtain ⟨⟨-, hcard⟩, hTS⟩ := hT
    obtain ⟨σ₁, hσ₁, hσ₁S⟩ : ∃ σ₁ ∈ T, σ₁ ∉ S := by
      by_contra! h2
      exact hTS (Finset.eq_of_subset_of_card_le h2 hcard.ge)
    have hlt : V.valuation (σ₁ y) < V.valuation (σ₀ y) :=
      lt_of_le_of_ne (hmax σ₁) fun h2 => hσ₁S (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
    rw [h1, ← hcard, map_prod, ← Finset.mul_prod_erase T _ hσ₁, ← Finset.card_erase_add_one hσ₁,
      pow_succ']
    refine (mul_le_mul_right (Finset.prod_le_pow_card _ _ _ fun σ _ => hmax σ) _).trans_lt ?_
    exact mul_lt_mul_of_pos_right hlt (pow_pos (pos_iff_ne_zero.2 hσ₀) _)
  have hScard : S.card ≠ 0 :=
    Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ σ₀, rfl⟩)
  have hE0 : E S.card y ≠ 0 := by
    rw [← V.valuation.ne_zero_iff, hval]
    exact pow_ne_zero _ hσ₀
  obtain ⟨q, hq, hqF⟩ := exists_pow_mem_of_forall_eq (hE S.card y)
  have hA0 : ∀ a ∈ Algebra.adjoin C {t}, a ∈ C⟮t⟯ := fun a ha => algebra_adjoin_le_adjoin C {t} ha
  have hAD : ∀ a ∈ Algebra.adjoin C {t⁻¹}, a ∈ C⟮t⟯ := fun a ha =>
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self C t)) : C⟮t⁻¹⟯ ≤ C⟮t⟯)
      (algebra_adjoin_le_adjoin C {t⁻¹} ha)
  obtain ⟨n, hn⟩ := ht.exists_hasExponent_natCast hqF (pow_ne_zero q hE0)
    ((hEint S.card hA0 h0).pow q)
  -- the same for `y / t ^ D`
  have hdiv : E S.card (y / t ^ D) = E S.card y / t ^ (S.card * D) := by
    change ∑ T ∈ _, _ = (∑ T ∈ _, _) / _
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun T hT => ?_
    have h3 (σ : Γ) : σ (y / t ^ D) = σ y / t ^ D := by
      rw [map_div₀, map_pow]
      congr 2
      exact σ.commutes (AdjoinSimple.gen C t)
    rw [Finset.prod_congr rfl fun σ _ => h3 σ, Finset.prod_div_distrib, Finset.prod_const,
      (Finset.mem_powersetCard.1 hT).2, ← pow_mul, mul_comm D]
  have h4 : (E S.card (y / t ^ D)) ^ q = E S.card y ^ q / t ^ (S.card * q * D) := by
    rw [hdiv, div_pow, ← pow_mul]
    congr 2
    ring
  obtain ⟨m, hm⟩ := ht.exists_hasExponent_neg_natCast (z := E S.card (y / t ^ D) ^ q)
    (by
      rw [h4]
      exact div_mem hqF (pow_mem (mem_adjoin_simple_self C t) _))
    (by
      rw [h4]
      exact div_ne_zero (pow_ne_zero q hE0) (pow_ne_zero _ ht0))
    ((hEint S.card hAD hD).pow q)
  have h5 : V.HasExponent C t (V.valuation (t ^ (S.card * q * D))) ((S.card * q * D : ℕ) : ℤ) :=
    ⟨1, one_ne_zero, by rw [map_one, one_mul, zpow_natCast]⟩
  have h6 := hm.mul ht0 h5
  rw [← map_mul, h4, div_mul_cancel₀ _ (pow_ne_zero _ ht0)] at h6
  have h7 := hn.unique ht h6
  refine ⟨S.card * q, mul_ne_zero hScard hq, n, ?_, ?_⟩
  · omega
  · rwa [pow_mul, ← hval, ← map_pow]

end Normal

end ValuationSubring
