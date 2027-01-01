module

public import Formalized.P0086.Tame.LocalDegree
public import Formalized.P0086.Tame.StabilityFunctionField
import TauCeti.RingTheory.Valuation.AlgebraicExtension

/-!
# P0086: orthogonal families over a field with a transcendental element

Let `t` be value transcendental or residue transcendental over `C`. Then the value of a polynomial
in `t` over `C` is the greatest value of its monomials (`ValuationSubring.IsGauss`). This property
passes to algebraic extensions of `C`. It follows that a family of elements that are algebraic over
`C` and orthogonal over `C` is orthogonal over `C(t)`
(`P0086.Tame.IsOrthogonal.adjoin_of_isGauss`).
-/

@[expose] public section

open IsLocalRing Module Polynomial IntermediateField ValuationSubring
open scoped IntermediateField.algebraAdjoinAdjoin

namespace ValuationSubring

variable {C N : Type*} [Field C] [Field N] [Algebra C N] (V : ValuationSubring N) (t : N)

variable (C) in
/-- The value of a polynomial in `t` is the greatest value of its monomials. -/
def IsGauss : Prop := ∀ (P : C[X]) (n : ℕ),
  V.valuation (algebraMap C N (P.coeff n)) * V.valuation t ^ n ≤ V.valuation (aeval t P)

variable {V t}

theorem IsValueTranscendental.isGauss (ht : V.IsValueTranscendental C t) : V.IsGauss C t := by
  classical
  intro P n
  have hsum : aeval t P = ∑ i ∈ P.support, algebraMap C N (P.coeff i) * t ^ i := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  by_cases hn : P.coeff n = 0
  · rw [hn, map_zero, map_zero, zero_mul]
    exact zero_le
  have hns := mem_support_iff.2 hn
  obtain ⟨m, hm, hmax⟩ := P.support.exists_max_image
    (fun i => V.valuation (algebraMap C N (P.coeff i) * t ^ i)) ⟨n, hns⟩
  rw [← map_pow, ← map_mul]
  refine (hmax n hns).trans ?_
  rw [hsum]
  refine (V.valuation.map_sum_eq_of_lt (f := fun i => algebraMap C N (P.coeff i) * t ^ i) hm
    fun i hi => ?_).ge
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  refine lt_of_le_of_ne (hmax i hi.1) fun h => hi.2 ?_
  have h1 : V.HasExponent C t (V.valuation (algebraMap C N (P.coeff i) * t ^ i)) i :=
    ⟨P.coeff i, mem_support_iff.1 hi.1, by rw [zpow_natCast]⟩
  have h2 : V.HasExponent C t (V.valuation (algebraMap C N (P.coeff m) * t ^ m)) m :=
    ⟨P.coeff m, mem_support_iff.1 hm, by rw [zpow_natCast]⟩
  rw [h] at h1
  exact_mod_cast h1.unique ht h2

theorem IsResidueTranscendental.isGauss (ht : V.IsResidueTranscendental C t) :
    V.IsGauss C t := by
  intro P n
  rw [ht.valuation_eq_one, one_pow, mul_one]
  by_cases hn : P.coeff n = 0
  · rw [hn, map_zero, map_zero]
    exact zero_le
  -- divide by the coefficient with the greatest value
  obtain ⟨m, hm, hmax⟩ := P.support.exists_max_image
    (fun i => V.valuation (algebraMap C N (P.coeff i))) ⟨n, mem_support_iff.2 hn⟩
  have hm0 := mem_support_iff.1 hm
  have hv : V.valuation (algebraMap C N (P.coeff m)) ≠ 0 :=
    V.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hm0)
  have h1 := ht (Polynomial.C (P.coeff m)⁻¹ * P) (fun i => ?_) ⟨m, ?_⟩
  · rw [map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, inv_mul_eq_one₀ hv] at h1
    rw [← h1]
    exact hmax n (mem_support_iff.2 hn)
  · rw [coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀, inv_mul_le_one₀ (pos_iff_ne_zero.2 hv)]
    by_cases hi : P.coeff i = 0
    · rw [hi, map_zero, map_zero]
      exact zero_le
    · exact hmax i (mem_support_iff.2 hi)
  · rw [coeff_C_mul, inv_mul_cancel₀ hm0, map_one, map_one]

/-- The residue of the value of a polynomial with integral coefficients. -/
theorem exists_residue_eq_eval₂ {V : ValuationSubring N} {A : ValuationSubring C}
    (hA : V.comap (algebraMap C N) = A) (p : A[X]) {x : N} (hx : x ∈ V) :
    ∃ y : V, (y : N) = aeval x (p.map A.subtype) ∧
      residue V y = eval₂ (residueFieldMap hA) (residue V ⟨x, hx⟩) (p.map (residue A)) := by
  refine ⟨eval₂ (restrictAlgebraMap hA) ⟨x, hx⟩ p, ?_, ?_⟩
  · change V.subtype (eval₂ _ _ p) = _
    rw [hom_eval₂, aeval_def, eval₂_map]
    rfl
  · rw [hom_eval₂, eval₂_map]
    congr 1

section Algebraic

variable {K₁ : Type*} [Field K₁] [Algebra C K₁] [Algebra K₁ N] [IsScalarTower C K₁ N]
  [Algebra.IsAlgebraic C K₁]

/-- A value transcendental element over `C` is value transcendental over the algebraic extensions of
`C`. -/
theorem IsValueTranscendental.of_isAlgebraic (ht : V.IsValueTranscendental C t) :
    V.IsValueTranscendental K₁ t := by
  intro n a hn h
  have ha0 : algebraMap K₁ N a ≠ 0 := by
    rw [← V.valuation.ne_zero_iff, ← h]
    exact V.valuation.ne_zero_iff.2 (pow_ne_zero n ht.ne_zero)
  have halg : IsAlgebraic C (algebraMap K₁ N a) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := C) a).algebraMap
  obtain ⟨m, hm, c, -, hc⟩ := V.valuation.exists_pow_eq_of_isAlgebraic halg ha0
  refine ht (n * m) c (mul_ne_zero hn hm) ?_
  rw [pow_mul, map_pow, h, hc]

/-- A residue transcendental element over `C` is residue transcendental over the algebraic
extensions of `C`. -/
theorem IsResidueTranscendental.of_isAlgebraic (ht : V.IsResidueTranscendental C t) :
    V.IsResidueTranscendental K₁ t := by
  have ht1 := ht.valuation_eq_one
  have htV : t ∈ V := (V.valuation_le_one_iff t).1 ht1.le
  let W := V.comap (algebraMap K₁ N)
  let O := W.comap (algebraMap C K₁)
  have hO : V.comap (algebraMap C N) = O := by
    change _ = (V.comap _).comap _
    rw [comap_comap, ← IsScalarTower.algebraMap_eq]
  have hOV (c : O) : algebraMap C N c ∈ V := by
    have h : (c : C) ∈ V.comap (algebraMap C N) := by
      rw [hO]
      exact c.2
    exact h
  let _ : Algebra (ResidueField O) (ResidueField W) :=
    (residueFieldMap (rfl : W.comap (algebraMap C K₁) = O)).toAlgebra
  let _ : Algebra (ResidueField W) (ResidueField V) :=
    (residueFieldMap (rfl : V.comap (algebraMap K₁ N) = W)).toAlgebra
  let _ : Algebra (ResidueField O) (ResidueField V) := (residueFieldMap hO).toAlgebra
  have : IsScalarTower (ResidueField O) (ResidueField W) (ResidueField V) :=
    IsScalarTower.of_algebraMap_eq fun r =>
      (residueFieldMap_apply_residueFieldMap (rfl : W.comap (algebraMap C K₁) = O) rfl hO r).symm
  -- the residues of the algebraic extension are algebraic
  have halg : Algebra.IsAlgebraic (ResidueField O) (ResidueField W) := by
    refine ⟨fun r => ?_⟩
    obtain ⟨x, rfl⟩ := residue_surjective r
    obtain ⟨p, ⟨n, hn⟩, hp⟩ := exists_coeff_eq_one_and_aeval_eq_zero O
      (Algebra.IsAlgebraic.isAlgebraic (R := C) (x : K₁))
    obtain ⟨y, hy, hyr⟩ := exists_residue_eq_eval₂ (rfl : W.comap (algebraMap C K₁) = O) p x.2
    refine ⟨p.map (residue O), ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun q => q.coeff n) h
      simp only [coeff_map, hn, map_one, coeff_zero] at h1
      exact one_ne_zero h1
    · refine hyr.symm.trans ?_
      have hy0 : y = 0 := by
        refine Subtype.ext (hy.trans ?_)
        rw [aeval_def, eval₂_map]
        exact hp
      rw [hy0, map_zero]
  -- the residue of `t` is transcendental over the residue field of `C`
  have htrans : Transcendental (ResidueField O) (residue V ⟨t, htV⟩) := by
    rintro ⟨q, hq0, hq⟩
    obtain ⟨Q, rfl⟩ := Polynomial.map_surjective _ (residue_surjective (R := O)) q
    obtain ⟨y, hy, hyr⟩ := exists_residue_eq_eval₂ hO Q htV
    have h1 : V.valuation (aeval t (Q.map O.subtype)) = 1 := by
      refine ht _ (fun i => ?_) ?_
      · rw [coeff_map, V.valuation_le_one_iff]
        exact hOV _
      · obtain ⟨i, hi⟩ : ∃ i, residue O (Q.coeff i) ≠ 0 :=
          ⟨(Q.map (residue O)).natDegree, by
            rw [← coeff_map]
            exact leadingCoeff_ne_zero.2 hq0⟩
        refine ⟨i, ?_⟩
        rw [coeff_map]
        refine le_antisymm ((V.valuation_le_one_iff _).2 (hOV _))
          (not_lt.1 fun h => hi ?_)
        rw [residue_eq_zero_iff, valuation_lt_one_iff, ← map_one O.valuation,
          ← valuation_algebraMap_lt_iff hO, map_one, map_one]
        exact h
    have h2 : residue V y = 0 := hyr.trans hq
    rw [residue_eq_zero_iff, valuation_lt_one_iff, hy, h1] at h2
    exact lt_irrefl _ h2
  intro P hP hP1
  obtain ⟨P', hP'⟩ := (lifts_iff_coeff_lifts (f := W.subtype) P).2 fun i =>
    ⟨⟨P.coeff i, (V.valuation_le_one_iff _).1 (hP i)⟩, rfl⟩
  have hP'' : P'.map W.subtype = P := hP'
  obtain ⟨y, hy, hyr⟩ := exists_residue_eq_eval₂ (rfl : V.comap (algebraMap K₁ N) = W) P' htV
  rw [hP''] at hy
  rw [← hy]
  refine le_antisymm ((V.valuation_le_one_iff _).2 y.2) (not_lt.1 fun h => ?_)
  have h1 : IsAlgebraic (ResidueField W) (residue V ⟨t, htV⟩) := by
    refine ⟨P'.map (residue W), fun h0 => ?_, hyr.symm.trans ?_⟩
    · obtain ⟨i, hi⟩ := hP1
      have h2 := congrArg (fun q => q.coeff i) h0
      simp only [coeff_map, coeff_zero] at h2
      rw [residue_eq_zero_iff, valuation_lt_one_iff, ← map_one W.valuation,
        ← valuation_algebraMap_lt_iff (rfl : V.comap (algebraMap K₁ N) = W), map_one, map_one] at h2
      rw [← hP'', coeff_map] at hi
      exact h2.ne hi
    · rwa [residue_eq_zero_iff, valuation_lt_one_iff]
  exact htrans (h1.restrictScalars (ResidueField O))

end Algebraic

end ValuationSubring

namespace P0086.Tame

variable {C K₁ N ι : Type*} [Field C] [Field K₁] [Field N] [Algebra C N] [Algebra C K₁]
  [Algebra K₁ N] [IsScalarTower C K₁ N] [Fintype ι] {V : ValuationSubring N} {t : N}

/-- **Orthogonality over `C(t)`.** Let `t` have the Gauss property over `K₁`. A family of elements
of `K₁` that is orthogonal over `C` is orthogonal over `C(t)`. -/
theorem IsOrthogonal.adjoin_of_isGauss (ht : V.IsGauss K₁ t) {c : ι → K₁}
    (hc : IsOrthogonal (V.valuation.comap (algebraMap C N)) V.valuation
      fun i => algebraMap K₁ N (c i)) :
    IsOrthogonal (V.valuation.comap (algebraMap C⟮t⟯ N)) V.valuation
      fun i => algebraMap K₁ N (c i) := by
  classical
  refine ⟨hc.1, fun g i => ?_⟩
  -- a common denominator
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Algebra.adjoin C {t})) g
  have hb0 : ((b : Algebra.adjoin C {t}) : N) ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero b.2 (Subtype.ext h)
  choose a ha using hb
  have hP (i : ι) : ∃ P : C[X], aeval t P = ((b : Algebra.adjoin C {t}) : N) * (g i : N) := by
    have h1 : (a i : N) ∈ (aeval (R := C) t).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact (a i).2
    obtain ⟨P, hP⟩ := h1
    refine ⟨P, Eq.trans hP ?_⟩
    exact congrArg (algebraMap C⟮t⟯ N) (ha i)
  choose P hP using hP
  let R : K₁[X] := ∑ j, Polynomial.C (c j) * (P j).map (algebraMap C K₁)
  have hR : aeval t R = ∑ j, aeval t (P j) * algebraMap K₁ N (c j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, aeval_C, aeval_map_algebraMap, mul_comm]
  have hcoeff (n : ℕ) : algebraMap K₁ N (R.coeff n) =
      ∑ j, (P j).coeff n • algebraMap K₁ N (c j) := by
    rw [show R.coeff n = ∑ j, c j * algebraMap C K₁ ((P j).coeff n) by
      simp [R], map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def, mul_comm]
  have key : V.valuation (aeval t (P i) * algebraMap K₁ N (c i)) ≤ V.valuation (aeval t R) := by
    rw [aeval_eq_sum_range, Finset.sum_mul]
    refine V.valuation.map_sum_le fun n _ => ?_
    refine le_trans ?_ (ht R n)
    rw [Algebra.smul_def, hcoeff, map_mul, map_mul, map_pow, mul_right_comm]
    exact mul_le_mul_left (hc.2 (fun j => (P j).coeff n) i) _
  rw [hR] at key
  -- divide by the common denominator
  have h1 (j : ι) : aeval t (P j) * algebraMap K₁ N (c j) =
      ((b : Algebra.adjoin C {t}) : N) * (g j • algebraMap K₁ N (c j)) := by
    rw [hP, Algebra.smul_def, mul_assoc]
    rfl
  rw [Finset.sum_congr rfl fun j _ => h1 j, h1 i, ← Finset.mul_sum, map_mul, map_mul] at key
  have h2 := le_of_mul_le_mul_left key (pos_iff_ne_zero.2 (V.valuation.ne_zero_iff.2 hb0))
  rwa [Algebra.smul_def, map_mul] at h2

/-- **Towers.** If `c` is a family in `K₁` that is orthogonal over `C`, and `z` is a family that is
orthogonal over `K₁`, then the products are orthogonal over `C`. -/
theorem IsOrthogonal.mul_tower {κ Γ₀ : Type*} [Fintype κ] [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation N Γ₀} {c : ι → K₁} {z : κ → N}
    (hc : IsOrthogonal (v.comap (algebraMap C N)) v fun i => algebraMap K₁ N (c i))
    (hz : IsOrthogonal (v.comap (algebraMap K₁ N)) v z) :
    IsOrthogonal (v.comap (algebraMap C N)) v
      fun p : ι × κ => algebraMap K₁ N (c p.1) * z p.2 := by
  refine ⟨fun p => mul_ne_zero (hc.1 _) (hz.1 _), fun g p => ?_⟩
  have h1 : ∑ p : ι × κ, g p • (algebraMap K₁ N (c p.1) * z p.2) =
      ∑ j, (∑ i, algebraMap C K₁ (g (i, j)) * c i) • z j := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def, mul_assoc]
  rw [h1]
  refine le_trans ?_ (hz.2 _ p.2)
  have h2 := hc.2 (fun i => g (i, p.2)) p.1
  rw [map_mul, ← mul_assoc]
  refine mul_le_mul_left (h2.trans_eq ?_) _
  rw [Valuation.comap_apply, map_sum (algebraMap K₁ N)]
  refine congrArg v (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]

end P0086.Tame
