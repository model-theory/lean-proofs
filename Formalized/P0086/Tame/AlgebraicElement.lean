module

public import Formalized.P0086.Tame.Defect
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.RingTheory.Henselian.IntegrallyClosed
import TauCeti.RingTheory.Valuation.AlgebraicExtension

/-!
# P0086: values and residues of algebraic elements

Let `L` be a field with a valuation, let `K` be a subfield, and let `x` be an element of `L` that is
algebraic over `K`. A power of the value of `x` is the value of an element of `K`
(`Valuation.exists_pow_eq_of_isAlgebraic`). If the residues of the elements of `K` come from an
algebraically closed subfield `C`, then the residue of `x` comes from `C`, too
(`ValuationSubring.exists_valuation_sub_lt_one_of_isAlgebraic`).
-/

@[expose] public section

open IsLocalRing Polynomial

/-- If a finite sum is zero, then two of its nonzero terms have the same value. -/
theorem Valuation.exists_ne_of_sum_eq_zero {R Γ₀ ι : Type*} [Ring R]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) {s : Finset ι} {f : ι → R}
    (h : ∑ i ∈ s, f i = 0) {i₀ : ι} (hi₀ : i₀ ∈ s) (h0 : v (f i₀) ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (f i) = v (f j) ∧ v (f i) ≠ 0 := by
  classical
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => v (f i)) ⟨i₀, hi₀⟩
  have hi0 : v (f i) ≠ 0 := fun h1 => h0 (le_antisymm (h1 ▸ hmax i₀ hi₀) zero_le)
  by_contra! hne
  have h1 := v.map_sum_eq_of_lt hi (f := f) fun j hj => by
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
    refine lt_of_le_of_ne (hmax j hj.1) fun h2 => ?_
    exact hi0 (hne i hi j hj.1 (Ne.symm hj.2) h2.symm)
  rw [h, map_zero] at h1
  exact hi0 h1.symm

/-- **Values of algebraic elements.** A power of the value of a nonzero element that is algebraic
over `K` is the value of an element of `K`. -/
theorem Valuation.exists_pow_eq_of_isAlgebraic {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) {x : L} (hx : IsAlgebraic K x)
    (hx0 : x ≠ 0) : ∃ n : ℕ, n ≠ 0 ∧ ∃ a : K, a ≠ 0 ∧ v x ^ n = v (algebraMap K L a) := by
  obtain ⟨p, hp0, hp⟩ := hx
  have hvx : v x ≠ 0 := v.ne_zero_iff.2 hx0
  rw [aeval_eq_sum_range] at hp
  have h0 : v (p.coeff p.natDegree • x ^ p.natDegree) ≠ 0 := by
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_ne_zero (v.ne_zero_iff.2 ?_) (pow_ne_zero _ hvx)
    rw [Ne, map_eq_zero, coeff_natDegree, leadingCoeff_eq_zero]
    exact hp0
  -- two terms have the same value
  obtain ⟨i, -, j, -, hij, h1, h2⟩ := v.exists_ne_of_sum_eq_zero hp
    (Finset.mem_range.2 p.natDegree.lt_succ_self) h0
  have key : ∀ i j : ℕ, i < j → v (p.coeff i • x ^ i) = v (p.coeff j • x ^ j) →
      v (p.coeff i • x ^ i) ≠ 0 → ∃ n : ℕ, n ≠ 0 ∧ ∃ a : K, a ≠ 0 ∧
        v x ^ n = v (algebraMap K L a) := by
    intro i j hij h1 h2
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, map_pow] at h1
    rw [Algebra.smul_def, map_mul] at h2
    have hi : v (algebraMap K L (p.coeff i)) ≠ 0 := left_ne_zero_of_mul h2
    have hj : v (algebraMap K L (p.coeff j)) ≠ 0 := by
      intro h3
      rw [h3, zero_mul] at h1
      exact mul_ne_zero hi (pow_ne_zero _ hvx) h1
    refine ⟨j - i, (Nat.sub_pos_of_lt hij).ne', p.coeff i / p.coeff j, ?_, ?_⟩
    · refine div_ne_zero ?_ ?_
      · intro h3
        rw [h3, map_zero, map_zero] at hi
        exact hi rfl
      · intro h3
        rw [h3, map_zero, map_zero] at hj
        exact hj rfl
    · rw [map_div₀, map_div₀, eq_div_iff hj]
      refine mul_right_cancel₀ (pow_ne_zero i hvx) ?_
      rw [h1, mul_assoc, mul_comm (v (algebraMap K L (p.coeff j))), ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hij.le, mul_comm]
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h h1 h2
  · exact key j i h h1.symm (h1 ▸ h2)

namespace ValuationSubring

/-- **Residues of algebraic elements.** Let `C` be an algebraically closed field in `L` such that
every integral element of `K` has the residue of an element of `C`. Then the same holds for every
integral element of `L` that is algebraic over `K`. -/
theorem exists_valuation_sub_lt_one_of_isAlgebraic {C K L : Type*} [Field C] [IsAlgClosed C]
    [Field K] [Field L] [Algebra K L] (j : C →+* L) (W : ValuationSubring L)
    (h : ∀ a : K, algebraMap K L a ∈ W → ∃ c : C, W.valuation (algebraMap K L a - j c) < 1)
    {x : L} (hx : IsAlgebraic K x) (hxW : x ∈ W) : ∃ c : C, W.valuation (x - j c) < 1 := by
  obtain ⟨p, ⟨n, hn⟩, hp⟩ := exists_coeff_eq_one_and_aeval_eq_zero
    (W.comap (algebraMap K L)) hx
  let _ : Algebra C L := j.toAlgebra
  let O := W.comap (algebraMap C L)
  have hO : IsAlgClosed (ResidueField O) := TauCeti.ValuationRing.isAlgClosed_residueField O C
  let ψ : ResidueField O →+* ResidueField W := residueFieldMap rfl
  let φ : W.comap (algebraMap K L) →+* ResidueField W :=
    (residue W).comp (restrictAlgebraMap rfl)
  -- the reduction of `p` has coefficients in the residue field of `C`
  have hlift (i : ℕ) : (p.map φ).coeff i ∈ Set.range ψ := by
    rw [coeff_map]
    obtain ⟨c, hc⟩ := h (p.coeff i) (p.coeff i).2
    have hcW : j c ∈ W := by
      have h1 := W.toSubring.sub_mem (show algebraMap K L (p.coeff i) ∈ W from (p.coeff i).2)
        ((W.valuation_le_one_iff _).1 hc.le)
      rwa [sub_sub_cancel] at h1
    refine ⟨residue O ⟨c, hcW⟩, ?_⟩
    rw [residueFieldMap_residue]
    refine ((residue_eq_residue_iff _ _).2 ?_).symm
    exact hc
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_coeff_lifts (f := ψ) (p.map φ)).2 hlift
  have hq0 : q ≠ 0 := by
    rintro rfl
    have h1 := congrArg (fun r => r.coeff n) hq
    simp only [coe_mapRingHom, Polynomial.map_zero, coeff_zero, coeff_map, hn, map_one] at h1
    exact zero_ne_one h1
  -- so the residue of `x` is algebraic over the residue field of `C`
  let _ : Algebra (ResidueField O) (ResidueField W) := ψ.toAlgebra
  have halg : IsAlgebraic (ResidueField O) (residue W ⟨x, hxW⟩) := by
    refine ⟨q, hq0, ?_⟩
    have h1 : aeval (residue W ⟨x, hxW⟩) q = (q.map ψ).eval (residue W ⟨x, hxW⟩) := by
      rw [eval_map]
      rfl
    have h2 : eval₂ (restrictAlgebraMap (B := W) (A := W.comap (algebraMap K L)) rfl)
        (⟨x, hxW⟩ : W) p = 0 := by
      refine Subtype.ext ?_
      change W.subtype (eval₂ _ _ p) = 0
      rw [hom_eval₂]
      exact hp
    rw [h1, show q.map ψ = p.map φ from hq, eval_map, ← hom_eval₂, h2, map_zero]
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible (ResidueField O)
    (minpoly.irreducible halg.isIntegral)
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one _ _ hdeg
  obtain ⟨c, rfl⟩ := residue_surjective r
  refine ⟨c, ?_⟩
  have h1 : residueFieldMap rfl (residue O c) = residue W ⟨x, hxW⟩ := hr
  rw [residueFieldMap_residue] at h1
  exact (residue_eq_residue_iff _ _).1 h1.symm

end ValuationSubring
