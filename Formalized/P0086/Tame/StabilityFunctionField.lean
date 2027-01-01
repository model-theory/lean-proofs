module

public import Formalized.P0086.Tame.StabilityClosed
public import Formalized.P0086.Tame.Refinement

/-!
# P0086: the stability theorem over an algebraically closed field

Let `C` be an algebraically closed field, let `N` be a finite normal extension of `C(t)`, and let
`v` be a valuation on `N`. We assume that `t` is value transcendental or residue transcendental over
`C`. Then the degree `[N : C(t)]` is at most the sum of the numbers `e * f` for all conjugates of
`v` (`ValuationSubring.finrank_le_sum_localDegree`). This is the generalized stability theorem for
extensions of transcendence degree `1` of an algebraically closed field.

If `t` is residue transcendental, we choose a valuation of the residue field that is trivial on the
residue field of `C` and such that the residue of `t` is not a unit. The composite valuation is
finer than `v`, and `t` is value transcendental for it.
-/

@[expose] public section

open IsLocalRing Module Polynomial IntermediateField

namespace ValuationSubring

variable {C N : Type*} [Field C] [Field N] [Algebra C N] (V : ValuationSubring N) (t : N)

variable (C) in
/-- **Residue transcendental elements.** If the coefficients of a polynomial over `C` are integral
and one of them is a unit, then the value of the polynomial at `t` is a unit. -/
def IsResidueTranscendental : Prop :=
  ∀ P : C[X], (∀ i, V.valuation (algebraMap C N (P.coeff i)) ≤ 1) →
    (∃ i, V.valuation (algebraMap C N (P.coeff i)) = 1) → V.valuation (aeval t P) = 1

variable {V t}

theorem IsResidueTranscendental.valuation_eq_one (ht : V.IsResidueTranscendental C t) :
    V.valuation t = 1 := by
  have h1 := ht X (fun i => ?_) ⟨1, by simp⟩
  · rwa [aeval_X] at h1
  · rw [coeff_X]
    split_ifs <;> simp

/-- **A refinement for which `t` is value transcendental.** -/
theorem IsResidueTranscendental.exists_isValueTranscendental (ht : V.IsResidueTranscendental C t) :
    ∃ V' : ValuationSubring N, V' ≤ V ∧ V'.IsValueTranscendental C t := by
  have ht1 := ht.valuation_eq_one
  have htV : t ∈ V := (V.valuation_le_one_iff t).1 ht1.le
  let O := V.comap (algebraMap C N)
  let ι : O →+* V := restrictAlgebraMap rfl
  let ψ : O[X] →+* ResidueField V := (residue V).comp (eval₂RingHom ι ⟨t, htV⟩)
  let χ : O[X] →+* ResidueField O := (residue O).comp (evalRingHom 0)
  have hψ (P : O[X]) : ((eval₂RingHom ι ⟨t, htV⟩ P : V) : N) = aeval t (P.map O.subtype) := by
    change V.subtype (eval₂ ι ⟨t, htV⟩ P) = _
    rw [hom_eval₂, aeval_def, eval₂_map]
    rfl
  have hker : RingHom.ker ψ ≤ RingHom.ker χ := by
    intro P hP
    by_contra h0
    have h1 : V.valuation (aeval t (P.map O.subtype)) = 1 := by
      refine ht _ (fun i => ?_) ⟨0, ?_⟩
      · rw [coeff_map]
        exact (V.valuation_le_one_iff _).2 (P.coeff i).2
      · rw [coeff_map]
        refine le_antisymm ((V.valuation_le_one_iff _).2 (P.coeff 0).2) (not_lt.1 fun h => h0 ?_)
        rw [RingHom.mem_ker]
        change residue O (P.eval 0) = 0
        rw [← coeff_zero_eq_eval_zero, residue_eq_zero_iff, valuation_lt_one_iff,
          ← map_one O.valuation, ← valuation_algebraMap_lt_iff (rfl : V.comap _ = O), map_one,
          map_one]
        exact h
    have h2 : residue V (eval₂RingHom ι ⟨t, htV⟩ P) = 0 := hP
    rw [residue_eq_zero_iff, valuation_lt_one_iff, hψ, h1] at h2
    exact lt_irrefl _ h2
  obtain ⟨U, hU, hUn⟩ := ψ.exists_valuationSubring_mem_and_image_subset_nonunits
    (RingHom.ker_ne_top χ) hker
  refine ⟨V.comapResidue U, V.comapResidue_le U, fun n c hn h => ?_⟩
  have htn : t ^ n ≠ 0 := pow_ne_zero n (V.valuation.ne_zero_iff.1 (ht1 ▸ one_ne_zero))
  have hc0 : algebraMap C N c ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_eq_zero] at h
    exact htn h
  -- `c / t ^ n` is a unit of the refinement
  have h1 : algebraMap C N c / t ^ n ∈ V.comapResidue U := by
    rw [← valuation_le_one_iff, map_div₀, ← h, div_self]
    exact (Valuation.ne_zero_iff _).2 htn
  have h2 : t ^ n / algebraMap C N c ∈ V.comapResidue U := by
    rw [← valuation_le_one_iff, map_div₀, ← h, div_self]
    exact (Valuation.ne_zero_iff _).2 htn
  obtain ⟨h1V, h1U⟩ := V.mem_comapResidue_iff.1 h1
  have hcinv : c⁻¹ ∈ O := by
    change algebraMap C N c⁻¹ ∈ V
    have h3 := V.comapResidue_le U h2
    rw [← V.valuation_le_one_iff, map_div₀, map_pow, ht1, one_pow, one_div, ← map_inv₀,
      ← map_inv₀] at h3
    exact (V.valuation_le_one_iff _).1 h3
  have h3 : residue V (ι ⟨c⁻¹, hcinv⟩) ∈ U := by
    have h4 := hU (Polynomial.C ⟨c⁻¹, hcinv⟩)
    simpa [ψ] using h4
  have h4 : residue V ⟨t, htV⟩ ∈ U.nonunits := by
    have h5 := hUn X (by simp [χ, RingHom.mem_ker])
    simpa [ψ] using h5
  have h5 : residue V ⟨_, h1V⟩ * residue V (ι ⟨c⁻¹, hcinv⟩) * residue V ⟨t, htV⟩ ^ n = 1 := by
    rw [← map_mul, ← map_pow, ← map_mul, ← map_one (residue V)]
    refine congrArg _ (Subtype.ext ?_)
    change algebraMap C N c / t ^ n * algebraMap C N c⁻¹ * t ^ n = 1
    rw [map_inv₀]
    field_simp
  have h6 := congrArg U.valuation h5
  rw [map_mul, map_mul, map_pow, map_one] at h6
  have h7 : U.valuation (residue V ⟨t, htV⟩) ^ n < 1 :=
    pow_lt_one₀ zero_le (U.mem_nonunits_iff.1 h4) hn
  refine absurd h6 (ne_of_lt ?_)
  refine (mul_le_of_le_one_left zero_le ?_).trans_lt h7
  exact (mul_le_of_le_one_left zero_le ((U.valuation_le_one_iff _).2 h1U)).trans
    ((U.valuation_le_one_iff _).2 h3)

section Conjugates

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

open scoped Classical in
/-- The finite set of the conjugates of a valuation ring. -/
noncomputable def conjugates (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (V : ValuationSubring L) : Finset (ValuationSubring L) :=
  (Finset.univ : Finset (L ≃ₐ[F] L)).image fun σ : L ≃ₐ[F] L => V.comap (σ : L →+* L)

theorem mem_conjugates_iff {V W : ValuationSubring L} :
    W ∈ V.conjugates F ↔ ∃ σ : L ≃ₐ[F] L, V.comap (σ : L →+* L) = W := by
  classical
  simp [conjugates]

theorem comap_algebraMap_of_mem_conjugates {V W : ValuationSubring L} (hW : W ∈ V.conjugates F) :
    W.comap (algebraMap F L) = V.comap (algebraMap F L) := by
  obtain ⟨σ, rfl⟩ := mem_conjugates_iff.1 hW
  rw [comap_comap]
  congr 1
  exact RingHom.ext fun x => σ.commutes x

/-- Automorphisms that give the same valuation ring give the same valuation. -/
theorem valuation_apply_eq_of_comap_eq {V : ValuationSubring L} {σ τ : L ≃ₐ[F] L}
    (h : V.comap (σ : L →+* L) = V.comap (τ : L →+* L)) (x : L) :
    V.valuation (σ x) = V.valuation (τ x) := by
  have h1 : V.comap ((σ * τ⁻¹ : L ≃ₐ[F] L) : L →+* L) = V := by
    ext y
    have h2 : τ⁻¹ y ∈ V.comap (σ : L →+* L) ↔ τ⁻¹ y ∈ V.comap (τ : L →+* L) := by rw [h]
    rw [mem_comap, mem_comap] at h2
    refine h2.trans ?_
    change τ (τ.symm y) ∈ V ↔ y ∈ V
    rw [AlgEquiv.apply_symm_apply]
  have h2 := valuation_algEquiv_eq_of_comap_eq h1 (τ x)
  rw [← h2]
  change _ = V.valuation (σ (τ.symm (τ x)))
  rw [AlgEquiv.symm_apply_apply]

theorem one_le_residueDegreeOver (V : ValuationSubring L) : 1 ≤ V.residueDegreeOver F := by
  rw [residueDegreeOver_def]
  have : FiniteDimensional (ResidueField (V.comap (algebraMap F L))) (ResidueField V) :=
    finiteDimensional_residueField _ _
  exact finrank_pos

end Conjugates

/-- A power of the value of `y` whose exponent is the ramification index is a value of the ground
field. -/
theorem exists_valuation_pow_ramificationIndexOver_eq {F L : Type*} [Field F] [Field L]
    [Algebra F L] (V : ValuationSubring L) {y : L} (hy : y ≠ 0) :
    ∃ x : F, x ≠ 0 ∧
      V.valuation y ^ V.ramificationIndexOver F = V.valuation (algebraMap F L x) := by
  have h1 := Subgroup.pow_index_mem (V.valueGroupSubgroup F)
    (Units.mk0 (V.valuation y) (V.valuation.ne_zero_iff.2 hy))
  obtain ⟨x, hx, h⟩ := V.mem_valueGroupSubgroup_iff.1 h1
  exact ⟨x, hx, by rw [h, ramificationIndexOver_def]; rfl⟩

private theorem finrank_le_sum_localDegree_aux [IsAlgClosed C] [FiniteDimensional C⟮t⟯ N]
    [Normal C⟮t⟯ N] (ht : V.IsValueTranscendental C t) :
    finrank C⟮t⟯ N ≤ ∑ W ∈ V.conjugates C⟮t⟯, W.localDegree C⟮t⟯ := by
  classical
  have he : V.ramificationIndexOver C⟮t⟯ ≠ 0 := by
    rw [ramificationIndexOver_def]
    exact (finiteIndex_valueGroupSubgroup V).index_ne_zero
  -- representatives of the conjugates
  choose! f hf using fun W (hW : W ∈ V.conjugates C⟮t⟯) => mem_conjugates_iff.1 hW
  have h1 := finrank_le_card_mul_of_isValueTranscendental ht he (fun y hy => by
    obtain ⟨x, hx, h⟩ := V.exists_valuation_pow_ramificationIndexOver_eq (F := C⟮t⟯) hy
    rw [h]
    exact ht.exists_hasExponent x.2 fun h0 => hx (Subtype.ext h0))
    (J := (V.conjugates C⟮t⟯).image f) (fun σ => by
      have h2 : V.comap (σ : N →+* N) ∈ V.conjugates C⟮t⟯ := mem_conjugates_iff.2 ⟨σ, rfl⟩
      exact ⟨_, Finset.mem_image_of_mem f h2, valuation_apply_eq_of_comap_eq (hf _ h2).symm⟩)
  refine h1.trans ((Nat.mul_le_mul_right _ Finset.card_image_le).trans ?_)
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun W hW => ?_
  obtain ⟨σ, rfl⟩ := mem_conjugates_iff.1 hW
  rw [localDegree, ramificationIndexOver_comap_algEquiv]
  exact Nat.le_mul_of_pos_right _ (one_le_residueDegreeOver _)

/-- **The generalized stability theorem over an algebraically closed field, for one transcendental
element.** -/
theorem finrank_le_sum_localDegree [IsAlgClosed C] [FiniteDimensional C⟮t⟯ N] [Normal C⟮t⟯ N]
    (ht : V.IsValueTranscendental C t ∨ V.IsResidueTranscendental C t) :
    finrank C⟮t⟯ N ≤ ∑ W ∈ V.conjugates C⟮t⟯, W.localDegree C⟮t⟯ := by
  classical
  rcases ht with ht | ht
  · exact finrank_le_sum_localDegree_aux ht
  obtain ⟨V', hV', ht'⟩ := ht.exists_isValueTranscendental
  refine (finrank_le_sum_localDegree_aux ht').trans ?_
  -- every conjugate of the refinement lies in a conjugate of `V`
  choose! f hf using fun W (hW : W ∈ V'.conjugates C⟮t⟯) => mem_conjugates_iff.1 hW
  let c (W : ValuationSubring N) : ValuationSubring N := V.comap (f W : N →+* N)
  refine (sum_le_sum_image_of_le (c := c) (fun W hW x hx => ?_) fun W hW W' hW' => ?_).trans
    (Finset.sum_le_sum_of_subset ?_)
  · rw [← hf W hW] at hx
    exact hV' hx
  · rw [comap_algebraMap_of_mem_conjugates hW, comap_algebraMap_of_mem_conjugates hW']
  · intro W hW
    obtain ⟨W', -, rfl⟩ := Finset.mem_image.1 hW
    exact mem_conjugates_iff.2 ⟨_, rfl⟩

end ValuationSubring
