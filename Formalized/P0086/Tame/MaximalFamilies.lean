module

public import Formalized.P0086.Tame.ResidueBasis
public import Formalized.P0086.Tame.ValueBasis

/-!
# P0086: maximal independent families

Let `(A, V)` be a valued field, and let `C` be a field that is embedded in `A`. We choose maximal
families of elements of `A` whose values are independent modulo the values of `C`
(`P0086.Tame.exists_maximal_isValueIndependent`), and of elements whose residues are independent
over the residue field of `C` (`P0086.Tame.exists_maximal_isResidueIndependent`).
-/

@[expose] public section

open IntermediateField IsLocalRing Module ValuationSubring

universe u

namespace P0086.Tame

/-! ### Values -/

section Value

variable {C A : Type*} [Field C] [Field A] {V : ValuationSubring A} {i : C →+* A}

/-- A family whose classes are linearly independent has independent values. -/
theorem isValueIndependent_of_linearIndependent {κ : Type*} {t : κ → Aˣ}
    (ht : LinearIndependent ℤ fun k => valueClass V i (Additive.ofMul (t k))) :
    IsValueIndependent V i fun k => (t k : A) := by
  classical
  refine ⟨fun k => (t k).ne_zero, fun T j hj n m c hn hc h => ?_⟩
  have h1 : valueClass V i (Additive.ofMul (t j ^ n)) =
      ∑ k ∈ T, m k • valueClass V i (Additive.ofMul (t k)) :=
    valueClass_eq_sum_iff.2 ⟨c, hc, by rwa [Units.val_zpow_eq_zpow_val]⟩
  rw [ofMul_zpow, map_zsmul (valueClass V i)] at h1
  have h2 := linearIndependent_iff'.1 ht (insert j T) (fun k => if k = j then n else -m k) (by
    rw [Finset.sum_insert hj, ite_eq_left rfl, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [ite_eq_right (ne_of_mem_of_not_mem hk hj), neg_smul, add_neg_cancel]) j
      (Finset.mem_insert_self j T)
  rw [ite_eq_left rfl] at h2
  exact hn h2

/-- **A maximal family with independent values.** -/
theorem exists_maximal_isValueIndependent {C A : Type u} [Field C] [Field A]
    (V : ValuationSubring A) (i : C →+* A) :
    ∃ (κ : Type u) (s : κ → A), IsValueIndependent V i s ∧ ∀ y : A, y ≠ 0 → ∃ n : ℕ, n ≠ 0 ∧
      ∃ c : C, c ≠ 0 ∧ ∃ (T : Finset κ) (m : κ → ℤ),
        V.valuation (y ^ n) = V.valuation (i c * ∏ k ∈ T, s k ^ m k) := by
  let v (y : Aˣ) : ValueQuotient V i := valueClass V i (Additive.ofMul y)
  obtain ⟨S, hS, hmax⟩ := exists_maximal_linearIndepOn ℤ v
  refine ⟨S, fun x => ((x : Aˣ) : A), isValueIndependent_of_linearIndependent hS, fun y hy => ?_⟩
  -- a multiple of the class of `y` lies in the span
  have h1 : ∃ a : ℤ, a ≠ 0 ∧ a • v (Units.mk0 y hy) ∈
      Submodule.span ℤ (Set.range fun x : S => v x) := by
    by_cases h : Units.mk0 y hy ∈ S
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨⟨_, h⟩, rfl⟩⟩
    · obtain ⟨a, ha, h2⟩ := hmax _ h
      exact ⟨a, ha, by rwa [Set.image_eq_range] at h2⟩
  obtain ⟨a, ha, h2⟩ := h1
  have h3 : (a.natAbs : ℤ) • v (Units.mk0 y hy) ∈
      Submodule.span ℤ (Set.range fun x : S => v x) := by
    rcases Int.natAbs_eq a with h | h
    · rwa [← h]
    · rw [show (a.natAbs : ℤ) = -a by omega, neg_smul]
      exact neg_mem h2
  obtain ⟨m, hm⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h3
  refine ⟨a.natAbs, Int.natAbs_ne_zero.2 ha, ?_⟩
  have h4 : valueClass V i (Additive.ofMul (Units.mk0 y hy ^ a.natAbs)) =
      ∑ k ∈ m.support, m k • valueClass V i (Additive.ofMul (k : Aˣ)) := by
    rw [ofMul_pow, map_nsmul (valueClass V i), ← natCast_zsmul]
    exact hm.symm
  obtain ⟨c, hc, h5⟩ := valueClass_eq_sum_iff.1 h4
  rw [Units.val_pow_eq_pow_val] at h5
  exact ⟨c, hc, m.support, m, h5⟩

end Value

/-! ### Residues -/

/-- **A maximal family with independent residues.** -/
theorem exists_maximal_isResidueIndependent {C A : Type u} [Field C] [Field A] [Algebra C A]
    (V : ValuationSubring A) :
    ∃ (κ : Type u) (u : κ → A), IsResidueIndependent V (algebraMap C A) u ∧
      ∀ x : ResidueField V,
        IsAlgebraic (residueClosure V (Set.range (algebraMap C A) ∪ Set.range u)) x := by
  obtain ⟨V₀, hV₀⟩ : ∃ V₀, V.comap (algebraMap C A) = V₀ := ⟨_, rfl⟩
  let _ : Algebra (ResidueField V₀) (ResidueField V) := (residueFieldMap hV₀).toAlgebra
  -- the residues of the elements of `C`
  have hC (E : IntermediateField (ResidueField V₀) (ResidueField V)) (y : V)
      (hy : (y : A) ∈ Set.range (algebraMap C A)) : residue V y ∈ E := by
    obtain ⟨c, hc⟩ := hy
    have hcV : c ∈ V₀ := by
      rw [← hV₀, ValuationSubring.mem_comap, hc]
      exact y.2
    have h1 : residue V y =
        algebraMap (ResidueField V₀) (ResidueField V) (residue V₀ ⟨c, hcV⟩) := by
      refine Eq.trans ?_ (residueFieldMap_residue hV₀ ⟨c, hcV⟩).symm
      exact congrArg _ (Subtype.ext hc.symm)
    rw [h1]
    exact E.algebraMap_mem _
  have hC' (S : Set A) (hS : Set.range (algebraMap C A) ⊆ S) (c : ResidueField V₀) :
      algebraMap (ResidueField V₀) (ResidueField V) c ∈ residueClosure V S := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    have h1 : algebraMap (ResidueField V₀) (ResidueField V) (residue V₀ c) =
        residue V (restrictAlgebraMap hV₀ c) := residueFieldMap_residue hV₀ c
    rw [h1]
    exact residue_mem_residueClosure (hS ⟨c, rfl⟩)
  obtain ⟨κ, x, hx⟩ := exists_isTranscendenceBasis' (ResidueField V₀) (ResidueField V)
  choose z hz using fun k => residue_surjective (x k)
  refine ⟨κ, fun k => z k, ⟨fun k => (z k).2, fun T j hj => ?_⟩, fun ρ => ?_⟩
  · let E := adjoin (ResidueField V₀) (x '' (T : Set κ))
    have h1 : Transcendental E (residue V (z j)) := by
      rw [hz j]
      exact transcendental_adjoin_iff.2 (hx.1.transcendental_adjoin (i := j) (s := T) hj)
    refine fun h2 => h1 (isAlgebraic_mono (N' := E.toSubfield) ?_ h2)
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨y, hy | ⟨k, hk, hy⟩, rfl⟩
    · exact hC E y hy
    · have h1 : y = z k := Subtype.ext hy.symm
      rw [h1, hz k]
      exact subset_adjoin _ _ ⟨k, hk, rfl⟩
  · have h1 := hx.isAlgebraic.isAlgebraic ρ
    have h2 : Algebra.adjoin (ResidueField V₀) (Set.range x) ≤
        ((residueClosure V (Set.range (algebraMap C A) ∪ Set.range fun k => (z k : A)))
          |>.toIntermediateField (hC' _ Set.subset_union_left)).toSubalgebra := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨k, rfl⟩
      rw [← hz k]
      exact residue_mem_residueClosure (Or.inr ⟨k, rfl⟩)
    exact h1.tower_top_of_subalgebra_le h2

end P0086.Tame
