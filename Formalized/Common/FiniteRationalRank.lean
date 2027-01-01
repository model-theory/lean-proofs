module

public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.RingTheory.Valuation.Abhyankar

/-!
# Abhyankar's inequality for the value group

Let `V` be a valuation ring of the field `A`, let `N` be a subfield of `A`, and let `T` be a finite
subset of `A`. By Abhyankar's inequality, the quotient of the value group of `N(T)` by the value
group of `N` is an abelian group of finite rational rank. We state this fact in terms of elements.

* `ValuationSubring.card_le_ncard_of_forall_eq_zero`: if the values of finitely many elements of
  `N(T)` are independent modulo the value group of `N`, then the number of these elements is at most
  the number of elements of `T`. This follows from the version of the inequality in the library
  TauCeti, which says that such elements are algebraically independent over `N`.
* `ValuationSubring.exists_finset_forall_valuation_pow_eq`: there is a finite set `H` of nonzero
  elements of `N(T)` such that every nonzero element of `N(T)` has a power whose value is the
  product of the value of an element of `N` and of powers of the values of the elements of `H`. For
  `H` we take a maximal set of elements whose values are independent modulo the value group of `N`.
-/

@[expose] public section

namespace ValuationSubring

variable {A : Type*} [Field A] (V : ValuationSubring A) (N : Subfield A) {T : Set A}

/-- **Abhyankar's inequality.** Let `H` be a finite set of elements of `N(T)` whose values are
independent modulo the value group of `N`. This means that a product of powers of the elements of
`H` has the value of an element of `N` only if all exponents are zero. Then `H` has at most as many
elements as `T`. -/
theorem card_le_ncard_of_forall_eq_zero (hT : T.Finite) {H : Finset A}
    (hHT : ∀ h ∈ H, h ∈ Subfield.closure ((N : Set A) ∪ T))
    (hH : ∀ (n : A → ℤ), ∀ c ∈ N, ∏ h ∈ H, V.valuation h ^ n h = V.valuation c →
      ∀ h ∈ H, n h = 0) : H.card ≤ T.ncard := by
  classical
  -- the elements of `H` are algebraically independent over `N`
  let v : Valuation N V.ValueGroup := V.valuation.comap (algebraMap N A)
  have : v.HasExtension V.valuation := ⟨Valuation.IsEquiv.refl⟩
  have hind : AlgebraicIndependent N (fun h : H => (h : A)) := by
    refine (Valuation.HasExtension.algebraicIndependent_sumElim v V.valuation
      (x := fun h : H => (h : A)) (fun n hn a ha => hn ?_) (κ := Empty) (y := Empty.elim)
      algebraicIndependent_empty_type).comp Sum.inl Sum.inl_injective
    let n' : A → ℤ := fun h => if hh : h ∈ H then n ⟨h, hh⟩ else 0
    have hn' (h : H) : n' h = n h := dite_eq_left h.2
    have h1 : ∏ h ∈ H, V.valuation h ^ n' h = V.valuation (a : A) := by
      rw [← Finset.prod_coe_sort]
      simp only [hn', ← map_zpow₀, ← map_prod]
      rwa [Finsupp.prod_fintype _ _ fun h => zpow_zero _] at ha
    ext h
    rw [← hn', hH n' a a.2 h1 h h.2, zero_apply]
  -- and they are algebraic over `N(T)`
  let 𝓜 := AlgebraicIndependent.matroid N A
  have hcl : (H : Set A) ⊆ 𝓜.closure T := fun h hh => by
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
      ← IntermediateField.isAlgebraic_adjoin_iff]
    have h1 : h ∈ IntermediateField.adjoin N T := by
      have h2 : Set.range (algebraMap N A) = N := Subtype.range_coe
      rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield, h2]
      exact hHT h hh
    exact isAlgebraic_algebraMap (⟨h, h1⟩ : IntermediateField.adjoin N T)
  have h1 : (H : Set A).encard ≤ T.encard :=
    (((AlgebraicIndependent.matroid_indep_iff (R := N)).2 hind).encard_le_eRk_of_subset hcl).trans
      ((𝓜.eRk_closure_eq T).le.trans (𝓜.eRk_le_encard T))
  rwa [Set.encard_coe_eq_coe_finsetCard, ← hT.cast_ncard_eq, Nat.cast_le] at h1

/-- **The value group of a finitely generated extension has finite rational rank.** Let `N` be a
subfield of `A`, and let `T` be a finite subset of `A`. Then there is a finite set `H` of nonzero
elements of `N(T)` such that for every nonzero element `y` of `N(T)` the value of some power `y ^ m`
with `m > 0` is the product of the value of a nonzero element of `N` and of powers of the values of
the elements of `H`. -/
theorem exists_finset_forall_valuation_pow_eq (hT : T.Finite) :
    ∃ H : Finset A, (∀ h ∈ H, h ∈ Subfield.closure ((N : Set A) ∪ T) ∧ h ≠ 0) ∧
      ∀ y ∈ Subfield.closure ((N : Set A) ∪ T), y ≠ 0 →
        ∃ m : ℕ, 0 < m ∧ ∃ c ∈ N, c ≠ 0 ∧ ∃ n : A → ℤ,
          V.valuation y ^ m = V.valuation c * ∏ h ∈ H, V.valuation h ^ n h := by
  classical
  -- let `H` be a maximal set of elements whose values are independent
  let P (H : Finset A) : Prop := (∀ h ∈ H, h ∈ Subfield.closure ((N : Set A) ∪ T)) ∧
    ∀ (n : A → ℤ), ∀ c ∈ N, ∏ h ∈ H, V.valuation h ^ n h = V.valuation c → ∀ h ∈ H, n h = 0
  obtain ⟨H, hH, hmin⟩ := exists_minimalFor_of_wellFoundedLT P (fun H => T.ncard - H.card)
    ⟨∅, by simp [P]⟩
  have hsingle {y : A} (hy : y ∈ H) :
      ∏ h ∈ H, V.valuation h ^ (Pi.single y 1 : A → ℤ) h = V.valuation y := by
    rw [Finset.prod_eq_single_of_mem y hy fun h _ hne => by rw [Pi.single_eq_of_ne hne, zpow_zero],
      Pi.single_eq_same, zpow_one]
  have hH0 (h : A) (hh : h ∈ H) : h ≠ 0 := by
    rintro rfl
    have h1 := hH.2 _ 0 N.zero_mem (hsingle hh) 0 hh
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  refine ⟨H, fun h hh => ⟨hH.1 h hh, hH0 h hh⟩, fun y hy hy0 => ?_⟩
  by_contra! hne
  have hyH : y ∉ H := fun hyH =>
    hne 1 one_pos 1 N.one_mem one_ne_zero _ (by rw [hsingle hyH, pow_one, map_one, one_mul])
  -- then the values of the elements of `insert y H` are also independent
  have hP : P (insert y H) := by
    refine ⟨fun h hh => ?_, fun n c hc hn => ?_⟩
    · rcases Finset.mem_insert.1 hh with rfl | hh
      exacts [hy, hH.1 h hh]
    · rw [Finset.prod_insert hyH] at hn
      have hprod : ∏ h ∈ H, V.valuation h ^ n h ≠ 0 := Finset.prod_ne_zero_iff.2 fun h hh =>
        zpow_ne_zero _ (V.valuation.ne_zero_iff.2 (hH0 h hh))
      have hc0 : c ≠ 0 := by
        rw [← V.valuation.ne_zero_iff, ← hn]
        exact mul_ne_zero (zpow_ne_zero _ (V.valuation.ne_zero_iff.2 hy0)) hprod
      have hny : n y = 0 := by
        by_contra h0
        obtain ⟨m, hm | hm⟩ := (n y).eq_nat_or_neg
        · refine hne m (by omega) c hc hc0 (fun h => -n h) ?_
          rw [hm, zpow_natCast] at hn
          simp only [zpow_neg, Finset.prod_inv_distrib]
          rw [← hn, mul_inv_cancel_right₀ hprod]
        · refine hne m (by omega) c⁻¹ (N.inv_mem hc) (inv_ne_zero hc0) n ?_
          rw [hm, zpow_neg, zpow_natCast] at hn
          rw [map_inv₀, ← hn, mul_inv, inv_inv, inv_mul_cancel_right₀ hprod]
      rw [hny, zpow_zero, one_mul] at hn
      intro h hh
      rcases Finset.mem_insert.1 hh with rfl | hh
      exacts [hny, hH.2 n c hc hn h hh]
  have h1 := V.card_le_ncard_of_forall_eq_zero N hT hP.1 hP.2
  have h2 := hmin hP
  simp only [Finset.card_insert_of_notMem hyH] at h1 h2
  omega

end ValuationSubring
