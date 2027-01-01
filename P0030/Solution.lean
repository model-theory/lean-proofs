module

public import Formalized.P0030

/-!
# Scott's problem and the continuum hypothesis

The theorems of `P0030.Challenge` with their proofs. The definitions come from
`Formalized.Common.PeanoMathlib.Defs`, `Formalized.Common.PeanoMathlib.SetLang`,
`Formalized.P0030.Defs` and `Formalized.P0033.Defs`, and the proofs from `Formalized.P0030` and the
files that it imports.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0030

open Cardinal

universe u v

theorem continuum_eq_aleph_one_iff :
    (𝔠 : Cardinal.{0}) = ℵ₁ ↔ ∀ X : Set (Set ℕ), IsScottSet X →
      ∃ (M : Type) (_ : PA.Model M), PA.IsNonstandard M ∧ PA.standardSystem M = X :=
  answer.symm

theorem le_aleph_one_iff {κ : Cardinal.{0}} (hκ : κ ≤ 𝔠) :
    κ ≤ ℵ₁ ↔ ∀ X : Set (Set ℕ), IsScottSet X → #X = κ →
      ∃ (M : Type) (_ : PA.Model M), PA.IsNonstandard M ∧ PA.standardSystem M = X :=
  (forall_mk_eq_iff hκ).symm

theorem exists_isScottSet_ne_standardSystem {κ : Cardinal.{0}} (h₂ : ℵ_ 2 ≤ κ) (hκ : κ ≤ 𝔠)
    {K : Type} [Countable K] {n : K → ℕ} {φ : ∀ k, (Fin (n k) → Set ℕ) → Set ℕ}
    (hφ : ∀ k, Measurable (φ k)) :
    ∃ X : Set (Set ℕ), IsScottSet X ∧ PA.ArithmeticallyClosed X ∧
      (∀ k (x : Fin (n k) → Set ℕ), (∀ i, x i ∈ X) → φ k x ∈ X) ∧ #X = κ ∧
        ∀ (M : Type u) [PA.Model M], PA.IsNonstandard M → PA.standardSystem M ≠ X :=
  exists_isScottSet_forall_standardSystem_ne h₂ hκ hφ

theorem exists_cantorSet {K : Type} [Countable K] {n : K → ℕ}
    {φ : ∀ k, (Fin (n k) → Set ℕ) → Set ℕ} (hφ : ∀ k, Measurable (φ k)) :
    ∃ C : Set (Set ℕ), IsCantorSet C ∧ IsFσ (generatedFamily φ C) ∧ ∀ D ⊆ C, D.Nonempty →
      (IsScottSet (generatedFamily φ D) ∧ PA.ArithmeticallyClosed (generatedFamily φ D) ∧
        (D.Infinite → #(generatedFamily φ D) = #D)) ∧
      (ℵ_ 2 ≤ #D → ∀ (M : Type u) [PA.Model M], PA.IsNonstandard M →
        PA.standardSystem M ≠ generatedFamily φ D) ∧
      (¬ D.Countable → ∀ (N : Type v)
        [(PA.lang.sum (PA.setLang (generatedFamily φ D))).Structure N]
        (j : ℕ ↪ₑ[PA.lang.sum (PA.setLang (generatedFamily φ D))] N),
        ¬ Function.Surjective j → ¬ PA.IsConservative j) ∧
      ∀ D₀ ⊆ D, D₀ ≠ D → ¬ D₀.Countable → ∀ (M : Type u) [PA.Model M] (N : Type v) [PA.Model N]
        (_ : M ↪ₑ[PA.lang] N), PA.IsNonstandard M → PA.standardSystem M = generatedFamily φ D₀ →
          PA.standardSystem N ≠ generatedFamily φ D :=
  exists_isCantorSet hφ

theorem exists_isFσ_isScottSet :
    ∃ X : Set (Set ℕ), IsFσ X ∧ IsScottSet X ∧ PA.ArithmeticallyClosed X ∧
      ((∃ (M : Type) (_ : PA.Model M), PA.IsNonstandard M ∧ PA.standardSystem M = X) ↔
        (𝔠 : Cardinal.{0}) = ℵ₁) :=
  exists_isFσ

theorem eq_univ_of_isScottSet_of_isGδ {X : Set (Set ℕ)} (hX : IsScottSet X)
    (h : IsGδ (sequences X)) : X = Set.univ :=
  eq_univ_of_isGδ hX h

theorem exists_model_of_mk_le_aleph_one {X : Set (Set ℕ)} (hX : IsScottSet X) (h : #X ≤ ℵ₁) :
    ∃ (M : Type) (_ : PA.Model M), PA.IsNonstandard M ∧ PA.standardSystem M = X :=
  exists_standardSystem_eq hX h

theorem isScottSet_of_isNonstandard (M : Type u) [PA.Model M] (hM : PA.IsNonstandard M) :
    IsScottSet (PA.standardSystem M) :=
  isScottSet_standardSystem M hM

theorem exists_model_without_extension :
    ∃ X : Set (Set ℕ), IsScottSet X ∧ PA.ArithmeticallyClosed X ∧ #X = ℵ₁ ∧
      (∃ (M : Type) (_ : PA.Model M), PA.IsNonstandard M ∧ PA.standardSystem M = X) ∧
      ∃ (M : Type) (_ : PA.Model M), PA.IsNonstandard M ∧ #M = ℵ₁ ∧ PA.standardSystem M ⊆ X ∧
        ∃ A ∈ X, ∀ (N : Type u) [PA.Model N] (_ : M ↪ₑ[PA.lang] N),
          A ∈ PA.standardSystem N → ¬ PA.standardSystem N ⊆ X :=
  exists_forall_not_standardSystem_subset

end P0030
