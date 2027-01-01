module

public import Formalized.P0029.Transfer

/-!
# P0029: tests of the definitions

The theorems of this file are not used in the proof. They show by examples that the definitions of
`Formalized.P0029.Defs` mean what they should.

* `P0029.pair_eq_natPair`: for natural numbers, `PA.pair` is the function `Nat.pair` of Mathlib.
* `P0029.ex_add_mem_iff`: let `S` be a full satisfaction class on `M`. The sentence
  `∃ v₀ (v₀ + v₀ = a)` belongs to `S` if and only if `a` is even in `M`.
* `P0029.neg_or_mem_iff`: if `φ` and `ψ` are sentences, of standard or nonstandard length, then
  `¬(¬φ ∨ ¬ψ)` belongs to `S` if and only if `φ` and `ψ` belong to `S`.
* `P0029.not_isSentence_add`: the formula `v₀ + v₀ = a` is not a sentence.

Every countable recursively saturated model has a full satisfaction class. This is the theorem
`P0029.exists_isFullSatisfactionClass`.
-/

@[expose] public section

namespace P0029

open PA PA.Syntax

attribute [local instance] PA.models_peano

/-- For natural numbers, `PA.pair` is the function `Nat.pair` of Mathlib. -/
theorem pair_eq_natPair (x y : ℕ) : @PA.pair ℕ (PA.modelOfPeano ℕ) x y = Nat.pair x y := by
  let _ := PA.modelOfPeano ℕ
  unfold PA.pair Nat.pair
  by_cases h : x < y
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans (ite_eq_right h).symm

variable {M : Type*} [PA.Model M] {S : Set M}

theorem substTerm_var_self (i b : M) : substTerm i b (var i) = name b := ite_eq_left rfl

theorem substTerm_var_of_ne {i j : M} (h : j ≠ i) (b : M) : substTerm i b (var j) = var j :=
  ite_eq_right (by simpa [var_eq, Code.var] using h)

theorem name_ne_var (a i : M) : (name a : M) ≠ var i := by
  simp [var_eq, name_eq, Code.var, Code.name]

theorem substTerm_name (i b a : M) : substTerm i b (name a) = name a :=
  ite_eq_right (name_ne_var a i)

/-- The formula `∃ v₀ (v₀ + v₀ = a)` is a sentence. -/
theorem isSentence_ex_add (a : M) : IsSentence (ex 0 (add (var 0) (var 0) (name a)) : M) := by
  refine ⟨fun D _ hD ↦ hD.ex 0 (hD.add (.inl ⟨0, rfl⟩) (.inl ⟨0, rfl⟩) (.inr ⟨a, rfl⟩)),
    fun i b ↦ ⟨_, isSubstitution_sub i b, ?_⟩⟩
  rw [(isSubstitution_sub i b).ex]
  by_cases h : 0 = i
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, (isSubstitution_sub i b).add, substTerm_var_of_ne h, substTerm_name]

/-- The formula `v₀ + v₀ = a` is not a sentence. -/
theorem not_isSentence_add (a : M) : ¬IsSentence (add (var 0) (var 0) (name a) : M) := fun h ↦ by
  obtain ⟨σ, hσ, h₁⟩ := h.2 0 a
  rw [hσ.add, substTerm_var_self, substTerm_name, add_eq, add_eq] at h₁
  exact name_ne_var a 0 (by simpa [Code.add] using h₁)

/-- The sentence `∃ v₀ (v₀ + v₀ = a)` belongs to a full satisfaction class if and only if `a` is
even in `M`. -/
theorem ex_add_mem_iff (hS : IsFullSatisfactionClass S) (a : M) :
    (ex 0 (add (var 0) (var 0) (name a)) : M) ∈ S ↔ ∃ b, b + b = a := by
  rw [hS.ex_mem_iff (isSentence_ex_add a)]
  constructor
  · rintro ⟨b, σ, hσ, h⟩
    rw [hσ.add, substTerm_var_self, substTerm_name, hS.add_mem_iff] at h
    exact ⟨b, h⟩
  · rintro ⟨b, h⟩
    refine ⟨b, _, isSubstitution_sub 0 b, ?_⟩
    rwa [(isSubstitution_sub 0 b).add, substTerm_var_self, substTerm_name, hS.add_mem_iff]

/-- The sentence `¬(¬φ ∨ ¬ψ)` belongs to a full satisfaction class if and only if `φ` and `ψ` belong
to it. -/
theorem neg_or_mem_iff (hS : IsFullSatisfactionClass S) {φ ψ : M} (hφ : IsSentence φ)
    (hψ : IsSentence ψ) : neg (or (neg φ) (neg ψ)) ∈ S ↔ φ ∈ S ∧ ψ ∈ S := by
  have h₁ : IsSentence (neg φ) := by
    rw [neg_eq]
    exact isSentence_iff.mpr (isSentence_iff.mp hφ).neg
  have h₂ : IsSentence (neg ψ) := by
    rw [neg_eq]
    exact isSentence_iff.mpr (isSentence_iff.mp hψ).neg
  have h₃ : IsSentence (or (neg φ) (neg ψ)) := by
    rw [or_eq]
    exact isSentence_iff.mpr ((isSentence_iff.mp h₁).or (isSentence_iff.mp h₂))
  rw [hS.neg_mem_iff h₃, hS.or_mem_iff h₁ h₂, hS.neg_mem_iff hφ, hS.neg_mem_iff hψ]
  tauto

end P0029
