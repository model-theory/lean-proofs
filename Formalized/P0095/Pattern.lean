module

public import Formalized.P0095.JointErgodicity

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# P0095: all patterns occur

Let the additive group of an infinite field `K` act ergodically on a probability space `X`, and let
`E` be a measurable subset of `X` such that neither `E` nor its complement is a null set.
Let `ε` be a colouring of a finite subset `B` of `K` with two colours. There are an element `u` of
`K` outside of `B` and a nonzero element `l` of `K` such that the set of all `x` with the following
property has positive measure: for all `b` in `B` the point `(l / (u - b)) +ᵥ x` lies in `E` if and
only if `ε b` is the first colour (`P0095.exists_pattern`).

This follows from joint ergodicity for the indicator functions of `E` and of its complement.
-/

@[expose] public section

open Finset MeasureTheory

namespace P0095

/-- **All patterns occur.** For every colouring `ε` of a finite subset `B` of `K` there are `u` not
in `B` and `l ≠ 0` such that with positive probability the points `(l / (u - b)) +ᵥ x`, for `b` in
`B`, lie in `E` or in its complement as the colouring prescribes. -/
theorem exists_pattern {K : Type*} [Field K] [Infinite K] {X : Type*} [MeasurableSpace X]
    [AddAction K X] [MeasurableConstVAdd K X] {μ : Measure X}
    [IsProbabilityMeasure μ] [ErgodicVAdd K X μ] {E : Set X} (hE : MeasurableSet E) (h₁ : μ E ≠ 0)
    (h₀ : μ Eᶜ ≠ 0) (B : Finset K) (ε : K → Bool) :
    ∃ u ∉ B, ∃ l : K, l ≠ 0 ∧ μ {x | ∀ b ∈ B, ((l / (u - b)) +ᵥ x ∈ E ↔ ε b = true)} ≠ 0 := by
  classical
  obtain ⟨M, L, hL⟩ := exists_isLimitMean K
  -- two additional points of different colours exclude the value zero of `l`
  obtain ⟨b₁, hb₁⟩ := Infinite.exists_notMem_finset B
  obtain ⟨b₂, hb₂⟩ := Infinite.exists_notMem_finset (insert b₁ B)
  have hne : b₁ ≠ b₂ := fun h => hb₂ (h ▸ mem_insert_self b₁ B)
  let B' : Finset K := insert b₂ (insert b₁ B)
  let ε' : K → Bool := Function.update (Function.update ε b₁ true) b₂ false
  have hε₁ : ε' b₁ = true := by simp [ε', hne]
  have hε₂ : ε' b₂ = false := by simp [ε']
  have hε : ∀ b ∈ B, ε' b = ε b := fun b hb => by
    have h₁ : b ≠ b₁ := fun h => hb₁ (h ▸ hb)
    have h₂ : b ≠ b₂ := fun h => hb₂ (h ▸ mem_insert_of_mem hb)
    simp [ε', h₁, h₂]
  let P : K × K → Set X := fun p =>
    {x | ∀ b ∈ B', ((p.2 / (p.1 - b)) +ᵥ x ∈ E ↔ ε' b = true)}
  -- the indicator functions of `E` and of its complement
  let S : K → Set X := fun b => {x | x ∈ E ↔ ε' b = true}
  have hS : ∀ b, S b = if ε' b = true then E else Eᶜ := fun b => by
    ext x
    by_cases h : ε' b = true <;> simp [S, h]
  have hSm : ∀ b, MeasurableSet (S b) := fun b => by
    rw [hS]
    split_ifs
    exacts [hE, hE.compl]
  have hS₀ : ∀ b, μ (S b) ≠ 0 := fun b => by
    rw [hS]
    split_ifs
    exacts [h₁, h₀]
  let f : K → X → ℂ := fun b => (S b).indicator fun _ => 1
  have hf : ∀ b, Bdd (f b) := fun b =>
    ⟨measurable_const.indicator (hSm b), fun x => by
      by_cases hx : x ∈ S b
      · simp [f, Set.indicator_of_mem hx]
      · simp [f, Set.indicator_of_notMem hx]⟩
  have hfi : ∀ b, ∫ x, f b x ∂μ ≠ 0 := fun b => by
    have h : ∫ x, f b x ∂μ = (μ.real (S b) : ℂ) := by
      simp only [f]
      rw [integral_indicator (hSm b)]
      simp
    rw [h, Ne, Complex.ofReal_eq_zero, measureReal_eq_zero_iff]
    exact hS₀ b
  have hprod : jointAvg L μ (fun u b => (u - b)⁻¹) B' f ≠ 0 := by
    rw [jointAvg_eq_prod_integral hL fun b _ => hf b]
    exact prod_ne_zero_iff.2 fun b _ => hfi b
  -- one of the patterns has positive measure
  obtain ⟨u, hu, l, hl⟩ : ∃ u ∉ B', ∃ l : K, μ (P (u, l)) ≠ 0 := by
    by_contra! hcon
    refine hprod ?_
    refine (hL.congr (a' := fun _ => 0)
      ⟨1, fun p => (bdd_prod_vadd (fun b _ => hf b) fun b => p.2 * (p.1 - b)⁻¹).norm_integral_le⟩
      ⟨0, fun _ => by simp⟩ (B'.finite_toSet.subset fun u hu => ?_)).trans (hL.isMean_prod.const 0)
    by_contra huB
    refine hu (congrArg M (funext fun l => ?_))
    have hae : ∀ᵐ x ∂μ, x ∉ P (u, l) := measure_eq_zero_iff_ae_notMem.1 (hcon u huB l)
    refine (integral_congr_ae (hae.mono fun x hx => ?_)).trans (integral_zero X ℂ)
    change ∏ b ∈ B', f b ((l * (u - b)⁻¹) +ᵥ x) = 0
    by_contra h
    refine hx fun b hb => ?_
    have h₂ := prod_ne_zero_iff.1 h b hb
    rw [← div_eq_mul_inv] at h₂
    exact Set.mem_of_indicator_ne_zero h₂
  have hmem : ∀ b ∈ B, b ∈ B' := fun b hb => mem_insert_of_mem (mem_insert_of_mem hb)
  refine ⟨u, fun h => hu (hmem u h), l, ?_, fun h => hl ?_⟩
  · rintro rfl
    have hsub : P (u, 0) ⊆ ∅ := fun x hx => by
      have h₂ : x ∈ E := by simpa [hε₁] using hx b₁ (mem_insert_of_mem (mem_insert_self b₁ B))
      have h₃ : x ∉ E := by simpa [hε₂] using hx b₂ (mem_insert_self b₂ _)
      exact h₃ h₂
    exact hl (measure_mono_null hsub measure_empty)
  · have hsub : P (u, l) ⊆ {x | ∀ b ∈ B, ((l / (u - b)) +ᵥ x ∈ E ↔ ε b = true)} :=
      fun x hx b hb => by
        rw [← hε b hb]
        exact hx b (hmem b hb)
    exact measure_mono_null hsub h

end P0095
