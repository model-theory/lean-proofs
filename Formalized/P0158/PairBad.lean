module

public import Formalized.P0158.Pair
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The random pair avoids sets on which `Φ` is small

Let the distribution `q` on the finite set `Ω₀` maximize the functional `Φ` of
`Formalized.P0158.Pair`, and let `Φ*` be the maximum. Let `E₁` and `E₂` be subsets of `Ω₀` such
that `Φ ≤ b₁` for all distributions on `E₁` and `Φ ≤ b₂` for all distributions on `E₂`. If `Φ*`
is much larger than `b₁` and `b₂`, then `E₁ ∪ E₂` has small probability for `q`:

`q(E₁) * (Φ* - b₁) + q(E₂ \ E₁) * (Φ* - b₂) ≤ (lam + 1 + C) * log 3`

(`P0158.prob_mul_le`). For the proof we condition on the random variable with three values that
tells whether a point belongs to `E₁`, to `E₂ \ E₁` or to neither of them.
-/

@[expose] public section

open Finset FiniteEntropy

namespace P0158

variable {A B Ω₀ : Type*} [Fintype Ω₀] {lam C : ℝ} {d : A → ℝ}

/-- The three mutual informations in `P0158.sum_pmf_mul_Phi_cond` are at most the entropy of the
random variable `J`. -/
theorem info_le_entropy (hlam : 0 ≤ lam) (hC : 0 ≤ C) {κ : Type*} {q : Ω₀ → ℝ}
    (hq : ∀ g, 0 ≤ q g) (hq1 : ∑ g, q g = 1) (X : Ω₀ → A) (Y : Ω₀ → B) (J : Ω₀ → κ) :
    lam * (entropy q X - condEntropy q X J) - (entropy q Y - condEntropy q Y J) +
      (1 + C) * (condEntropy q Y X - condEntropy q Y fun g => (X g, J g)) ≤
      (lam + 1 + C) * entropy q J := by
  have h1 := entropy_sub_condEntropy_le hq X J
  have h2 := condEntropy_le_entropy hq hq1 Y J
  have h3 : condEntropy q Y X - condEntropy q Y (fun g => (X g, J g)) ≤ entropy q J := by
    have a := entropy_pair_le hq hq1 X J
    have b := entropy_comp_le hq (fun g => (Y g, X g, J g)) fun w => (w.1, w.2.1)
    have b' : entropy q ((fun w : B × A × κ => (w.1, w.2.1)) ∘ fun g => (Y g, X g, J g)) =
        entropy q fun g => (Y g, X g) := rfl
    simp only [condEntropy]
    linarith
  have hJ := entropy_nonneg hq hq1 J
  nlinarith [mul_le_mul_of_nonneg_left h1 hlam, mul_le_mul_of_nonneg_left h3
    (by linarith : (0 : ℝ) ≤ 1 + C)]

/-- **The maximal distribution avoids sets on which `Φ` is small.** -/
theorem prob_mul_le [DecidableEq Ω₀] (hlam : 0 ≤ lam) (hC : 0 ≤ C) {q : Ω₀ → ℝ}
    (hq : ∀ g, 0 ≤ q g) (hq1 : ∑ g, q g = 1) (X₀ : Ω₀ → A) (Y₀ : Ω₀ → B)
    (hmax : ∀ q' : Ω₀ → ℝ, (∀ g, 0 ≤ q' g) → ∑ g, q' g = 1 →
      Phi lam C d q' X₀ Y₀ ≤ Phi lam C d q X₀ Y₀)
    (E₁ E₂ : Finset Ω₀) {b₁ b₂ : ℝ}
    (h₁ : ∀ q' : Ω₀ → ℝ, (∀ g, 0 ≤ q' g) → ∑ g, q' g = 1 → (∀ g, 0 < q' g → g ∈ E₁) →
      Phi lam C d q' X₀ Y₀ ≤ b₁)
    (h₂ : ∀ q' : Ω₀ → ℝ, (∀ g, 0 ≤ q' g) → ∑ g, q' g = 1 → (∀ g, 0 < q' g → g ∈ E₂) →
      Phi lam C d q' X₀ Y₀ ≤ b₂) :
    (∑ g ∈ E₁, q g) * (Phi lam C d q X₀ Y₀ - b₁) +
      (∑ g ∈ E₂ \ E₁, q g) * (Phi lam C d q X₀ Y₀ - b₂) ≤ (lam + 1 + C) * Real.log 3 := by
  classical
  let J : Ω₀ → Fin 3 := fun g => if g ∈ E₁ then 0 else if g ∈ E₂ then 1 else 2
  have hJ0 : ∀ g, J g = 0 ↔ g ∈ E₁ := fun g => by
    by_cases h1 : g ∈ E₁ <;> by_cases h2 : g ∈ E₂ <;> simp [J, h1, h2]
  have hJ1 : ∀ g, J g = 1 ↔ g ∈ E₂ \ E₁ := fun g => by
    by_cases h1 : g ∈ E₁ <;> by_cases h2 : g ∈ E₂ <;> simp [J, h1, h2]
  have hid := sum_pmf_mul_Phi_cond (lam := lam) (C := C) (d := d) hq X₀ Y₀ J
  have hD := info_le_entropy hlam hC hq hq1 X₀ Y₀ J
  have hJ : entropy q J ≤ Real.log 3 := by
    have := entropy_le_log_card hq hq1 (s := univ) (X := J) fun _ _ => mem_univ _
    simpa using this
  have hsum : ∑ z ∈ univ.image J, pmf q J z * Phi lam C d (cond q J z) X₀ Y₀ =
      ∑ z, pmf q J z * Phi lam C d (cond q J z) X₀ Y₀ := by
    refine sum_subset (subset_univ _) fun z _ hz => ?_
    have : pmf q J z = 0 := sum_eq_zero fun g hg => by
      have hgz : J g = z := by simpa using hg
      exact absurd (mem_image.2 ⟨g, mem_univ g, hgz⟩) hz
    rw [this, zero_mul]
  have hb : ∀ (z : Fin 3) (Bz : ℝ), (0 < pmf q J z → Phi lam C d (cond q J z) X₀ Y₀ ≤ Bz) →
      pmf q J z * Phi lam C d (cond q J z) X₀ Y₀ ≤ pmf q J z * Bz := by
    intro z Bz h
    rcases (pmf_nonneg hq J z).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h h0) h0.le
  have hb0 := hb 0 b₁ fun h0 => h₁ _ (cond_nonneg hq J 0) (sum_cond h0.ne') fun g hg =>
    (hJ0 g).1 ((cond_pos_iff hq h0 g).1 hg).1
  have hb1 := hb 1 b₂ fun h0 => h₂ _ (cond_nonneg hq J 1) (sum_cond h0.ne') fun g hg =>
    (mem_sdiff.1 ((hJ1 g).1 ((cond_pos_iff hq h0 g).1 hg).1)).1
  have hb2 := hb 2 (Phi lam C d q X₀ Y₀) fun h0 =>
    hmax _ (cond_nonneg hq J 2) (sum_cond h0.ne')
  have hp0 : pmf q J 0 = ∑ g ∈ E₁, q g := by
    rw [pmf]
    refine sum_congr (Finset.ext fun g => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and, hJ0]
  have hp1 : pmf q J 1 = ∑ g ∈ E₂ \ E₁, q g := by
    rw [pmf]
    refine sum_congr (Finset.ext fun g => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and, hJ1]
  have hp3 : pmf q J 0 + pmf q J 1 + pmf q J 2 = 1 := by
    rw [← hq1, ← sum_law q J, Fin.sum_univ_three]
  rw [hsum, Fin.sum_univ_three] at hid
  rw [← hp0, ← hp1]
  have hΦ : Phi lam C d q X₀ Y₀ = pmf q J 0 * Phi lam C d q X₀ Y₀ +
      pmf q J 1 * Phi lam C d q X₀ Y₀ + pmf q J 2 * Phi lam C d q X₀ Y₀ := by
    rw [← add_mul, ← add_mul, hp3, one_mul]
  have hlog : (lam + 1 + C) * entropy q J ≤ (lam + 1 + C) * Real.log 3 :=
    mul_le_mul_of_nonneg_left hJ (by linarith)
  linarith

end P0158
