module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-!
# An embedding into the complex numbers by a formula

Let `v` be an absolute value on a field `K` that is the restriction of the usual absolute value
of `ℂ` along an embedding `σ`, and let `I₀ ∈ K` be a square root of `-1`. After a complex
conjugation, `σ I₀ = I`. Then `σ` is given by a formula in terms of `v`: the real part of `σ c` is
`(v (c + 1) ^ 2 - v c ^ 2 - 1) / 2`, and the imaginary part of `σ c` is minus the real part of
`σ (I₀ c)`. In a measurable family of absolute values this gives embeddings that depend measurably
on the absolute value.
-/

@[expose] public section

namespace P0102.PlaneLift

variable {K : Type*} [Field K]

/-- The real part of the image of `c` under an embedding into `ℂ` with absolute value `v`. -/
noncomputable def reFun (v : AbsoluteValue K ℝ) (c : K) : ℝ := (v (c + 1) ^ 2 - v c ^ 2 - 1) / 2

/-- The image of `c` under the embedding into `ℂ` with absolute value `v` that sends `I₀` to
`Complex.I`, if there is one. -/
noncomputable def toComplex (v : AbsoluteValue K ℝ) (I₀ : K) (c : K) : ℂ :=
  ⟨reFun v c, -reFun v (I₀ * c)⟩

/-- If `v` is the restriction of the absolute value of `ℂ` along some embedding, then `toComplex`
is such an embedding. -/
theorem exists_ringHom_eq_toComplex {v : AbsoluteValue K ℝ} {I₀ : K} (hI : I₀ * I₀ = -1)
    (h : ∃ σ : K →+* ℂ, ∀ c, v c = ‖σ c‖) :
    ∃ τ : K →+* ℂ, (∀ c, τ c = toComplex v I₀ c) ∧ ∀ c, v c = ‖τ c‖ := by
  obtain ⟨σ, hσ⟩ := h
  have hre : ∀ τ : K →+* ℂ, (∀ c, v c = ‖τ c‖) → ∀ c, (τ c).re = reFun v c := by
    intro τ hτ c
    have h1 : ‖τ c + 1‖ ^ 2 = ‖τ c‖ ^ 2 + 2 * (τ c).re + 1 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp
      ring
    rw [reFun, hτ, hτ, map_add, map_one, h1]
    ring
  have key : ∀ τ : K →+* ℂ, (∀ c, v c = ‖τ c‖) → τ I₀ = Complex.I →
      ∃ τ' : K →+* ℂ, (∀ c, τ' c = toComplex v I₀ c) ∧ ∀ c, v c = ‖τ' c‖ := by
    intro τ hτ hi
    refine ⟨τ, fun c => Complex.ext (hre τ hτ c) ?_, hτ⟩
    change (τ c).im = -reFun v (I₀ * c)
    rw [← hre τ hτ, map_mul, hi]
    simp
  have hsq : σ I₀ * σ I₀ = -1 := by rw [← map_mul, hI, map_neg, map_one]
  have h0 : (σ I₀ - Complex.I) * (σ I₀ + Complex.I) = 0 := by
    have h1 : (σ I₀ - Complex.I) * (σ I₀ + Complex.I) = σ I₀ * σ I₀ - Complex.I * Complex.I := by
      ring
    rw [h1, hsq, Complex.I_mul_I, sub_self]
  rcases mul_eq_zero.1 h0 with hi | hi
  · exact key σ hσ (sub_eq_zero.1 hi)
  · refine key ((starRingEnd ℂ).comp σ) (fun c => by
      rw [RingHom.comp_apply, hσ]
      exact (Complex.norm_conj (σ c)).symm) ?_
    rw [RingHom.comp_apply, eq_neg_of_add_eq_zero_left hi]
    simp

end P0102.PlaneLift
