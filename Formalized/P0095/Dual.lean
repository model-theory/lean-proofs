module

public import Formalized.P0095.Cubes
public import Formalized.P0095.Means

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# P0095: the mean of a family of bounded functions

Let `L` be a mean on a set `Ω`, and let `Q o`, for `o` in `Ω`, be measurable functions of absolute
value at most one on a probability space `X`. There is a function `F` of absolute value at most one,
the mean of the functions `Q o` in the weak sense, such that for all bounded measurable functions
`g` the integral of `g * F` is the mean of the integrals of `g * Q o` (`P0095.exists_dual`).

The file also contains the inequality of Jensen for the composition of the integral and a mean
(`P0095.IsMean.norm_integral_pow_le`).
-/

@[expose] public section

open Finset MeasureTheory
open scoped ComplexConjugate BigOperators

namespace P0095

variable {Ω X : Type*} [MeasurableSpace X] {μ : Measure X} {L : (Ω → ℂ) → ℂ}

/-- The integral commutes with averages over finite sets. -/
theorem integral_expect {ι : Type*} (s : Finset ι) {f : ι → X → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, 𝔼 i ∈ s, f i x ∂μ = 𝔼 i ∈ s, ∫ x, f i x ∂μ := by
  simp only [expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum s hf]

/-- An average of functions of absolute value at most one has absolute value at most one. -/
theorem Bdd.expect {ι : Type*} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, Bdd (f i)) :
    Bdd fun x => 𝔼 i ∈ s, f i x := by
  refine ⟨?_, fun x => ?_⟩
  · simp only [expect_eq_sum_div_card]
    exact (Finset.measurable_fun_sum s fun i hi => (hf i hi).measurable).div_const _
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · exact (norm_expect_le s _).trans (expect_le hs fun i hi => (hf i hi).norm_le x)

variable [IsProbabilityMeasure μ]

/-- Jensen's inequality for the integral and for powers. -/
theorem Bdd.norm_integral_pow_le {a b : X → ℂ} (ha : Bdd a) (hb : Bdd b) (n : ℕ)
    (h : ∀ x, ‖a x‖ ^ n ≤ (b x).re) : ‖∫ x, a x ∂μ‖ ^ n ≤ (∫ x, b x ∂μ).re := by
  have hi : Integrable (fun x => ‖a x‖ ^ n) μ :=
    Integrable.of_bound (ha.measurable.norm.pow_const n).aestronglyMeasurable 1
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_one₀ (norm_nonneg _) (ha.norm_le x))
  calc ‖∫ x, a x ∂μ‖ ^ n ≤ (∫ x, ‖a x‖ ∂μ) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) n
    _ ≤ ∫ x, ‖a x‖ ^ n ∂μ :=
        (convexOn_pow n).map_integral_le (continuous_pow n).continuousOn isClosed_Ici
          (.of_forall fun x => norm_nonneg (a x)) ha.integrable.norm hi
    _ ≤ ∫ x, (b x).re ∂μ := integral_mono hi hb.integrable.re h
    _ = (∫ x, b x ∂μ).re := integral_re hb.integrable

/-- Jensen's inequality for the composition of the integral and a mean, and for the powers with
exponent `2 ^ m`. -/
theorem IsMean.norm_integral_pow_le (hL : IsMean L) {a b : Ω → X → ℂ} (ha : ∀ o, Bdd (a o))
    (hb : ∀ o, Bdd (b o)) (m : ℕ) (h : ∀ o x, ‖a o x‖ ^ 2 ^ m ≤ (b o x).re) :
    ‖L fun o => ∫ x, a o x ∂μ‖ ^ 2 ^ m ≤ (L fun o => ∫ x, b o x ∂μ).re := by
  rw [← hL.re_eq ⟨1, fun o => (hb o).norm_integral_le⟩]
  exact hL.norm_pow_le ⟨1, fun o => (ha o).norm_integral_le⟩ m
    (fun o => (Complex.re_le_norm _).trans (hb o).norm_integral_le)
    fun o => (ha o).norm_integral_pow_le (hb o) _ (h o)

/-- The mean of a family of functions of absolute value at most one, in the weak sense. -/
theorem exists_dual (hL : IsMean L) {Q : Ω → X → ℂ} (hQ : ∀ o, Bdd (Q o)) :
    ∃ F : X → ℂ, Bdd F ∧ ∀ g : X → ℂ, Bdd g →
      ∫ x, g x * F x ∂μ = L fun o => ∫ x, g x * Q o x ∂μ := by
  classical
  -- the functional on the Hilbert space of the square integrable functions
  let q : Ω → Lp ℂ 2 μ := fun o => ((hQ o).star.memLp 2).toLp _
  have hq : ∀ o, ‖q o‖ ≤ 1 := fun o => by
    refine (Lp.norm_le_of_ae_bound zero_le_one ?_).trans_eq (by simp [measureUnivNNReal])
    filter_upwards [((hQ o).star.memLp (μ := μ) 2).coeFn_toLp] with x hx
    rw [hx]
    exact (hQ o).star.norm_le x
  have hbd : ∀ g : Lp ℂ 2 μ, ∀ o, ‖inner ℂ (q o) g‖ ≤ ‖g‖ := fun g o =>
    (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hq o))
  let T : Lp ℂ 2 μ →ₗ[ℂ] ℂ :=
    { toFun := fun g => L fun o => inner ℂ (q o) g
      map_add' := fun g g' => by
        simp only [inner_add_right]
        exact hL.add ⟨_, hbd g⟩ ⟨_, hbd g'⟩
      map_smul' := fun c g => by
        simp only [inner_smul_right]
        exact hL.const_mul c ⟨_, hbd g⟩ }
  let T' : StrongDual ℂ (Lp ℂ 2 μ) := T.mkContinuous 1 fun g => by
    rw [one_mul]
    exact hL.norm_le (hbd g)
  let F₀ : Lp ℂ 2 μ := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm T'
  have hF₀ : ∀ g : Lp ℂ 2 μ, inner ℂ F₀ g = L fun o => inner ℂ (q o) g := fun g =>
    InnerProductSpace.toDual_symm_apply
  let F₁ : X → ℂ := fun x => conj (F₀ x)
  have hF₁m : Measurable F₁ :=
    Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable F₀).measurable
  have hF₁ : ∀ g : X → ℂ, Bdd g → ∫ x, g x * F₁ x ∂μ = L fun o => ∫ x, g x * Q o x ∂μ := by
    intro g hg
    have h₁ : ∫ x, g x * F₁ x ∂μ = inner ℂ F₀ ((hg.memLp 2).toLp g) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hg.memLp (μ := μ) 2).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply]
    have h₂ : ∀ o, ∫ x, g x * Q o x ∂μ = inner ℂ (q o) ((hg.memLp 2).toLp g) := fun o => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hg.memLp (μ := μ) 2).coeFn_toLp,
        ((hQ o).star.memLp (μ := μ) 2).coeFn_toLp] with x hx hx'
      rw [hx, hx', RCLike.inner_apply, Complex.conj_conj]
    rw [h₁, hF₀]
    exact congrArg L (funext fun o => (h₂ o).symm)
  -- the function has absolute value at most one almost everywhere
  have hF₁i : Integrable F₁ μ := by
    have : MemLp F₁ 2 μ := (Lp.memLp F₀).star
    exact this.integrable (by norm_num)
  have hae : ∀ᵐ x ∂μ, ‖F₁ x‖ ≤ 1 := by
    refine ae_le_of_forall_setIntegral_le hF₁i.norm (integrable_const (1 : ℝ)) fun s hs _ => ?_
    let g : X → ℂ := s.indicator fun x => conj (F₁ x) / ‖F₁ x‖
    have hg₁ : ∀ x, ‖g x‖ ≤ s.indicator (fun _ => (1 : ℝ)) x := fun x => by
      by_cases hx : x ∈ s
      · simp only [g, Set.indicator_of_mem hx, norm_div, RCLike.norm_conj, Complex.norm_real,
          norm_norm]
        exact div_self_le_one _
      · simp [g, Set.indicator_of_notMem hx]
    have hg : Bdd g := by
      refine ⟨((Complex.continuous_conj.measurable.comp hF₁m).div
        (Complex.measurable_ofReal.comp hF₁m.norm)).indicator hs, fun x => (hg₁ x).trans ?_⟩
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) x
    have h₁ : ∫ x, g x * F₁ x ∂μ = ((∫ x in s, ‖F₁ x‖ ∂μ : ℝ) : ℂ) := by
      rw [← integral_indicator hs, ← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ s
      · simp only [g, Set.indicator_of_mem hx]
        rcases eq_or_ne (F₁ x) 0 with h₀ | h₀
        · simp [h₀]
        · have hn : (‖F₁ x‖ : ℂ) ≠ 0 := by simpa using h₀
          rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj', sq, mul_div_assoc, div_self hn,
            mul_one]
      · simp [g, Set.indicator_of_notMem hx]
    have h₂ : ‖∫ x, g x * F₁ x ∂μ‖ ≤ ∫ x in s, (1 : ℝ) ∂μ := by
      rw [hF₁ g hg]
      refine hL.norm_le fun o => ?_
      rw [← integral_indicator hs]
      refine norm_integral_le_of_norm_le ((integrable_const (1 : ℝ)).indicator hs)
        (.of_forall fun x => ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((hQ o).norm_le x)).trans (hg₁ x)
    rw [h₁, Complex.norm_real] at h₂
    exact (le_abs_self _).trans h₂
  -- change the function on a null set
  let N : Set X := {x | ‖F₁ x‖ ≤ 1}
  have hN : MeasurableSet N := measurableSet_le hF₁m.norm measurable_const
  refine ⟨N.indicator F₁, ⟨hF₁m.indicator hN, fun x => ?_⟩, fun g hg => ?_⟩
  · by_cases hx : x ∈ N
    · rw [Set.indicator_of_mem hx]
      exact hx
    · simp [Set.indicator_of_notMem hx]
  · rw [← hF₁ g hg]
    refine integral_congr_ae (hae.mono fun x hx => ?_)
    have : x ∈ N := hx
    simp only [Set.indicator_of_mem this]

end P0095
