module

public import Formalized.P0095.Eigenvectors
public import Formalized.P0095.Systems
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Function.L2Space

import TauCeti.GroupTheory.Amenable.Abelian

/-!
# P0095: the inverse theorem for the second uniformity seminorm

Let a commutative group `K` act ergodically on a probability space `X`, and let `g` be a measurable
function on `X` with `‖g x‖ ≤ 1` for all `x`. If the translates of `g` are correlated with each
other on average, then `g` is correlated with an eigenfunction of the action. This is
`P0095.exists_isEigen_ge`; it is stated for finitely many functions at the same time, and the
averages are taken over one finite subset `Φ` of `K`.

The theorem is a quantitative form of the theorem of Koopman and von Neumann on the functions that
are orthogonal to all eigenfunctions. The proof applies `P0095.RankOne.exists_eigenvector_ge` to the
translation operators on the space of square integrable functions (`P0095.koopman`). The set `Φ` is
almost invariant under finitely many translations; there is such a set because commutative groups
are amenable.
-/

@[expose] public section

open MeasureTheory TensorProduct
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace P0095

open RankOne

/-- The complex conjugation is a conjugation of the space of square integrable functions. -/
theorem inner_star_star {X : Type*} [MeasurableSpace X] {μ : Measure X} (f g : Lp ℂ 2 μ) :
    ⟪star f, star g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star f, Lp.coeFn_star g] with x hf hg
  rw [hf, hg]
  simp [mul_comm]

variable {K X : Type*} [AddCommGroup K] [MeasurableSpace X] [AddAction K X]
  [MeasurableConstVAdd K X] {μ : Measure X}

/-- The translation of functions as a linear isometry of the space of square integrable functions:
the translate of `f` by `t` is the function `x ↦ f (t +ᵥ x)`. -/
noncomputable def koopman (μ : Measure X) [VAddInvariantMeasure K X μ] (t : K) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (t +ᵥ ·) (measurePreserving_vadd t μ)

section Invariant

variable [VAddInvariantMeasure K X μ]

/-- The values of the translate of a function. -/
theorem coeFn_koopman (t : K) (f : Lp ℂ 2 μ) : koopman μ t f =ᵐ[μ] fun x => f (t +ᵥ x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_vadd t μ)

/-- The translations are a representation of the group. -/
theorem koopman_add (s t : K) (f : Lp ℂ 2 μ) :
    koopman μ (s + t) f = koopman μ s (koopman μ t f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_koopman (s + t) f, coeFn_koopman s (koopman μ t f),
    (measurePreserving_vadd s μ).quasiMeasurePreserving.ae (coeFn_koopman t f)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, vadd_vadd, add_comm]

/-- The values of the translate of a given square integrable function. -/
theorem koopman_toLp {g : X → ℂ} (hg : MemLp g 2 μ) (t : K) :
    koopman μ t (hg.toLp g) =ᵐ[μ] fun x => g (t +ᵥ x) := by
  filter_upwards [coeFn_koopman t (hg.toLp g),
    (measurePreserving_vadd t μ).quasiMeasurePreserving.ae hg.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂]

/-- The inner product of two translates of a function. -/
theorem inner_koopman_koopman {g : X → ℂ} (hg : MemLp g 2 μ) (k k' : K) :
    ⟪koopman μ k' (hg.toLp g), koopman μ k (hg.toLp g)⟫_ℂ =
      ∫ x, g (k +ᵥ x) * conj (g (k' +ᵥ x)) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [koopman_toLp hg k, koopman_toLp hg k'] with x h₁ h₂
  rw [h₁, h₂]
  simp

end Invariant

/-- A common eigenvector of norm one of the translations is given by an eigenfunction. -/
theorem exists_isEigen_of_koopman [IsProbabilityMeasure μ] [ErgodicVAdd K X μ] {φ : Lp ℂ 2 μ}
    (hφ : ‖φ‖ = 1) (h : ∀ t : K, ∃ ω : ℂ, koopman μ t φ = ω • φ) :
    ∃ (ψ : X → ℂ) (ω : K → ℂ), IsEigen μ ψ ω ∧ φ =ᵐ[μ] ψ := by
  choose ω hω using h
  have hω₁ : ∀ t, ‖ω t‖ = 1 := fun t => by
    have h₁ := congrArg norm (hω t)
    rwa [LinearIsometry.norm_map, norm_smul, hφ, mul_one, eq_comm] at h₁
  have hvadd : ∀ t : K, ∀ᵐ x ∂μ, φ (t +ᵥ x) = ω t * φ x := fun t => by
    filter_upwards [coeFn_koopman t φ, Lp.coeFn_smul (ω t) φ] with x h₁ h₂
    rw [← h₁, hω, h₂]
    rfl
  have hmeas : Measurable φ := (Lp.stronglyMeasurable φ).measurable
  -- the absolute value is constant
  obtain ⟨c, hc⟩ := ae_eq_const_of_vadd (K := K) (μ := μ) (f := fun x => ((‖φ x‖ : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp hmeas.norm) fun t => by
      filter_upwards [hvadd t] with x hx
      rw [hx, norm_mul, hω₁, one_mul]
  have hae : ∀ᵐ x ∂μ, ‖φ x‖ = 1 := by
    obtain ⟨x₀, hx₀⟩ := hc.exists
    have h₁ : ∀ᵐ x ∂μ, ‖φ x‖ = ‖φ x₀‖ := hc.mono fun x hx => by
      exact_mod_cast hx.trans hx₀.symm
    have h₂ : (1 : ℂ) = ((‖φ x₀‖ ^ 2 : ℝ) : ℂ) := by
      have h₃ := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) φ
      rw [hφ, L2.inner_def] at h₃
      have h₄ : ∫ x, ⟪φ x, φ x⟫_ℂ ∂μ = ∫ _, ((‖φ x₀‖ ^ 2 : ℝ) : ℂ) ∂μ :=
        integral_congr_ae (h₁.mono fun x hx => by
          simp only [inner_self_eq_norm_sq_to_K, hx]
          push_cast
          rfl)
      rw [h₄, integral_const] at h₃
      simpa using h₃.symm
    have h₅ : ‖φ x₀‖ = 1 := by
      have h₆ : ‖φ x₀‖ ^ 2 = 1 := by exact_mod_cast h₂.symm
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h₆
    exact h₁.mono fun x hx => hx.trans h₅
  refine ⟨fun x => if ‖φ x‖ = 1 then φ x else 1, ω, ⟨?_, fun x => ?_, fun t => ?_⟩, ?_⟩
  · exact Measurable.ite (hmeas.norm (measurableSet_singleton 1)) hmeas measurable_const
  · by_cases h₁ : ‖φ x‖ = 1 <;> simp [h₁]
  · filter_upwards [hvadd t, hae, (measurePreserving_vadd t μ).quasiMeasurePreserving.ae hae]
      with x h₁ h₂ h₃
    rw [ite_eq_left h₂, ite_eq_left h₃, h₁]
  · filter_upwards [hae] with x hx
    rw [ite_eq_left hx]

open Finset in
/-- The square of the Hilbert-Schmidt norm of the average over a finite set as an average of
squares of integrals. -/
theorem norm_average_sq [VAddInvariantMeasure K X μ] {g : X → ℂ} (hg : MemLp g 2 μ)
    (Φ : Finset K) :
    ‖(#Φ : ℂ)⁻¹ • ∑ k ∈ Φ, koopman μ k (hg.toLp g) ⊗ₜ[ℂ] star (koopman μ k (hg.toLp g))‖ ^ 2 =
      𝔼 k ∈ Φ, 𝔼 k' ∈ Φ, ‖∫ x, g (k +ᵥ x) * conj (g (k' +ᵥ x)) ∂μ‖ ^ 2 := by
  set v := hg.toLp g with hv
  have h₁ : ∀ k k' : K, ⟪koopman μ k' v ⊗ₜ[ℂ] star (koopman μ k' v),
      koopman μ k v ⊗ₜ[ℂ] star (koopman μ k v)⟫_ℂ =
        ((‖∫ x, g (k +ᵥ x) * conj (g (k' +ᵥ x)) ∂μ‖ ^ 2 : ℝ) : ℂ) := fun k k' => by
    rw [TensorProduct.inner_tmul, inner_star_star, ← inner_conj_symm (koopman μ k v),
      RCLike.mul_conj, hv, inner_koopman_koopman]
    push_cast
    rfl
  have h₂ : ‖∑ k ∈ Φ, koopman μ k v ⊗ₜ[ℂ] star (koopman μ k v)‖ ^ 2 =
      ∑ k ∈ Φ, ∑ k' ∈ Φ, ‖∫ x, g (k +ᵥ x) * conj (g (k' +ᵥ x)) ∂μ‖ ^ 2 := by
    have h₃ : ((‖∑ k ∈ Φ, koopman μ k v ⊗ₜ[ℂ] star (koopman μ k v)‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k ∈ Φ, ∑ k' ∈ Φ, ‖∫ x, g (k +ᵥ x) * conj (g (k' +ᵥ x)) ∂μ‖ ^ 2 : ℝ) : ℂ) := by
      have h₄ := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
        (∑ k ∈ Φ, koopman μ k v ⊗ₜ[ℂ] star (koopman μ k v))
      push_cast
      refine h₄.symm.trans ?_
      simp only [inner_sum, sum_inner, h₁]
      push_cast
      rfl
    exact_mod_cast h₃
  rw [norm_smul, mul_pow, h₂, norm_inv, Complex.norm_natCast]
  simp only [Finset.expect_eq_sum_div_card, ← Finset.sum_div]
  field_simp

open Finset in
open scoped Pointwise in
/-- The inverse theorem for the second uniformity seminorm of an ergodic action of a commutative
group, for finitely many functions at the same time: there is a finite set `Φ` such that for each of
the functions `g` the average over `k` and `k'` in `Φ` of the squares of the absolute values of the
inner products of the translates of `g` by `k` and `k'` is, up to `η`, at most the square of the
absolute value of the inner product of `g` with some eigenfunction. -/
theorem exists_isEigen_ge [IsProbabilityMeasure μ] [ErgodicVAdd K X μ] {ι : Type*} (s : Finset ι)
    (g : ι → X → ℂ) (hg : ∀ j ∈ s, Bdd (g j)) {η : ℝ} (hη : 0 < η) :
    ∃ Φ : Finset K, Φ.Nonempty ∧ ∀ j ∈ s, ∃ (φ : X → ℂ) (ω : K → ℂ), IsEigen μ φ ω ∧
      𝔼 k ∈ Φ, 𝔼 k' ∈ Φ, ‖∫ x, g j (k +ᵥ x) * conj (g j (k' +ᵥ x)) ∂μ‖ ^ 2 ≤
        ‖∫ x, g j x * conj (φ x) ∂μ‖ ^ 2 + η := by
  classical
  obtain ⟨ε, hε, hε₁, hε₂⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ η / 6 :=
    ⟨min 1 (η / 6), lt_min one_pos (by positivity), min_le_left _ _, min_le_right _ _⟩
  -- one function
  have key : ∀ j ∈ s, ∃ c : K →₀ ℂ, ∃ (φ : X → ℂ) (ω : K → ℂ), IsEigen μ φ ω ∧
      ∀ Φ : Finset K, Φ.Nonempty → (∀ t ∈ c.support, (#(symmDiff (t +ᵥ Φ) Φ) : ℝ) ≤ ε * #Φ) →
        𝔼 k ∈ Φ, 𝔼 k' ∈ Φ, ‖∫ x, g j (k +ᵥ x) * conj (g j (k' +ᵥ x)) ∂μ‖ ^ 2 ≤
          ‖∫ x, g j x * conj (φ x) ∂μ‖ ^ 2 + η := by
    intro j hj
    have hL : MemLp (g j) 2 μ := (hg j hj).memLp 2
    set v := hL.toLp (g j) with hv
    have hv₁ : ‖v‖ ≤ 1 := by
      have h₁ : ∀ᵐ x ∂μ, ‖v x‖ ≤ 1 := hL.coeFn_toLp.mono fun x hx => by
        rw [hv, hx]
        exact (hg j hj).norm_le x
      simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one h₁
    set N : (K →₀ ℂ) → ℝ := fun c => ‖tens star (fun k => koopman μ k v) c‖ ^ 2 with hN
    set δ : ℝ := sInf (N '' {c | IsWeight c}) with hδ
    have hbdd : BddBelow (N '' {c | IsWeight c}) :=
      ⟨0, by rintro _ ⟨c, -, rfl⟩; exact sq_nonneg _⟩
    have h₁ : ∀ c, IsWeight c → δ ≤ N c := fun c hc => csInf_le hbdd ⟨c, hc, rfl⟩
    have h₂ : ∀ ε > 0, ∃ c, IsWeight c ∧ N c < δ + ε := fun ε hε => by
      obtain ⟨_, ⟨c, hc, rfl⟩, h⟩ := Real.lt_sInf_add_pos (s := N '' {c | IsWeight c})
        ⟨_, _, IsWeight.single (0 : K), rfl⟩ hε
      exact ⟨c, hc, h⟩
    obtain ⟨φ, ω, hφ, hφδ⟩ : ∃ (φ : X → ℂ) (ω : K → ℂ), IsEigen μ φ ω ∧
        δ ≤ ‖∫ x, g j x * conj (φ x) ∂μ‖ ^ 2 := by
      rcases le_or_gt δ 0 with h₀ | h₀
      · exact ⟨_, _, IsEigen.one, h₀.trans (sq_nonneg _)⟩
      obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := exists_eigenvector_ge koopman_add inner_star_star hv₁ h₀ h₁ h₂
      obtain ⟨ψ, ω, hψ, hae⟩ := exists_isEigen_of_koopman hφ hφ₁
      refine ⟨ψ, ω, hψ, hφ₂.trans_eq ?_⟩
      rw [L2.inner_def]
      congr 2
      refine integral_congr_ae ?_
      filter_upwards [hae, hL.coeFn_toLp] with x hx hx'
      rw [hx, hv, hx']
      simp
    obtain ⟨c, hc, hcδ⟩ := h₂ (η / 2) (by positivity)
    refine ⟨c, φ, ω, hφ, fun Φ hΦ h => ?_⟩
    have h₃ := norm_tens_average_le koopman_add inner_star_star hv₁ hc hΦ h
    have h₄ : ‖tens star (fun k => koopman μ k v) c‖ ≤ 1 :=
      hc.norm_linearCombination_le fun k => norm_tmul_conjugation_le inner_star_star
        ((LinearIsometry.norm_map _ _).trans_le hv₁)
    have h₅ := pow_le_pow_left₀ (norm_nonneg _) h₃ 2
    rw [hv, norm_average_sq hL Φ, ← hv] at h₅
    have h₆ : (‖tens star (fun k => koopman μ k v) c‖ + ε) ^ 2 ≤ N c + 3 * ε := by
      rw [hN]
      nlinarith
    linarith
  choose! c φ ω hφ h using key
  obtain ⟨Φ, hΦ, hΦ'⟩ := TauCeti.hasAddFoelnerSets_iff.1
    (TauCeti.HasAddFoelnerSets.of_addCommGroup K) (s.biUnion fun j => (c j).support) ε hε
  exact ⟨Φ, hΦ, fun j hj => ⟨φ j, ω j, hφ j hj, h j hj Φ hΦ fun t ht =>
    (hΦ' t (mem_biUnion.2 ⟨j, hj, ht⟩)).le⟩⟩

end P0095
