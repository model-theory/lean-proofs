module

public import Formalized.P0095.JointAverages

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity

/-!
# P0095: lowering the degree

Let `F` be the dual function of a joint average at the position `b₀`, that is, the integral of
`F * g` is the joint average with the function `g` at `b₀`. Suppose that the joint average with an
eigenfunction `φ` at `b₀`, and with cubes of translates at the other positions, is bounded by the
absolute value of the integral of `φ`. Then the correlations of the functions
`P0095.cubeOf r F h h'` with arbitrary eigenfunctions, which may depend on `h` and `h'`, are bounded
by the averages `P0095.boxAvg μ r F H` (`P0095.expect_norm_integral_mul_pow_le`).

This is the step which lowers the degree of the uniformity seminorm in the method of joint
ergodicity of N. Frantzikinakis. Here it is stated for averages over arbitrary finite boxes `H`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ComplexConjugate BigOperators

universe u

namespace P0095

variable {K : Type u} [Field K] {X : Type*} [MeasurableSpace X] [AddAction K X]
  [MeasurableConstVAdd K X] {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd K X μ]
  {M : (K → ℂ) → ℂ} {L : (K × K → ℂ) → ℂ} {c : K → K → K} {B : Finset K} {f : K → X → ℂ}
  [DecidableEq K] {b₀ : K} {F : X → ℂ}

/-- The first half of the lowering step, for a fixed second tuple `h'`. -/
theorem expect_norm_integral_mul_pow_le_expect (hL : IsLimitMean M L) (hb₀ : b₀ ∈ B)
    (hf : ∀ b ∈ B, Bdd (f b)) (hF : Bdd F)
    (hdual : ∀ (t : K) (g : X → ℂ), Bdd g → ∫ x, F (t +ᵥ x) * g x ∂μ =
      jointAvg L μ c B (Function.update (fun b x => f b (t +ᵥ x)) b₀ g))
    (hbound : ∀ (r : ℕ) (h h'' : Tup K r) (φ : X → ℂ), (∃ ω : K → ℂ, IsEigen μ φ ω) →
      ‖jointAvg L μ c B (Function.update (fun b => cubeOf r (f b) h h'') b₀ φ)‖ ≤ ‖∫ x, φ x ∂μ‖)
    {r : ℕ} (hr : r ≠ 0) {H : Finset (Tup K r)} (hH : IsBox r H) (h' : Tup K r)
    {φ : Tup K r → X → ℂ} (hφ : ∀ h, ∃ ω : K → ℂ, IsEigen μ (φ h) ω) :
    (𝔼 h ∈ H, ‖∫ x, cubeOf r F h h' x * φ h x ∂μ‖ ^ 2) ^ 2 ^ r ≤
      𝔼 h ∈ H, 𝔼 h'' ∈ H,
        ‖∫ x, conj (cubeOf r F h h' x) * rest r (fun y => φ y x) h h'' ∂μ‖ := by
  have hf' : ∀ b ∈ B.erase b₀, Bdd (f b) := fun b hb => hf b (mem_of_mem_erase hb)
  have hφb : ∀ h, Bdd (φ h) := fun h => (hφ h).choose_spec.bdd
  let a : Tup K r → ℂ := fun h => conj (∫ x, cubeOf r F h h' x * φ h x ∂μ)
  have ha : ∀ h, ‖a h‖ ≤ 1 := fun h => by
    simpa [a] using ((hF.cubeOf h h').mul (hφb h)).norm_integral_le (μ := μ)
  -- the factors that do not have lower complexity, and the other factors
  let A : K × K → X → Tup K r → ℂ := fun p x h =>
    a h * (φ h ((p.2 * c p.1 b₀) +ᵥ x) *
      ∏ b ∈ B.erase b₀, f b (tupSum r h +ᵥ ((p.2 * c p.1 b) +ᵥ x)))
  let ψ : K × K → X → Tup K r → ℂ := fun p x h =>
    rest r (fun y => F (tupSum r y +ᵥ ((p.2 * c p.1 b₀) +ᵥ x))) h h'
  have hA : ∀ p h, Bdd fun x => A p x h := fun p h =>
    (Bdd.const (ha h)).mul (((hφb h).vadd _).mul
      (Bdd.prod fun b hb => ((hf' b hb).vadd _).vadd _))
  have hrest : ∀ h, Bdd fun x => rest r (fun y => F (tupSum r y +ᵥ x)) h h' := fun h =>
    Bdd.rest (fun y => hF.vadd (tupSum r y)) h h'
  have hψ : ∀ p h, Bdd fun x => ψ p x h := fun p h => (hrest h).vadd (p.2 * c p.1 b₀)
  have hlow : ∀ p x, IsLow r (ψ p x) := fun p x => isLow_rest r (fun y => hF.norm_le _) h'
  have hcube : ∀ p h h'', Bdd fun x => cube r (A p x) h h'' := fun p h h'' =>
    Bdd.cube (hA p) h h''
  have h₁ : ((𝔼 h ∈ H, ‖∫ x, cubeOf r F h h' x * φ h x ∂μ‖ ^ 2 : ℝ) : ℂ) =
      L fun p => ∫ x, 𝔼 h ∈ H, A p x h * ψ p x h ∂μ := by
    have e : ∀ p, ∫ x, 𝔼 h ∈ H, A p x h * ψ p x h ∂μ = 𝔼 h ∈ H, ∫ x, A p x h * ψ p x h ∂μ :=
      fun p => integral_expect H fun h _ => ((hA p h).mul (hψ p h)).integrable
    simp only [e]
    rw [hL.isMean_prod.expect fun h _ =>
      ⟨1, fun p => ((hA p h).mul (hψ p h)).norm_integral_le⟩, Complex.ofReal_expect]
    refine expect_congr rfl fun h _ => ?_
    have h₂ : ∫ x, cubeOf r F h h' x * φ h x ∂μ = jointAvg L μ c B (Function.update
        (fun b x => f b (tupSum r h +ᵥ x)) b₀
        fun x => rest r (fun y => F (tupSum r y +ᵥ x)) h h' * φ h x) := by
      rw [← hdual _ _ ((hrest h).mul (hφb h))]
      exact integral_congr_ae (.of_forall fun x => by
        change cubeOf r F h h' x * φ h x = _
        rw [cubeOf_eq_mul_rest, mul_assoc])
    calc ((‖∫ x, cubeOf r F h h' x * φ h x ∂μ‖ ^ 2 : ℝ) : ℂ)
        = a h * ∫ x, cubeOf r F h h' x * φ h x ∂μ := by
          rw [mul_comm, Complex.mul_conj']
          push_cast
          rfl
      _ = L fun p => ∫ x, A p x h * ψ p x h ∂μ := by
          rw [h₂, jointAvg_update hb₀, ← hL.isMean_prod.const_mul (a h) ⟨1, fun p =>
            ((((hrest h).mul (hφb h)).vadd (p.2 * c p.1 b₀)).mul (Bdd.prod fun b hb =>
              ((hf' b hb).vadd (tupSum r h)).vadd (p.2 * c p.1 b))).norm_integral_le⟩]
          refine congrArg L (funext fun p => ?_)
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun x => by
            simp only [A, ψ]
            ring)
  have h₃ : (L fun p => ∫ x, 𝔼 h ∈ H, 𝔼 h'' ∈ H, cube r (A p x) h h'' ∂μ) =
      𝔼 h ∈ H, 𝔼 h'' ∈ H, cube r a h h'' * jointAvg L μ c B (Function.update
        (fun b => cubeOf r (f b) h h'') b₀ fun x => cube r (fun y => φ y x) h h'') := by
    have e : ∀ p : K × K, ∫ x, 𝔼 h ∈ H, 𝔼 h'' ∈ H, cube r (A p x) h h'' ∂μ =
        𝔼 h ∈ H, 𝔼 h'' ∈ H, ∫ x, cube r (A p x) h h'' ∂μ := fun p => by
      rw [integral_expect H fun h _ => (Bdd.expect H fun h'' _ => hcube p h h'').integrable]
      exact expect_congr rfl fun h _ => integral_expect H fun h'' _ => (hcube p h h'').integrable
    simp only [e]
    have hb : ∀ h h'', IsBddFun fun p => ∫ x, cube r (A p x) h h'' ∂μ := fun h h'' =>
      ⟨1, fun p => (hcube p h h'').norm_integral_le⟩
    rw [hL.isMean_prod.expect fun h _ => ⟨1, fun p => ?_⟩]
    · refine expect_congr rfl fun h _ => ?_
      rw [hL.isMean_prod.expect fun h'' _ => hb h h'']
      refine expect_congr rfl fun h'' _ => ?_
      rw [jointAvg_update hb₀, ← hL.isMean_prod.const_mul (cube r a h h'') ⟨1, fun p =>
        (((Bdd.cube hφb h h'').vadd (p.2 * c p.1 b₀)).mul (Bdd.prod fun b hb =>
          ((hf' b hb).cubeOf h h'').vadd (p.2 * c p.1 b))).norm_integral_le⟩]
      refine congrArg L (funext fun p => ?_)
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by
        simp only [A, cube_mul, cube_prod]
        rfl)
    · rw [← integral_expect H fun h'' _ => (hcube p h h'').integrable]
      exact (Bdd.expect H fun h'' _ => hcube p h h'').norm_integral_le
  have h₄ := hL.isMean_prod.norm_integral_pow_le (μ := μ)
    (fun p => Bdd.expect H fun h _ => (hA p h).mul (hψ p h))
    (fun p => Bdd.expect H fun h _ => Bdd.expect H fun h'' _ => hcube p h h'') r fun p x =>
      norm_expect_mul_pow_le hr hH (A p x) (hlow p x)
  rw [← h₁, h₃, Complex.norm_real, Real.norm_of_nonneg (expect_nonneg fun _ _ => sq_nonneg _)]
    at h₄
  refine h₄.trans ((Complex.re_le_norm _).trans ((norm_expect_le _ _).trans
    (expect_le_expect fun h _ => (norm_expect_le _ _).trans (expect_le_expect fun h'' _ => ?_))))
  -- the estimate for a pair of tuples
  obtain ⟨ω, hω⟩ := hφ h
  obtain ⟨ω', hω'⟩ := exists_isEigen_rest hφ h h''
  have h₅ : ‖cube r a h h''‖ ≤ ‖∫ x, conj (cubeOf r F h h' x) * conj (φ h x) ∂μ‖ := by
    have e : ∫ x, conj (cubeOf r F h h' x) * conj (φ h x) ∂μ = a h := by
      simp only [a, ← integral_conj, map_mul]
    rw [e, cube_eq_mul_rest, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_rest_le r ha h h'')
  have h₆ : (fun x => cube r (fun y => φ y x) h h'') =
      fun x => φ h x * rest r (fun y => φ y x) h h'' := funext fun x => cube_eq_mul_rest r _ h h''
  rw [norm_mul]
  refine (mul_le_mul h₅ (hbound r h h'' _ (exists_isEigen_cube hφ h h'')) (norm_nonneg _)
    (norm_nonneg _)).trans ?_
  rw [h₆, mul_comm]
  exact hω.norm_integral_mul_le hω' fun x => conj (cubeOf r F h h' x)

/-- **The lowering step.** The correlations of the cubes of translates of a dual function `F` with
arbitrary eigenfunctions are bounded by the average of the integrals of these cubes. -/
theorem expect_norm_integral_mul_pow_le (hL : IsLimitMean M L) (hb₀ : b₀ ∈ B)
    (hf : ∀ b ∈ B, Bdd (f b)) (hF : Bdd F)
    (hdual : ∀ (t : K) (g : X → ℂ), Bdd g → ∫ x, F (t +ᵥ x) * g x ∂μ =
      jointAvg L μ c B (Function.update (fun b x => f b (t +ᵥ x)) b₀ g))
    (hbound : ∀ (r : ℕ) (h h'' : Tup K r) (φ : X → ℂ), (∃ ω : K → ℂ, IsEigen μ φ ω) →
      ‖jointAvg L μ c B (Function.update (fun b => cubeOf r (f b) h h'') b₀ φ)‖ ≤ ‖∫ x, φ x ∂μ‖)
    {r : ℕ} (hr : r ≠ 0) {H : Finset (Tup K r)} (hH : IsBox r H)
    {φ : Tup K r → Tup K r → X → ℂ} (hφ : ∀ h h', ∃ ω : K → ℂ, IsEigen μ (φ h h') ω) :
    (𝔼 h ∈ H, 𝔼 h' ∈ H, ‖∫ x, cubeOf r F h h' x * φ h h' x ∂μ‖ ^ 2) ^ 2 ^ (2 * r + 1) ≤
      boxAvg μ r F H := by
  have hφb : ∀ h h', Bdd (φ h h') := fun h h' => (hφ h h').choose_spec.bdd
  rw [expect_comm]
  refine (pow_expect_le H (fun h' _ => expect_nonneg fun h _ => sq_nonneg _) _).trans
    (expect_le hH.nonempty fun h' _ => ?_)
  set S := 𝔼 h ∈ H, ‖∫ x, cubeOf r F h h' x * φ h h' x ∂μ‖ ^ 2 with hS
  let E : Tup K r → Tup K r → ℝ := fun h h'' =>
    ‖∫ x, conj (cubeOf r F h h' x) * rest r (fun y => φ y h' x) h h'' ∂μ‖
  have hS₀ : 0 ≤ S := expect_nonneg fun h _ => sq_nonneg _
  have h₁ : S ^ 2 ^ r ≤ 𝔼 h'' ∈ H, 𝔼 h ∈ H, E h h'' := by
    rw [expect_comm]
    exact expect_norm_integral_mul_pow_le_expect hL hb₀ hf hF hdual hbound hr hH h'
      fun h => hφ h h'
  have h₂ : ∀ h'', (𝔼 h ∈ H, E h h'' ^ 2) ^ 2 ^ r ≤ boxAvg μ r F H := fun h'' =>
    expect_norm_integral_sq_pow_le hr hH hF h'
      (fun h => Bdd.rest (fun y => hφb y h') h h'') fun x =>
        isLow_rest r (fun y => (hφb y h').norm_le x) h''
  calc S ^ 2 ^ (2 * r + 1) = ((S ^ 2 ^ r) ^ 2) ^ 2 ^ r := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
    _ ≤ ((𝔼 h'' ∈ H, 𝔼 h ∈ H, E h h'') ^ 2) ^ 2 ^ r :=
        pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (pow_nonneg hS₀ _) h₁ 2) _
    _ ≤ (𝔼 h'' ∈ H, 𝔼 h ∈ H, E h h'' ^ 2) ^ 2 ^ r :=
        pow_le_pow_left₀ (sq_nonneg _) ((sq_expect_le H _).trans
          (expect_le_expect fun h'' _ => sq_expect_le H _)) _
    _ ≤ 𝔼 h'' ∈ H, (𝔼 h ∈ H, E h h'' ^ 2) ^ 2 ^ r :=
        pow_expect_le H (fun h'' _ => expect_nonneg fun h _ => sq_nonneg _) r
    _ ≤ boxAvg μ r F H := expect_le hH.nonempty fun h'' _ => h₂ h''

end P0095
