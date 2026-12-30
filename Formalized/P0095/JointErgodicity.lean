module

public import Formalized.P0095.Characters
public import Formalized.P0095.Lowering

import Formalized.P0095.Eigenfunctions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# P0095: joint ergodicity

Let the additive group of a field `K` act ergodically on a probability space `X`. Let `B` be a
finite subset of `K`, and let `f b`, for `b` in `B`, be bounded functions on `X`. The main result is
that the limit of the averages over `l` of the integrals of the products of the functions
`f b ((l / (u - b)) +ᵥ x)` over `b` in `B`, for `u` going to infinity, is the product of the
integrals of the functions `f b` (`P0095.jointAvg_eq_prod_integral`).

It suffices to show that the limit is zero if one of the functions has integral zero
(`P0095.jointAvg_eq_zero`). The proof is by induction on the number of the functions that are not
eigenfunctions.

* If at most the function with integral zero is not an eigenfunction, then the limit is computed
  directly (`P0095.jointAvg_eq_zero_of_isEigen`). For given `u`, the integral is a constant
  multiple of a character of `l`. If this character is not trivial, then its average over `l` is
  zero. If it is trivial for infinitely many `u`, then the eigenvalues of all eigenfunctions are
  trivial (`P0095.eq_one_of_prod_eq_one`). So the eigenfunctions are almost everywhere constant, and
  the integral is zero.
* Otherwise let `F` be the dual function at another position `b₀` where the function is not an
  eigenfunction. By the induction hypothesis `F` is orthogonal to all eigenfunctions. The lowering
  step and the inverse theorem for the averages over boxes show that the averages of the cubes of
  translates of `F` can be made arbitrarily small, for every number of variables
  (`P0095.isNull_of_dual`). As they bound the joint average with the conjugate of `F` at `b₀`, the
  integral of the square of the absolute value of `F` is zero.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ComplexConjugate BigOperators

universe u

namespace P0095

/-! ### Null functions -/

section Null

variable {K : Type u} [AddCommGroup K] {X : Type*} [MeasurableSpace X] [AddAction K X]
  {μ : Measure X}

/-- The averages of the integrals of the cubes of translates of `F`, for `r` variables, can be made
arbitrarily small. -/
def IsNull (K : Type u) [AddCommGroup K] {X : Type*} [MeasurableSpace X] [AddAction K X]
    (μ : Measure X) (r : ℕ) (F : X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : Finset (Tup K r), IsBox r H ∧ boxAvg μ r F H ≤ ε

/-- The average for `r + 1` variables, in terms of the cubes for `r` variables. -/
theorem boxAvg_succ (r : ℕ) (F : X → ℂ) (Φ : Finset K) (H : Finset (Tup K r)) :
    boxAvg μ (r + 1) F (Φ ×ˢ H) = 𝔼 h ∈ H, 𝔼 h' ∈ H, 𝔼 k ∈ Φ, 𝔼 k' ∈ Φ,
      ‖∫ x, cubeOf r F h h' (k +ᵥ x) * conj (cubeOf r F h h' (k' +ᵥ x)) ∂μ‖ ^ 2 := by
  unfold boxAvg
  rw [expect_product, expect_comm]
  refine expect_congr rfl fun h _ => Eq.trans ?_ (expect_comm _ _ _)
  refine expect_congr rfl fun k _ => ?_
  rw [expect_product, expect_comm]
  simp only [cubeOf_succ]

variable [MeasurableConstVAdd K X] [IsProbabilityMeasure μ] [ErgodicVAdd K X μ]

/-- If the correlations of the cubes of translates of `F` with eigenfunctions can be made
arbitrarily small for `r` variables, then `F` is null for `r + 1` variables. -/
theorem isNull_succ {F : X → ℂ} (hF : Bdd F) {r : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ H : Finset (Tup K r), IsBox r H ∧
      ∀ φ : Tup K r → Tup K r → X → ℂ, (∀ h h', ∃ ω : K → ℂ, IsEigen μ (φ h h') ω) →
        𝔼 h ∈ H, 𝔼 h' ∈ H, ‖∫ x, cubeOf r F h h' x * φ h h' x ∂μ‖ ^ 2 ≤ ε) :
    IsNull K μ (r + 1) F := by
  classical
  intro ε hε
  obtain ⟨H, hH, hle⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨Φ, hΦ, hE⟩ := exists_isEigen_ge (K := K) (μ := μ) (H ×ˢ H) (fun j => cubeOf r F j.1 j.2)
    (fun j _ => hF.cubeOf j.1 j.2) (half_pos hε)
  have hE' : ∀ h h' : Tup K r, ∃ φ : X → ℂ, (∃ ω : K → ℂ, IsEigen μ φ ω) ∧ (h ∈ H → h' ∈ H →
      𝔼 k ∈ Φ, 𝔼 k' ∈ Φ, ‖∫ x, cubeOf r F h h' (k +ᵥ x) * conj (cubeOf r F h h' (k' +ᵥ x)) ∂μ‖ ^ 2
        ≤ ‖∫ x, cubeOf r F h h' x * φ x ∂μ‖ ^ 2 + ε / 2) := fun h h' => by
    by_cases hm : h ∈ H ∧ h' ∈ H
    · obtain ⟨φ, ω, hφ, hφle⟩ := hE (h, h') (mem_product.2 hm)
      exact ⟨_, ⟨_, hφ.star⟩, fun _ _ => hφle⟩
    · exact ⟨_, ⟨_, .one⟩, fun h₁ h₂ => (hm ⟨h₁, h₂⟩).elim⟩
  choose φ hφ hφle using hE'
  refine ⟨Φ ×ˢ H, ⟨Φ, hΦ, H, hH, rfl⟩, ?_⟩
  calc boxAvg μ (r + 1) F (Φ ×ˢ H)
      ≤ 𝔼 h ∈ H, 𝔼 h' ∈ H, (‖∫ x, cubeOf r F h h' x * φ h h' x ∂μ‖ ^ 2 + ε / 2) := by
        rw [boxAvg_succ]
        exact expect_le_expect fun h hh => expect_le_expect fun h' hh' => hφle h h' hh hh'
    _ = 𝔼 h ∈ H, 𝔼 h' ∈ H, ‖∫ x, cubeOf r F h h' x * φ h h' x ∂μ‖ ^ 2 + ε / 2 := by
        simp only [expect_add_distrib, expect_const hH.nonempty]
    _ ≤ ε := by linarith [hle φ hφ]

end Null

/-! ### The dual function is null -/

section Dual

variable {K : Type u} [Field K] {X : Type*} [MeasurableSpace X] [AddAction K X]
  [MeasurableConstVAdd K X] {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd K X μ]
  {M : (K → ℂ) → ℂ} {L : (K × K → ℂ) → ℂ} {c : K → K → K} {B : Finset K} {f : K → X → ℂ}
  [DecidableEq K] {b₀ : K} {F : X → ℂ}

/-- If a dual function is orthogonal to all eigenfunctions, and if the joint averages with an
eigenfunction at `b₀` are bounded by the integral of this eigenfunction, then the dual function is
null for every positive number of variables. -/
theorem isNull_of_dual (hL : IsLimitMean M L) (hb₀ : b₀ ∈ B)
    (hf : ∀ b ∈ B, Bdd (f b)) (hF : Bdd F)
    (hdual : ∀ (t : K) (g : X → ℂ), Bdd g → ∫ x, F (t +ᵥ x) * g x ∂μ =
      jointAvg L μ c B (Function.update (fun b x => f b (t +ᵥ x)) b₀ g))
    (hbound : ∀ (r : ℕ) (h h'' : Tup K r) (φ : X → ℂ), (∃ ω : K → ℂ, IsEigen μ φ ω) →
      ‖jointAvg L μ c B (Function.update (fun b => cubeOf r (f b) h h'') b₀ φ)‖ ≤ ‖∫ x, φ x ∂μ‖)
    (hzero : ∀ φ : X → ℂ, (∃ ω : K → ℂ, IsEigen μ φ ω) → ∫ x, F x * φ x ∂μ = 0) :
    ∀ r : ℕ, IsNull K μ (r + 1) F
  | 0 => isNull_succ hF fun ε hε => ⟨{PUnit.unit}, rfl, fun φ hφ => by
      simp only [cubeOf_zero, expect_singleton, hzero _ (hφ _ _)]
      simpa using hε.le⟩
  | r + 1 => isNull_succ hF fun ε hε => by
      obtain ⟨H, hH, hle⟩ := isNull_of_dual hL hb₀ hf hF hdual hbound hzero r
        (ε ^ 2 ^ (2 * (r + 1) + 1)) (by positivity)
      refine ⟨H, hH, fun φ hφ => ?_⟩
      exact (pow_le_pow_iff_left₀
        (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) hε.le (by positivity)).1
        ((expect_norm_integral_mul_pow_le hL hb₀ hf hF hdual hbound r.succ_ne_zero hH hφ).trans
          hle)

end Dual

/-! ### Eigenvalues are characters -/

section Character

variable {K : Type*} [AddCommGroup K] {X : Type*} [MeasurableSpace X] [AddAction K X]
  {μ : Measure X} {φ : X → ℂ} {ω : K → ℂ}

theorem IsEigen.ne_zero (h : IsEigen μ φ ω) (x : X) : φ x ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [h.norm_eq]; exact one_ne_zero)

variable [IsProbabilityMeasure μ]

theorem IsEigen.eigenvalue_zero (h : IsEigen μ φ ω) : ω 0 = 1 := by
  obtain ⟨x, hx⟩ := (h.vadd 0).exists
  rw [zero_vadd] at hx
  exact mul_right_cancel₀ (h.ne_zero x) (by rw [one_mul, ← hx])

theorem IsEigen.eigenvalue_add [MeasurableConstVAdd K X] [VAddInvariantMeasure K X μ]
    (h : IsEigen μ φ ω) (s t : K) : ω (s + t) = ω s * ω t := by
  obtain ⟨x, h₁, h₂, h₃⟩ := ((h.vadd (s + t)).and ((h.vadd t).and
    ((measurePreserving_vadd t μ).quasiMeasurePreserving.ae (h.vadd s)))).exists
  refine mul_right_cancel₀ (h.ne_zero x) ?_
  rw [← h₁, add_vadd, h₃, h₂, mul_assoc]

end Character

/-! ### The induction -/

section Joint

variable {K : Type u} [Field K] {X : Type*} [MeasurableSpace X] [AddAction K X]
  [MeasurableConstVAdd K X] {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd K X μ]
  {M : (K → ℂ) → ℂ} {L : (K × K → ℂ) → ℂ} {B : Finset K} {f : K → X → ℂ}

/-- The joint average is zero if the function at `b₀` has integral zero and all other functions are
eigenfunctions. -/
theorem jointAvg_eq_zero_of_isEigen [DecidableEq K] (hL : IsLimitMean M L) {b₀ : K} (hb₀ : b₀ ∈ B)
    (hf₀ : Bdd (f b₀)) (hint : ∫ x, f b₀ x ∂μ = 0) {ω : K → K → ℂ}
    (hω : ∀ b ∈ B.erase b₀, IsEigen μ (f b) (ω b)) :
    jointAvg L μ (fun u b => (u - b)⁻¹) B f = 0 := by
  have hf : ∀ b ∈ B, Bdd (f b) := fun b hb => by
    rcases eq_or_ne b b₀ with rfl | hne
    · exact hf₀
    · exact (hω b (mem_erase.2 ⟨hne, hb⟩)).bdd
  -- the product of the eigenfunctions
  let P : X → ℂ := fun x => ∏ b ∈ B.erase b₀, f b x
  let ωP : K → ℂ := fun t => ∏ b ∈ B.erase b₀, ω b t
  have hP : IsEigen μ P ωP := IsEigen.prod hω
  let C : ℂ := ∫ x, f b₀ x * P x ∂μ
  -- the value of the integral for fixed `u` and `l`
  let ω' : K → K → ℂ := Function.update ω b₀ fun t => ωP (-t)
  have hω'e : ∀ b ∈ B.erase b₀, ω' b = ω b := fun b hb =>
    Function.update_of_ne (ne_of_mem_erase hb) _ _
  have h₁ : ∀ p : K × K, ∫ x, ∏ b ∈ B, f b ((p.2 * (p.1 - b)⁻¹) +ᵥ x) ∂μ =
      (∏ b ∈ B, ω' b (p.2 * (p.1 - b)⁻¹)) * C := fun p => by
    let t : K → K := fun b => p.2 * (p.1 - b)⁻¹
    have e₁ : ∫ x, f b₀ (t b₀ +ᵥ x) * P x ∂μ = ωP (-t b₀) * C := by
      rw [← integral_vadd_eq_self (fun x => f b₀ (t b₀ +ᵥ x) * P x) (g := -t b₀),
        ← integral_const_mul]
      refine integral_congr_ae ((hP.vadd (-t b₀)).mono fun x hx => ?_)
      change f b₀ (t b₀ +ᵥ (-t b₀ +ᵥ x)) * P (-t b₀ +ᵥ x) = _
      rw [vadd_neg_vadd, hx]
      ring
    have e₂ : ∫ x, ∏ b ∈ B, f b (t b +ᵥ x) ∂μ =
        (∏ b ∈ B.erase b₀, ω b (t b)) * ∫ x, f b₀ (t b₀ +ᵥ x) * P x ∂μ := by
      rw [← integral_const_mul]
      have hae : ∀ᵐ x ∂μ, ∀ b ∈ B.erase b₀, f b (t b +ᵥ x) = ω b (t b) * f b x :=
        (Finset.eventually_all _).2 fun b hb => (hω b hb).vadd (t b)
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      change ∏ b ∈ B, f b (t b +ᵥ x) = _
      rw [← mul_prod_erase B _ hb₀, prod_congr rfl hx, prod_mul_distrib]
      ring
    change ∫ x, ∏ b ∈ B, f b (t b +ᵥ x) ∂μ = (∏ b ∈ B, ω' b (t b)) * C
    have e₃ : ∏ b ∈ B.erase b₀, ω' b (t b) = ∏ b ∈ B.erase b₀, ω b (t b) :=
      prod_congr rfl fun b hb => by rw [hω'e b hb]
    rw [e₂, e₁, ← mul_prod_erase B _ hb₀, e₃]
    simp only [ω', Function.update_self]
    ring
  have hω'₀ : ∀ b ∈ B, ω' b 0 = 1 := fun b hb => by
    rcases eq_or_ne b b₀ with rfl | hne
    · simp only [ω', Function.update_self, neg_zero]
      exact hP.eigenvalue_zero
    · have hb' := mem_erase.2 ⟨hne, hb⟩
      rw [hω'e b hb']
      exact (hω b hb').eigenvalue_zero
  have hω'a : ∀ b ∈ B, ∀ s t, ω' b (s + t) = ω' b s * ω' b t := fun b hb s t => by
    rcases eq_or_ne b b₀ with rfl | hne
    · simp only [ω', Function.update_self, neg_add]
      exact hP.eigenvalue_add _ _
    · have hb' := mem_erase.2 ⟨hne, hb⟩
      rw [hω'e b hb']
      exact (hω b hb').eigenvalue_add s t
  by_cases hC : C = 0
  · unfold jointAvg
    simp only [h₁, hC, mul_zero]
    exact hL.isMean_prod.const 0
  -- the character is trivial for finitely many `u` only
  have hfin : {u | ∀ l, ∏ b ∈ B, ω' b (l * (u - b)⁻¹) = 1}.Finite := by
    by_contra hinf
    obtain ⟨U, hU, hUc⟩ := (Set.Infinite.sdiff hinf B.finite_toSet).exists_subset_card_eq #B
    have htriv := eq_one_of_prod_eq_one B U
      (Finset.disjoint_left.2 fun b hb hbU => (hU hbU).2 hb) hUc.ge ω' hω'₀ hω'a
      fun u hu l => by
        simp only [div_eq_mul_inv]
        exact (hU hu).1 l
    obtain ⟨c, -, hc⟩ := hP.ae_eq_const fun t => prod_eq_one fun b hb => by
      rw [← hω'e b hb]
      exact htriv b (mem_of_mem_erase hb) t
    refine hC ?_
    calc C = ∫ x, f b₀ x * c ∂μ := integral_congr_ae (hc.mono fun x hx => by
          change f b₀ x * P x = _
          rw [hx])
      _ = 0 := by rw [integral_mul_const, hint, zero_mul]
  have hbd : IsBddFun fun p : K × K => ∫ x, ∏ b ∈ B, f b ((p.2 * (p.1 - b)⁻¹) +ᵥ x) ∂μ :=
    ⟨1, fun p => (bdd_prod_vadd hf fun b => p.2 * (p.1 - b)⁻¹).norm_integral_le⟩
  refine (hL.congr hbd (a' := fun _ => 0) ⟨0, fun _ => by simp⟩
    (hfin.subset fun u hu l => ?_)).trans (hL.isMean_prod.const 0)
  -- the mean of a nontrivial character is zero
  by_contra hne
  refine hu ?_
  let a : K → ℂ := fun k => ∫ x, ∏ b ∈ B, f b ((k * (u - b)⁻¹) +ᵥ x) ∂μ
  have ha : IsBddFun a := ⟨1, fun k =>
    (bdd_prod_vadd hf fun b => k * (u - b)⁻¹).norm_integral_le⟩
  have h₂ : ∀ k, a (k + l) = (∏ b ∈ B, ω' b (l * (u - b)⁻¹)) * a k := fun k => by
    simp only [a]
    rw [h₁ (u, k + l), h₁ (u, k), ← mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun b hb => ?_
    change ω' b ((k + l) * (u - b)⁻¹) = _
    rw [add_mul, hω'a b hb, mul_comm]
  have h₃ := hL.shift ha l
  simp only [h₂] at h₃
  rw [hL.isMean.const_mul _ ha] at h₃
  have h₄ : M a = 0 := by
    by_contra h₀
    exact hne (mul_right_cancel₀ h₀ (by rw [one_mul]; exact h₃))
  exact h₄.trans (hL.isMean.const 0).symm

/-- The joint average is zero if one of the functions has integral zero, and if the functions at the
positions outside of a finite set `S` are eigenfunctions. The proof is by induction on `S`. -/
theorem jointAvg_eq_zero_aux [DecidableEq K] (hL : IsLimitMean M L) (S : Finset K) :
    ∀ (f : K → X → ℂ) (_ : ∀ b ∈ B, Bdd (f b))
      (_ : ∀ b ∈ B, b ∉ S → ∃ ω : K → ℂ, IsEigen μ (f b) ω) {c₀ : K} (_ : c₀ ∈ B)
      (_ : ∫ x, f c₀ x ∂μ = 0), jointAvg L μ (fun u b => (u - b)⁻¹) B f = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
  intro f hf hfS c₀ hc₀ hint
  by_cases hS : ∃ b₀ ∈ S, b₀ ∈ B ∧ b₀ ≠ c₀
  swap
  · have h₁ : ∀ b ∈ B.erase c₀, ∃ ω : K → ℂ, IsEigen μ (f b) ω := fun b hb =>
      hfS b (mem_of_mem_erase hb) fun hbS =>
        hS ⟨b, hbS, mem_of_mem_erase hb, ne_of_mem_erase hb⟩
    choose! ω hω using h₁
    exact jointAvg_eq_zero_of_isEigen hL hc₀ (hf c₀ hc₀) hint hω
  obtain ⟨b₀, hb₀S, hb₀, hne⟩ := hS
  have ih' := ih (S.erase b₀) (erase_ssubset hb₀S)
  -- the dual function at `b₀`
  obtain ⟨F, hF, hdual⟩ := exists_dual_jointAvg (μ := μ) (c := fun u b => (u - b)⁻¹) hL hb₀ hf
  -- the induction hypothesis applies if the function at `b₀` is replaced by an eigenfunction
  have hupd : ∀ (f' : K → X → ℂ) (φ : X → ℂ), (∀ b ∈ B, Bdd (f' b)) →
      (∀ b ∈ B, b ∉ S → ∃ ω : K → ℂ, IsEigen μ (f' b) ω) → (∃ ω : K → ℂ, IsEigen μ φ ω) →
      (∀ b ∈ B, Bdd (Function.update f' b₀ φ b)) ∧
        ∀ b ∈ B, b ∉ S.erase b₀ → ∃ ω : K → ℂ, IsEigen μ (Function.update f' b₀ φ b) ω := by
    intro f' φ h₁ h₂ h₃
    refine ⟨fun b hb => ?_, fun b hb hbS => ?_⟩
    · rcases eq_or_ne b b₀ with rfl | hb'
      · rw [Function.update_self]
        exact h₃.choose_spec.bdd
      · rw [Function.update_of_ne hb']
        exact h₁ b hb
    · rcases eq_or_ne b b₀ with rfl | hb'
      · rw [Function.update_self]
        exact h₃
      · rw [Function.update_of_ne hb']
        exact h₂ b hb fun h => hbS (mem_erase.2 ⟨hb', h⟩)
  have hzero : ∀ φ : X → ℂ, (∃ ω : K → ℂ, IsEigen μ φ ω) → ∫ x, F x * φ x ∂μ = 0 := by
    intro φ hφ
    have h₁ := hdual 0 φ hφ.choose_spec.bdd
    simp only [zero_vadd] at h₁
    obtain ⟨h₂, h₃⟩ := hupd f φ hf hfS hφ
    rw [h₁]
    exact ih' _ h₂ h₃ hc₀ (by rw [Function.update_of_ne hne.symm]; exact hint)
  have hbound : ∀ (r : ℕ) (h h'' : Tup K r) (φ : X → ℂ), (∃ ω : K → ℂ, IsEigen μ φ ω) →
      ‖jointAvg L μ (fun u b => (u - b)⁻¹) B
        (Function.update (fun b => cubeOf r (f b) h h'') b₀ φ)‖ ≤ ‖∫ x, φ x ∂μ‖ := by
    intro r h h'' φ hφ
    obtain ⟨h₂, h₃⟩ := hupd (fun b => cubeOf r (f b) h h'') φ
      (fun b hb => (hf b hb).cubeOf h h'')
      (fun b hb hbS => exists_isEigen_cubeOf (hfS b hb hbS) h h'') hφ
    by_cases h₀ : ∫ x, φ x ∂μ = 0
    · rw [ih' _ h₂ h₃ hb₀ (by rw [Function.update_self]; exact h₀), h₀]
    · obtain ⟨ω, hω⟩ := hφ
      obtain ⟨c, hc, hae⟩ := hω.ae_eq_const (hω.eq_one_of_integral_ne_zero h₀)
      rw [integral_congr_ae hae]
      simpa [hc] using norm_jointAvg_le hL h₂
  have hnull := isNull_of_dual hL hb₀ hf hF hdual hbound hzero
  -- the dual function vanishes almost everywhere
  have h₁ : ∫ x, F x * conj (F x) ∂μ = 0 := by
    have h₂ := hdual 0 _ hF.star
    simp only [zero_vadd] at h₂
    rw [h₂]
    have hb : ∀ b ∈ B, Bdd (Function.update f b₀ (fun x => conj (F x)) b) := fun b hb => by
      rcases eq_or_ne b b₀ with rfl | hb'
      · rw [Function.update_self]
        exact hF.star
      · rw [Function.update_of_ne hb']
        exact hf b hb
    obtain ⟨l, hl⟩ : ∃ l, (B.erase b₀).toList = l := ⟨_, rfl⟩
    have hl₀ : l ≠ [] := by
      rw [← hl, Ne, toList_eq_nil]
      exact ne_empty_of_mem (mem_erase.2 ⟨hne.symm, hc₀⟩)
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.2 hl₀).ne'
    have hnl : IsNull K μ l.length F := hr ▸ hnull r
    have h₃ : ‖jointAvg L μ (fun u b => (u - b)⁻¹) B
        (Function.update f b₀ fun x => conj (F x))‖ ^ 2 ^ (l.length + 1) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨H, hH, hle⟩ := hnl ε hε
      have h₄ := norm_jointAvg_pow_le (μ := μ) hL
        (fun u => inv_injective.comp (sub_right_injective (b := u))) hb₀ hb hl hl₀ hH
      rw [Function.update_self, boxAvg_conj] at h₄
      rw [zero_add]
      exact h₄.trans hle
    exact norm_eq_zero.1 (pow_eq_zero_iff (by positivity) |>.1 (le_antisymm h₃ (by positivity)))
  have h₂ : ∀ᵐ x ∂μ, F x = 0 := by
    have e : ∫ x, F x * conj (F x) ∂μ = ((∫ x, ‖F x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun x => by
        change F x * conj (F x) = _
        rw [Complex.mul_conj']
        push_cast
        rfl)
    rw [e, Complex.ofReal_eq_zero, integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)] at h₁
    · exact h₁.mono fun x hx => by simpa using hx
    · exact Integrable.of_bound (hF.measurable.norm.pow_const 2).aestronglyMeasurable 1
        (.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ (norm_nonneg _) (hF.norm_le x))
  have h₃ := hdual 0 (f b₀) (hf b₀ hb₀)
  simp only [zero_vadd] at h₃
  rw [show Function.update (fun b x => f b x) b₀ (f b₀) = f from Function.update_eq_self b₀ f] at h₃
  rw [← h₃]
  calc ∫ x, F x * f b₀ x ∂μ = ∫ x, (0 : ℂ) ∂μ := integral_congr_ae (h₂.mono fun x hx => by
        change F x * f b₀ x = 0
        rw [hx, zero_mul])
    _ = 0 := integral_zero _ _

/-- The joint average is zero if one of the functions has integral zero. -/
theorem jointAvg_eq_zero (hL : IsLimitMean M L) (hf : ∀ b ∈ B, Bdd (f b)) {c₀ : K} (hc₀ : c₀ ∈ B)
    (hint : ∫ x, f c₀ x ∂μ = 0) : jointAvg L μ (fun u b => (u - b)⁻¹) B f = 0 := by
  classical
  exact jointAvg_eq_zero_aux hL B f hf (fun b hb hb' => (hb' hb).elim) hc₀ hint

/-- **Joint ergodicity.** The joint average is the product of the integrals of the functions. -/
theorem jointAvg_eq_prod_integral (hL : IsLimitMean M L) (hf : ∀ b ∈ B, Bdd (f b)) :
    jointAvg L μ (fun u b => (u - b)⁻¹) B f = ∏ b ∈ B, ∫ x, f b x ∂μ := by
  classical
  -- replace the functions by constants, one after the other
  suffices h : ∀ (S : Finset K) (f : K → X → ℂ) (_ : ∀ b ∈ B, Bdd (f b))
      (_ : ∀ b ∈ B, b ∉ S → ∃ c : ℂ, f b = fun _ => c),
      jointAvg L μ (fun u b => (u - b)⁻¹) B f = ∏ b ∈ B, ∫ x, f b x ∂μ from
    h B f hf fun b hb hb' => (hb' hb).elim
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro f hf hc
    choose! c hc using fun b hb => hc b hb (notMem_empty b)
    have h₁ : ∀ p : K × K, ∫ x, ∏ b ∈ B, f b ((p.2 * (p.1 - b)⁻¹) +ᵥ x) ∂μ = ∏ b ∈ B, c b :=
      fun p => by
        have : ∀ x, ∏ b ∈ B, f b ((p.2 * (p.1 - b)⁻¹) +ᵥ x) = ∏ b ∈ B, c b := fun x =>
          prod_congr rfl fun b hb => by rw [hc b hb]
        simp [this]
    unfold jointAvg
    simp only [h₁]
    rw [hL.isMean_prod.const]
    exact prod_congr rfl fun b hb => by simp [hc b hb]
  | insert b₀ S hb₀S ih =>
    intro f hf hfS
    by_cases hb₀ : b₀ ∈ B
    swap
    · exact ih f hf fun b hb hbS => hfS b hb fun h =>
        (mem_insert.1 h).elim (fun h => hb₀ (h ▸ hb)) hbS
    set c := ∫ x, f b₀ x ∂μ with hc
    have hc₁ : ‖c‖ ≤ 1 := (hf b₀ hb₀).norm_integral_le
    let g : X → ℂ := fun x => (f b₀ x - c) / 2
    have hg : Bdd g := ⟨((hf b₀ hb₀).measurable.sub_const c).div_const 2, fun x => by
      simp only [g]
      rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
      linarith [norm_sub_le (f b₀ x) c, (hf b₀ hb₀).norm_le x]⟩
    have hg₀ : ∫ x, g x ∂μ = 0 := by
      simp only [g]
      rw [integral_div, integral_sub (hf b₀ hb₀).integrable (integrable_const c)]
      simp [hc]
    have hbdd : ∀ {g' : X → ℂ}, Bdd g' → ∀ b ∈ B, Bdd (Function.update f b₀ g' b) :=
      fun {g'} hg' b hb => by
        rcases eq_or_ne b b₀ with rfl | hb'
        · rw [Function.update_self]
          exact hg'
        · rw [Function.update_of_ne hb']
          exact hf b hb
    have h₁ : jointAvg L μ (fun u b => (u - b)⁻¹) B f =
        jointAvg L μ (fun u b => (u - b)⁻¹) B (Function.update f b₀ fun _ => c) +
          2 * jointAvg L μ (fun u b => (u - b)⁻¹) B (Function.update f b₀ g) := by
      have hQ : ∀ p : K × K, Bdd fun x =>
          ∏ b ∈ B.erase b₀, f b ((p.2 * (p.1 - b)⁻¹) +ᵥ x) := fun p =>
        bdd_prod_vadd (fun b hb => hf b (mem_of_mem_erase hb)) fun b => p.2 * (p.1 - b)⁻¹
      have hi₁ : ∀ p : K × K, Bdd fun x =>
          c * ∏ b ∈ B.erase b₀, f b ((p.2 * (p.1 - b)⁻¹) +ᵥ x) := fun p =>
        (Bdd.const hc₁).mul (hQ p)
      have hi₂ : ∀ p : K × K, Bdd fun x => g ((p.2 * (p.1 - b₀)⁻¹) +ᵥ x) *
          ∏ b ∈ B.erase b₀, f b ((p.2 * (p.1 - b)⁻¹) +ᵥ x) := fun p =>
        (hg.vadd _).mul (hQ p)
      have hB₂ : IsBddFun fun p : K × K => ∫ x, g ((p.2 * (p.1 - b₀)⁻¹) +ᵥ x) *
          ∏ b ∈ B.erase b₀, f b ((p.2 * (p.1 - b)⁻¹) +ᵥ x) ∂μ :=
        ⟨1, fun p => (hi₂ p).norm_integral_le⟩
      rw [jointAvg_eq hb₀, jointAvg_update hb₀, jointAvg_update hb₀,
        ← hL.isMean_prod.const_mul 2 hB₂,
        ← hL.isMean_prod.add ⟨1, fun p => (hi₁ p).norm_integral_le⟩ (hB₂.const_mul 2)]
      refine congrArg L (funext fun p => ?_)
      rw [← integral_const_mul,
        ← integral_add (hi₁ p).integrable ((hi₂ p).integrable.const_mul 2)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [g]
      ring
    rw [h₁, jointAvg_eq_zero hL (hbdd hg) hb₀ (by rw [Function.update_self]; exact hg₀), mul_zero,
      add_zero, ih _ (hbdd (Bdd.const hc₁)) fun b hb hbS => ?_]
    · refine prod_congr rfl fun b _ => ?_
      rcases eq_or_ne b b₀ with rfl | hb'
      · rw [Function.update_self]
        simp [hc]
      · rw [Function.update_of_ne hb']
    · rcases eq_or_ne b b₀ with rfl | hb'
      · exact ⟨c, Function.update_self _ _ _⟩
      · rw [Function.update_of_ne hb']
        exact hfS b hb fun h => (mem_insert.1 h).elim hb' hbS

end Joint

end P0095
