module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# P0095: bounded functions and eigenfunctions on a measure preserving system

The cutting theorem is proved with ergodic theory for actions of the additive group of a field `K`
on a probability space `X`. This file fixes the functions on `X` that are used:

* `P0095.Bdd f`: the function `f : X → ℂ` is measurable and `‖f x‖ ≤ 1` for all `x`;
* `P0095.IsEigen μ φ ω`: the function `φ : X → ℂ` is measurable and `‖φ x‖ = 1` for all `x`, and for
  every `t` in `K` the equation `φ (t +ᵥ x) = ω t * φ x` holds for almost all `x`.

An eigenfunction with a nonzero integral has the trivial eigenvalue
(`P0095.IsEigen.eq_one_of_integral_ne_zero`). If the action is ergodic, then an eigenfunction with
the trivial eigenvalue is almost everywhere constant (`P0095.IsEigen.ae_eq_const`). Hence two
eigenfunctions whose product has a nonzero integral are conjugate up to a constant. This is used in
the form of the inequality `P0095.IsEigen.norm_integral_mul_le`.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace P0095

variable {K X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A measurable complex function whose absolute value is at most one everywhere. -/
structure Bdd (f : X → ℂ) : Prop where
  /-- The function is measurable. -/
  measurable : Measurable f
  /-- The absolute value of the function is at most one. -/
  norm_le : ∀ x, ‖f x‖ ≤ 1

/-- The function `φ` is an eigenfunction of absolute value one for the action of `K`, and `ω` is its
eigenvalue: for every `t` the equation `φ (t +ᵥ x) = ω t * φ x` holds almost everywhere. -/
structure IsEigen [VAdd K X] (μ : Measure X) (φ : X → ℂ) (ω : K → ℂ) : Prop where
  /-- The function is measurable. -/
  measurable : Measurable φ
  /-- The absolute value of the function is one. -/
  norm_eq : ∀ x, ‖φ x‖ = 1
  /-- The function is multiplied by `ω t` if its argument is translated by `t`. -/
  vadd : ∀ t : K, ∀ᵐ x ∂μ, φ (t +ᵥ x) = ω t * φ x

namespace Bdd

variable {f g : X → ℂ}

theorem const {c : ℂ} (hc : ‖c‖ ≤ 1) : Bdd fun _ : X => c := ⟨measurable_const, fun _ => hc⟩

theorem one : Bdd fun _ : X => (1 : ℂ) := const (by simp)

theorem mul (hf : Bdd f) (hg : Bdd g) : Bdd fun x => f x * g x :=
  ⟨hf.measurable.mul hg.measurable, fun x => by
    rw [norm_mul]
    exact (mul_le_mul (hf.norm_le x) (hg.norm_le x) (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)⟩

theorem star (hf : Bdd f) : Bdd fun x => conj (f x) :=
  ⟨Complex.continuous_conj.measurable.comp hf.measurable, fun x => by
    simpa using hf.norm_le x⟩

theorem prod {ι : Type*} {s : Finset ι} {f : ι → X → ℂ} (hf : ∀ i ∈ s, Bdd (f i)) :
    Bdd fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem vadd [VAdd K X] [MeasurableConstVAdd K X] (hf : Bdd f) (t : K) :
    Bdd fun x => f (t +ᵥ x) :=
  ⟨hf.measurable.comp (measurable_const_vadd t), fun _ => hf.norm_le _⟩

theorem integrable [IsFiniteMeasure μ] (hf : Bdd f) : Integrable f μ :=
  Integrable.of_bound hf.measurable.aestronglyMeasurable 1 (.of_forall hf.norm_le)

theorem memLp [IsFiniteMeasure μ] (hf : Bdd f) (p : ENNReal) : MemLp f p μ :=
  MemLp.of_bound hf.measurable.aestronglyMeasurable 1 (.of_forall hf.norm_le)

theorem norm_integral_le [IsProbabilityMeasure μ] (hf : Bdd f) : ‖∫ x, f x ∂μ‖ ≤ 1 := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hf.norm_le)

end Bdd

/-- A measurable function that is almost invariant under an ergodic action is almost everywhere
constant. -/
theorem ae_eq_const_of_vadd [VAdd K X] [ErgodicVAdd K X μ] {f : X → ℂ} (hf : Measurable f)
    (h : ∀ t : K, ∀ᵐ x ∂μ, f (t +ᵥ x) = f x) : ∃ c : ℂ, ∀ᵐ x ∂μ, f x = c :=
  Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU =>
    Filter.eventuallyEmptyOrUniv_iff.mp <|
      aeconst_of_forall_preimage_vadd_ae_eq K (hf hU).nullMeasurableSet fun t => by
        rw [← Set.preimage_comp]
        exact Filter.EventuallyEq.preimage (h t) U

namespace IsEigen

section Basic

variable [AddCommGroup K] [AddAction K X] {φ ψ : X → ℂ} {ω ω' : K → ℂ}

theorem bdd (h : IsEigen μ φ ω) : Bdd φ := ⟨h.measurable, fun x => (h.norm_eq x).le⟩

theorem one : IsEigen μ (fun _ => 1) fun _ : K => 1 :=
  ⟨measurable_const, fun _ => by simp, fun _ => .of_forall fun _ => (one_mul 1).symm⟩

theorem mul (h : IsEigen μ φ ω) (h' : IsEigen μ ψ ω') :
    IsEigen μ (fun x => φ x * ψ x) fun t => ω t * ω' t :=
  ⟨h.measurable.mul h'.measurable, fun x => by simp [h.norm_eq, h'.norm_eq], fun t => by
    filter_upwards [h.vadd t, h'.vadd t] with x hx hx'
    rw [hx, hx']
    ring⟩

theorem star (h : IsEigen μ φ ω) : IsEigen μ (fun x => conj (φ x)) fun t => conj (ω t) :=
  ⟨Complex.continuous_conj.measurable.comp h.measurable, fun x => by simp [h.norm_eq], fun t => by
    filter_upwards [h.vadd t] with x hx
    rw [hx, map_mul]⟩

theorem prod {ι : Type*} {s : Finset ι} {φ : ι → X → ℂ} {ω : ι → K → ℂ}
    (h : ∀ i ∈ s, IsEigen μ (φ i) (ω i)) :
    IsEigen μ (fun x => ∏ i ∈ s, φ i x) fun t => ∏ i ∈ s, ω i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The translate of an eigenfunction is an eigenfunction for the same eigenvalue. -/
theorem translate [MeasurableConstVAdd K X] [VAddInvariantMeasure K X μ] (h : IsEigen μ φ ω)
    (s : K) : IsEigen μ (fun x => φ (s +ᵥ x)) ω :=
  ⟨h.measurable.comp (measurable_const_vadd s), fun _ => h.norm_eq _, fun t => by
    filter_upwards [(measurePreserving_vadd s μ).quasiMeasurePreserving.ae (h.vadd t)] with x hx
    rw [← hx, vadd_vadd, vadd_vadd, add_comm]⟩

end Basic

section Ergodic

variable [AddCommGroup K] [AddAction K X] {φ ψ : X → ℂ} {ω ω' : K → ℂ}

/-- The eigenvalue of an eigenfunction whose integral is not zero is trivial. -/
theorem eq_one_of_integral_ne_zero [MeasurableConstVAdd K X] [VAddInvariantMeasure K X μ]
    (h : IsEigen μ φ ω) (h₀ : ∫ x, φ x ∂μ ≠ 0) (t : K) :
    ω t = 1 := by
  have h₁ : ∫ x, φ (t +ᵥ x) ∂μ = ω t * ∫ x, φ x ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (h.vadd t)
  rw [integral_vadd_eq_self] at h₁
  exact mul_right_cancel₀ h₀ (by rw [one_mul, ← h₁])

/-- An eigenfunction with the trivial eigenvalue is almost everywhere constant. -/
theorem ae_eq_const [IsProbabilityMeasure μ] [ErgodicVAdd K X μ] (h : IsEigen μ φ ω)
    (hω : ∀ t, ω t = 1) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ x ∂μ, φ x = c := by
  obtain ⟨c, hc⟩ := ae_eq_const_of_vadd (K := K) h.measurable fun t =>
    (h.vadd t).mono fun x hx => by rw [hx, hω, one_mul]
  obtain ⟨x, hx⟩ := hc.exists
  exact ⟨c, by rw [← hx, h.norm_eq x], hc⟩

/-- Let `φ` and `ψ` be eigenfunctions. If the integral of `φ * ψ` is not zero, then `ψ` is the
complex conjugate of `φ` up to a constant of absolute value one. Hence every function correlates
with `φ` in the same way as with the complex conjugate of `ψ`. -/
theorem norm_integral_mul_le [MeasurableConstVAdd K X] [IsProbabilityMeasure μ]
    [ErgodicVAdd K X μ] (h : IsEigen μ φ ω) (h' : IsEigen μ ψ ω') (g : X → ℂ) :
    ‖∫ x, φ x * ψ x ∂μ‖ * ‖∫ x, g x * conj (φ x) ∂μ‖ ≤ ‖∫ x, g x * ψ x ∂μ‖ := by
  by_cases h₀ : ∫ x, φ x * ψ x ∂μ = 0
  · simp [h₀]
  obtain ⟨c, hc, hae⟩ := (h.mul h').ae_eq_const ((h.mul h').eq_one_of_integral_ne_zero h₀)
  have h₁ : ∫ x, g x * ψ x ∂μ = c * ∫ x, g x * conj (φ x) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hae.mono fun x hx => ?_)
    have h₂ : φ x * conj (φ x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_eq]
      simp
    calc g x * ψ x = g x * (φ x * conj (φ x)) * ψ x := by rw [h₂, mul_one]
      _ = c * (g x * conj (φ x)) := by rw [← hx]; ring
  rw [h₁, norm_mul, hc, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.mul h').bdd.norm_integral_le

end Ergodic

end IsEigen

end P0095
