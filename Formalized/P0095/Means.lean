module

public import Formalized.P0095.Systems
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Complex.BigOperators

import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.Discrete

/-!
# P0095: means on bounded functions

A mean on a set `Ω` is a positive normalized linear functional on the bounded complex functions on
`Ω` (`P0095.IsMean`). On every abelian group there is a mean that is invariant under translations
(`P0095.exists_isMean_invariant`), because abelian groups are amenable.

Means are used here as limits of averages. They do not commute with each other in general, but they
commute with averages over finite sets (`P0095.IsMean.expect`).
-/

@[expose] public section

open Finset Filter
open scoped ComplexConjugate BigOperators Topology

namespace P0095

variable {Ω : Type*}

/-- The complex function `a` is bounded. -/
def IsBddFun (a : Ω → ℂ) : Prop := ∃ C : ℝ, ∀ o, ‖a o‖ ≤ C

/-- The functional `L` is a mean on `Ω`: it is linear on the bounded complex functions, it maps
constant functions to their value, and it is positive. -/
structure IsMean (L : (Ω → ℂ) → ℂ) : Prop where
  /-- The functional is additive. -/
  add : ∀ {a b : Ω → ℂ}, IsBddFun a → IsBddFun b → L (fun o => a o + b o) = L a + L b
  /-- The functional is compatible with multiplication by constants. -/
  const_mul : ∀ (c : ℂ) {a : Ω → ℂ}, IsBddFun a → L (fun o => c * a o) = c * L a
  /-- The functional maps a constant function to its value. -/
  const : ∀ c : ℂ, L (fun _ => c) = c
  /-- The functional is positive. -/
  norm_le_re : ∀ {a : Ω → ℂ} {b : Ω → ℝ} {C : ℝ}, (∀ o, b o ≤ C) → (∀ o, ‖a o‖ ≤ b o) →
    ‖L a‖ ≤ (L fun o => (b o : ℂ)).re

namespace IsBddFun

variable {a b : Ω → ℂ}

theorem of_le {C : ℝ} (h : ∀ o, ‖a o‖ ≤ C) : IsBddFun a := ⟨C, h⟩

theorem add (ha : IsBddFun a) (hb : IsBddFun b) : IsBddFun fun o => a o + b o := by
  obtain ⟨C, hC⟩ := ha
  obtain ⟨C', hC'⟩ := hb
  exact ⟨C + C', fun o => (norm_add_le _ _).trans (add_le_add (hC o) (hC' o))⟩

theorem const_mul (c : ℂ) (ha : IsBddFun a) : IsBddFun fun o => c * a o := by
  obtain ⟨C, hC⟩ := ha
  exact ⟨‖c‖ * C, fun o => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC o) (norm_nonneg c)⟩

theorem sum {ι : Type*} {s : Finset ι} {a : ι → Ω → ℂ} (h : ∀ i ∈ s, IsBddFun (a i)) :
    IsBddFun fun o => ∑ i ∈ s, a i o := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun o => by simp⟩
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end IsBddFun

namespace IsMean

variable {L : (Ω → ℂ) → ℂ}

theorem norm_le (hL : IsMean L) {a : Ω → ℂ} {C : ℝ} (h : ∀ o, ‖a o‖ ≤ C) : ‖L a‖ ≤ C := by
  simpa [hL.const] using hL.norm_le_re (b := fun _ => C) (fun _ => le_rfl) h

theorem sum (hL : IsMean L) {ι : Type*} {s : Finset ι} {a : ι → Ω → ℂ}
    (h : ∀ i ∈ s, IsBddFun (a i)) : L (fun o => ∑ i ∈ s, a i o) = ∑ i ∈ s, L (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hL.const 0
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, IsBddFun (a j) := fun j hj => h j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    rw [hL.add (h i (mem_insert_self i s)) (.sum hs), ih hs]

/-- A mean commutes with averages over finite sets. -/
theorem expect (hL : IsMean L) {ι : Type*} {s : Finset ι} {a : ι → Ω → ℂ}
    (h : ∀ i ∈ s, IsBddFun (a i)) : L (fun o => 𝔼 i ∈ s, a i o) = 𝔼 i ∈ s, L (a i) := by
  simp only [expect_eq_sum_div_card, div_eq_inv_mul]
  rw [hL.const_mul _ (.sum h), hL.sum h]

/-- The inequality of Cauchy and Schwarz for a mean. -/
theorem norm_sq_le (hL : IsMean L) {a : Ω → ℂ} {b : Ω → ℝ} {C : ℝ} (hb : ∀ o, b o ≤ C)
    (h : ∀ o, ‖a o‖ ^ 2 ≤ b o) : ‖L a‖ ^ 2 ≤ (L fun o => (b o : ℂ)).re := by
  set β := (L fun o => (b o : ℂ)).re with hβ
  have hb₀ : ∀ o, 0 ≤ b o := fun o => (sq_nonneg _).trans (h o)
  have hbdd : IsBddFun fun o => (b o : ℂ) := ⟨C, fun o => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hb₀ o)]
    exact hb o⟩
  -- the inequality between the arithmetic and the geometric mean, with a parameter `t`
  have key : ∀ t : ℝ, 0 < t → 2 * t * ‖L a‖ ≤ t ^ 2 + β := fun t ht => by
    have h₁ : ∀ o, ‖(2 * t : ℂ) * a o‖ ≤ t ^ 2 + b o := fun o => by
      have : ‖(2 * t : ℂ) * a o‖ = 2 * t * ‖a o‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        simp
      rw [this]
      nlinarith [h o, sq_nonneg (t - ‖a o‖)]
    have ha : IsBddFun a := ⟨1 + C, fun o => by nlinarith [h o, hb o, sq_nonneg (1 - ‖a o‖)]⟩
    have h₂ := hL.norm_le_re (C := t ^ 2 + C) (fun o => by linarith [hb o]) h₁
    have h₃ : (L fun o => ((t ^ 2 + b o : ℝ) : ℂ)) = (t ^ 2 : ℝ) + L fun o => (b o : ℂ) := by
      rw [← hL.const ((t ^ 2 : ℝ) : ℂ), ← hL.add ⟨_, fun _ => le_rfl⟩ hbdd]
      congr 1
      ext o
      push_cast
      ring
    rw [h₃, hL.const_mul _ ha, Complex.add_re, Complex.ofReal_re, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ht.le] at h₂
    simpa using h₂
  rcases (norm_nonneg (L a)).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    by_contra hneg
    have hβ₀ : β < 0 := by simpa using hneg
    have := key (Real.sqrt (-β / 2)) (Real.sqrt_pos.2 (by linarith))
    rw [← h₀, mul_zero, Real.sq_sqrt (by linarith)] at this
    linarith
  · nlinarith [key _ h₀]

/-- Jensen's inequality for a mean and for the powers with exponent `2 ^ m`. -/
theorem norm_pow_le (hL : IsMean L) {a : Ω → ℂ} (ha : IsBddFun a) (m : ℕ) {b : Ω → ℝ} {C : ℝ}
    (hb : ∀ o, b o ≤ C) (h : ∀ o, ‖a o‖ ^ 2 ^ m ≤ b o) :
    ‖L a‖ ^ 2 ^ m ≤ (L fun o => (b o : ℂ)).re := by
  induction m generalizing b C with
  | zero => simpa using hL.norm_le_re hb (by simpa using h)
  | succ m ih =>
    obtain ⟨D, hD⟩ := ha
    have h₁ := ih (b := fun o => ‖a o‖ ^ 2 ^ m) (C := D ^ 2 ^ m)
      (fun o => pow_le_pow_left₀ (norm_nonneg _) (hD o) _) fun _ => le_rfl
    have h₂ := hL.norm_sq_le (a := fun o => ((‖a o‖ ^ 2 ^ m : ℝ) : ℂ)) hb fun o => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul, ← pow_succ]
      exact h o
    calc ‖L a‖ ^ 2 ^ (m + 1) = (‖L a‖ ^ 2 ^ m) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ ‖L fun o => ((‖a o‖ ^ 2 ^ m : ℝ) : ℂ)‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (h₁.trans (Complex.re_le_norm _)) 2
      _ ≤ _ := h₂

/-- A mean maps real functions to real numbers. -/
theorem im_ofReal (hL : IsMean L) {b : Ω → ℝ} {C : ℝ} (hb : ∀ o, |b o| ≤ C) :
    (L fun o => (b o : ℂ)).im = 0 := by
  have hbdd : IsBddFun fun o => (b o : ℂ) := ⟨C, fun o => by simpa using hb o⟩
  have h₁ : (L fun o => ((b o + C : ℝ) : ℂ)) = (L fun o => (b o : ℂ)) + C := by
    rw [← hL.const (C : ℂ), ← hL.add hbdd ⟨_, fun _ => le_rfl⟩]
    simp
  have h₂ := hL.norm_le_re (a := fun o => ((b o + C : ℝ) : ℂ)) (b := fun o => b o + C)
    (C := C + C) (fun o => by linarith [(abs_le.1 (hb o)).2]) fun o => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(abs_le.1 (hb o)).1])]
  have h₃ := Complex.abs_re_eq_norm.1
    (le_antisymm (Complex.abs_re_le_norm _) (h₂.trans (le_abs_self _)))
  rw [h₁] at h₃
  simpa using h₃

/-- The real part of a mean is the mean of the real part. -/
theorem re_eq (hL : IsMean L) {a : Ω → ℂ} (ha : IsBddFun a) :
    (L fun o => ((a o).re : ℂ)).re = (L a).re := by
  obtain ⟨C, hC⟩ := ha
  have h₁ : IsBddFun fun o => ((a o).re : ℂ) := ⟨C, fun o => by
    simpa using (Complex.abs_re_le_norm _).trans (hC o)⟩
  have h₂ : IsBddFun fun o => ((a o).im : ℂ) := ⟨C, fun o => by
    simpa using (Complex.abs_im_le_norm _).trans (hC o)⟩
  have h₃ : L a = (L fun o => ((a o).re : ℂ)) + Complex.I * L fun o => ((a o).im : ℂ) := by
    rw [← hL.const_mul _ h₂, ← hL.add h₁ (h₂.const_mul _)]
    congr 1
    ext o
    rw [mul_comm]
    exact (Complex.re_add_im (a o)).symm
  have h₄ := hL.im_ofReal (b := fun o => (a o).im) fun o => (Complex.abs_im_le_norm _).trans (hC o)
  rw [h₃, Complex.add_re, Complex.I_mul_re, h₄, neg_zero, add_zero]

end IsMean

/-! ### Existence of an invariant mean -/

section Exists

open BoundedContinuousFunction

/-- A positive normalized real functional on the bounded real functions gives a mean. -/
theorem isMean_of_real {N : (Ω → ℝ) → ℝ}
    (hadd : ∀ {f g : Ω → ℝ}, (∃ C, ∀ o, |f o| ≤ C) → (∃ C, ∀ o, |g o| ≤ C) →
      N (fun o => f o + g o) = N f + N g)
    (hmul : ∀ (c : ℝ) {f : Ω → ℝ}, (∃ C, ∀ o, |f o| ≤ C) → N (fun o => c * f o) = c * N f)
    (hconst : ∀ c : ℝ, N (fun _ => c) = c)
    (hmono : ∀ {f g : Ω → ℝ}, (∃ C, ∀ o, |f o| ≤ C) → (∃ C, ∀ o, |g o| ≤ C) → (∀ o, f o ≤ g o) →
      N f ≤ N g) :
    IsMean fun a : Ω → ℂ => (⟨N fun o => (a o).re, N fun o => (a o).im⟩ : ℂ) := by
  have hre : ∀ {a : Ω → ℂ}, IsBddFun a → ∃ C, ∀ o, |(a o).re| ≤ C := fun ⟨C, hC⟩ =>
    ⟨C, fun o => (Complex.abs_re_le_norm _).trans (hC o)⟩
  have him : ∀ {a : Ω → ℂ}, IsBddFun a → ∃ C, ∀ o, |(a o).im| ≤ C := fun ⟨C, hC⟩ =>
    ⟨C, fun o => (Complex.abs_im_le_norm _).trans (hC o)⟩
  have hmul' : ∀ (c : ℝ) {f : Ω → ℝ}, (∃ C, ∀ o, |f o| ≤ C) → ∃ C, ∀ o, |c * f o| ≤ C :=
    fun c f ⟨C, hC⟩ => ⟨|c| * C, fun o => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC o) (abs_nonneg c)⟩
  have hcm : ∀ (c : ℂ) {a : Ω → ℂ}, IsBddFun a →
      (⟨N fun o => (c * a o).re, N fun o => (c * a o).im⟩ : ℂ) =
        c * ⟨N fun o => (a o).re, N fun o => (a o).im⟩ := fun c a ha => by
    have h₁ : N (fun o => (c * a o).re) = c.re * N (fun o => (a o).re) +
        -c.im * N fun o => (a o).im := by
      rw [← hmul _ (hre ha), ← hmul _ (him ha), ← hadd (hmul' _ (hre ha)) (hmul' _ (him ha))]
      congr 1
      ext o
      rw [Complex.mul_re]
      ring
    have h₂ : N (fun o => (c * a o).im) = c.re * N (fun o => (a o).im) +
        c.im * N fun o => (a o).re := by
      rw [← hmul _ (hre ha), ← hmul _ (him ha), ← hadd (hmul' _ (him ha)) (hmul' _ (hre ha))]
      congr 1
      ext o
      rw [Complex.mul_im]
    apply Complex.ext
    · rw [Complex.mul_re]
      change N (fun o => (c * a o).re) = _
      rw [h₁]
      ring
    · rw [Complex.mul_im]
      exact h₂
  refine ⟨fun {a b} ha hb => ?_, fun c {a} ha => hcm c ha, fun c => ?_, fun {a b C} hb h => ?_⟩
  · apply Complex.ext
    · exact hadd (hre ha) (hre hb)
    · exact hadd (him ha) (him hb)
  · apply Complex.ext
    · exact hconst c.re
    · exact hconst c.im
  · have ha : IsBddFun a := ⟨C, fun o => (h o).trans (hb o)⟩
    have hb' : ∃ C, ∀ o, |b o| ≤ C :=
      ⟨C, fun o => by rw [abs_of_nonneg ((norm_nonneg _).trans (h o))]; exact hb o⟩
    set z : ℂ := ⟨N fun o => (a o).re, N fun o => (a o).im⟩ with hz
    simp only [Complex.ofReal_re]
    rcases eq_or_ne z 0 with h₀ | h₀
    · rw [h₀, norm_zero, ← hconst 0]
      exact hmono ⟨0, by simp⟩ hb' fun o => (norm_nonneg _).trans (h o)
    · -- multiply by a constant of absolute value one such that the value becomes positive
      have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using h₀
      let c : ℂ := conj z / ‖z‖
      have hc : ‖c‖ = 1 := by simp [c, h₀]
      have hcz : c * z = ‖z‖ := by
        simp only [c]
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj', sq, mul_div_assoc, div_self hn,
          mul_one]
      have h₁ : ‖z‖ = N fun o => (c * a o).re := by
        have := congrArg Complex.re (hcm c ha)
        rw [← hz, hcz, Complex.ofReal_re] at this
        exact this.symm
      rw [h₁]
      refine hmono (hre (ha.const_mul c)) hb' fun o => (Complex.re_le_norm _).trans ?_
      rw [norm_mul, hc, one_mul]
      exact h o

/-- On every abelian group there is a mean that is invariant under translations. -/
theorem exists_isMean_invariant (K : Type*) [AddCommGroup K] : ∃ M : (K → ℂ) → ℂ, IsMean M ∧
    ∀ (a : K → ℂ), IsBddFun a → ∀ s, M (fun l => a (l + s)) = M a := by
  classical
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  obtain ⟨m, hm₁, hm⟩ := TauCeti.addAmenable_iff_exists_boundedContinuousFunction_mean.1
    (inferInstance : TauCeti.AddAmenable K)
  let N : (K → ℝ) → ℝ := fun f => if h : ∃ C, ∀ x, ‖f x‖ ≤ C then
    m (ofNormedAddCommGroupDiscrete f h.choose h.choose_spec) else 0
  have hN : ∀ F : K →ᵇ ℝ, N F = m F := fun F => by
    have h : ∃ C, ∀ x, ‖F x‖ ≤ C := ⟨‖F‖, F.norm_coe_le_norm⟩
    simp only [N, h, dite_true]
    exact congrArg m (BoundedContinuousFunction.ext fun x => rfl)
  have hex : ∀ {f : K → ℝ}, (∃ C, ∀ x, |f x| ≤ C) → ∃ F : K →ᵇ ℝ, ⇑F = f := fun ⟨C, hC⟩ =>
    ⟨ofNormedAddCommGroupDiscrete _ C hC, rfl⟩
  have hconst : ∀ c : ℝ, N (fun _ => c) = c := fun c => by
    have h₁ : (fun _ : K => c) = ⇑(c • (1 : K →ᵇ ℝ)) := by
      ext
      simp
    rw [h₁, hN, map_smul, hm₁, smul_eq_mul, mul_one]
  refine ⟨_, isMean_of_real (N := N) (fun {f g} hf hg => ?_) (fun c {f} hf => ?_) hconst
    fun {f g} hf hg h => ?_, fun a ha s => ?_⟩
  · obtain ⟨F, rfl⟩ := hex hf
    obtain ⟨G, rfl⟩ := hex hg
    rw [hN, hN, ← map_add, ← hN]
    rfl
  · obtain ⟨F, rfl⟩ := hex hf
    rw [hN, ← smul_eq_mul, ← map_smul, ← hN]
    rfl
  · obtain ⟨F, rfl⟩ := hex hf
    obtain ⟨G, rfl⟩ := hex hg
    rw [hN, hN]
    exact OrderHomClass.mono m h
  · have key : ∀ {f : K → ℝ}, (∃ C, ∀ x, |f x| ≤ C) → N (fun l => f (l + s)) = N f := by
      intro f hf
      obtain ⟨F, rfl⟩ := hex hf
      rw [hN, ← hm (-s) F, ← hN]
      congr 1
      ext l
      simp [add_comm]
    obtain ⟨C, hC⟩ := ha
    apply Complex.ext
    · exact key (f := fun l => (a l).re) ⟨C, fun o => (Complex.abs_re_le_norm _).trans (hC o)⟩
    · exact key (f := fun l => (a l).im) ⟨C, fun o => (Complex.abs_im_le_norm _).trans (hC o)⟩

/-- The limit of means along an ultrafilter. -/
theorem IsMean.exists_ultralimit {J : Type*} (U : Ultrafilter J) {M : (Ω → ℂ) → ℂ}
    (hM : IsMean M) : ∃ L : (J × Ω → ℂ) → ℂ, IsMean L ∧ ∀ a : J × Ω → ℂ, IsBddFun a →
      Tendsto (fun j => M fun o => a (j, o)) U (𝓝 (L a)) := by
  classical
  have hex : ∀ a : J × Ω → ℂ, IsBddFun a →
      ∃ z, Tendsto (fun j => M fun o => a (j, o)) U (𝓝 z) := by
    rintro a ⟨C, hC⟩
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
      (U.map fun j => M fun o => a (j, o)) (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact mem_map.2 (Eventually.of_forall fun j => by
          simpa using hM.norm_le fun o => hC (j, o)))
    exact ⟨z, hz⟩
  let L : (J × Ω → ℂ) → ℂ := fun a => if h : IsBddFun a then (hex a h).choose else 0
  have hL : ∀ a, IsBddFun a → Tendsto (fun j => M fun o => a (j, o)) U (𝓝 (L a)) := fun a ha => by
    simp only [L, ha, dite_true]
    exact (hex a ha).choose_spec
  have hj : ∀ {a : J × Ω → ℂ} (_ : IsBddFun a) (j : J), IsBddFun fun o => a (j, o) :=
    fun ⟨C, hC⟩ j => ⟨C, fun o => hC (j, o)⟩
  refine ⟨L, ⟨fun {a b} ha hb => ?_, fun c {a} ha => ?_, fun c => ?_, fun {a b C} hb h => ?_⟩, hL⟩
  · refine tendsto_nhds_unique (hL _ (ha.add hb)) (((hL a ha).add (hL b hb)).congr fun j => ?_)
    exact (hM.add (hj ha j) (hj hb j)).symm
  · refine tendsto_nhds_unique (hL _ (ha.const_mul c)) (((hL a ha).const_mul c).congr fun j => ?_)
    exact (hM.const_mul c (hj ha j)).symm
  · refine tendsto_nhds_unique (hL _ ⟨_, fun _ => le_rfl⟩) (tendsto_const_nhds.congr fun j => ?_)
    exact (hM.const c).symm
  · have ha : IsBddFun a := ⟨C, fun o => (h o).trans (hb o)⟩
    have hb' : IsBddFun fun o => (b o : ℂ) := ⟨C, fun o => by
      rw [Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg _).trans (h o))]
      exact hb o⟩
    exact le_of_tendsto_of_tendsto (hL a ha).norm
      ((Complex.continuous_re.tendsto _).comp (hL _ hb'))
      (.of_forall fun j => hM.norm_le_re (fun o => hb (j, o)) fun o => h (j, o))

end Exists

end P0095
