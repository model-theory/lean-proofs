module

public import Formalized.P0102.Places.AdditiveHeight
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Real
import PaperLib.Analysis.Convex.ChoquetRepresentation

/-!
# Additive heights as integrals

Let `K` be a countable field. The additive heights on the finite subsets of `K` form a convex cone
in the space of all functions `Finset K → ℝ`. We show that every additive height `h` is an integral
over additive heights `v` of a special kind: for every `a ≠ 0` one of the numbers `v {1, a}` and
`v {1, a⁻¹}` is `0`. We call such functions *place heights*. In the file
`Formalized.P0102.Places.PlaceHeight` we show that they have the form `S ↦ log (max |s|)`.

The proof uses the theorem of Choquet: a point of a metrizable compact convex set `C` is the
barycenter of a probability measure on the extreme points of `C`. We apply it to a *cap* of the
cone, that is, to the set of all additive heights `h` with `∑ c S * h S ≤ 1`, for a family of
positive numbers `c S`, one for each finite subset `S` of `K`. Since all `c S` are positive, a cap
is compact. For a given `h` the numbers `c S` can be chosen so small that `h` lies in the cap.

It remains to see that an extreme point `h` of a cap is a place height. Let `a ≠ 0`, and let
`h = h₁ + h₂` be the decomposition of `h` into the parts that belong to the conditions `|a| ≤ 1` and
`|a| > 1`. Let `t = ∑ c S * h₁ S` and `s = ∑ c S * h₂ S`. Both points `h ± (s h₁ - t h₂)` lie in the
cap, because the sum `∑ c S * (s h₁ S - t h₂ S)` is `0`. Since `h` is an extreme point,
`s h₁ = t h₂`. If `t = 0`, then `h₁ = 0`, and `h {1, a⁻¹} = h₁ {1, a⁻¹} = 0`. If `t ≠ 0`, then
`h₂ {1, a} = 0`, because `h₁ {1, a} = 0`, and so `h {1, a} = 0`.

## Main definitions

* `P0102.Places.IsPlaceHeight v`: the function `v` is a place height.
* `P0102.Places.cap c`: the cap that is given by the numbers `c S`.

## Main results

* `P0102.Places.isPlaceHeight_of_mem_extremePoints`: the extreme points of a cap are place heights.
* `P0102.Places.IsAdditiveHeight.exists_measure`: every additive height is an integral over place
  heights, with respect to a probability measure.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Pointwise Topology

universe w

namespace P0102.Places

variable {K : Type w} [Field K] [DecidableEq K]

/-- An additive height `v` is a *place height* if for every `a ≠ 0` one of the numbers `v {1, a}`
and `v {1, a⁻¹}` is `0`. -/
structure IsPlaceHeight (v : Finset K → ℝ) : Prop extends IsAdditiveHeight v where
  eq_zero_or : ∀ a : K, a ≠ 0 → v {1, a} = 0 ∨ v {1, a⁻¹} = 0

/-- The set of all additive heights `h` with `∑ c S * h S ≤ 1`. -/
def cap (c : Finset K → ℝ) : Set (Finset K → ℝ) :=
  {h | IsAdditiveHeight h ∧ ∀ F : Finset (Finset K), ∑ S ∈ F, c S * h S ≤ 1}

variable {c h : Finset K → ℝ}

theorem isClosed_isAdditiveHeight : IsClosed {h : Finset K → ℝ | IsAdditiveHeight h} := by
  have h1 : {h : Finset K → ℝ | IsAdditiveHeight h} =
      (⋂ (S : Finset K) (_ : 1 ∉ S), {h | h S = 0}) ∩
      ((⋂ (S : Finset K) (T : Finset K) (_ : 1 ∈ S) (_ : S ⊆ T), {h | h S ≤ h T}) ∩
      ⋂ (S : Finset K) (T : Finset K) (_ : 1 ∈ S) (_ : 1 ∈ T), {h | h (S * T) = h S + h T}) := by
    ext h
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun hh => ⟨fun S hS => hh.eq_zero hS, fun S T hS hT => hh.mono hS hT,
      fun S T hS hT => hh.mul hS hT⟩, fun hh => ⟨fun {S} => hh.1 S, fun {S T} => hh.2.1 S T,
      fun {S T} => hh.2.2 S T⟩⟩
  rw [h1]
  refine .inter (isClosed_iInter fun S => isClosed_iInter fun _ => ?_)
    (.inter (isClosed_iInter fun S => isClosed_iInter fun T => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => ?_) (isClosed_iInter fun S => isClosed_iInter fun T =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => ?_))
  · exact isClosed_eq (continuous_apply S) continuous_const
  · exact isClosed_le (continuous_apply S) (continuous_apply T)
  · exact isClosed_eq (continuous_apply _) ((continuous_apply S).add (continuous_apply T))

theorem isCompact_cap (hc : ∀ S, 0 < c S) : IsCompact (cap c) := by
  have h1 : IsClosed (cap c) := by
    have h2 : cap c = {h : Finset K → ℝ | IsAdditiveHeight h} ∩
        ⋂ F : Finset (Finset K), {h | ∑ S ∈ F, c S * h S ≤ 1} := by
      ext h
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [h2]
    refine isClosed_isAdditiveHeight.inter (isClosed_iInter fun F => ?_)
    exact isClosed_le (by fun_prop) continuous_const
  refine (isCompact_univ_pi fun S => isCompact_Icc (a := (0 : ℝ)) (b := (c S)⁻¹)).of_isClosed_subset
    h1 fun h hh S _ => ⟨hh.1.nonneg S, ?_⟩
  have h3 := hh.2 {S}
  rw [Finset.sum_singleton] at h3
  rwa [← one_div, le_div_iff₀' (hc S)]

theorem convex_cap (c : Finset K → ℝ) : Convex ℝ (cap c) := by
  intro h hh h' hh' r s hr hs hrs
  refine ⟨(hh.1.smul hr).add (hh'.1.smul hs), fun F => ?_⟩
  calc
    ∑ S ∈ F, c S * (r • h + s • h') S = r * ∑ S ∈ F, c S * h S + s * ∑ S ∈ F, c S * h' S := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    _ ≤ r * 1 + s * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (hh.2 F) hr) (mul_le_mul_of_nonneg_left (hh'.2 F) hs)
    _ = 1 := by linarith

/-- The extreme points of a cap are place heights. -/
theorem isPlaceHeight_of_mem_extremePoints (hc : ∀ S, 0 < c S) (hh : h ∈ (cap c).extremePoints ℝ) :
    IsPlaceHeight h := by
  have h0 := hh.1.1
  refine ⟨h0, fun a ha => ?_⟩
  set h₁ := lower h a with hdef
  set h₂ := h - h₁ with hdef'
  have hh₁ : IsAdditiveHeight h₁ := h0.lower a
  have hh₂ : IsAdditiveHeight h₂ := h0.sub_lower a
  have hsum (S : Finset K) : h S = h₁ S + h₂ S := by simp [hdef']
  have hsum' (F : Finset (Finset K)) :
      ∑ S ∈ F, c S * h₁ S + ∑ S ∈ F, c S * h₂ S ≤ 1 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun S _ => ?_).trans_le (hh.1.2 F)
    rw [hsum, mul_add]
  have h1 (S : Finset K) : 0 ≤ c S * h₁ S := mul_nonneg (hc S).le (hh₁.nonneg S)
  have h2 (S : Finset K) : 0 ≤ c S * h₂ S := mul_nonneg (hc S).le (hh₂.nonneg S)
  have hs1 : Summable fun S => c S * h₁ S := summable_of_sum_le (c := 1) h1 fun F => by
    linarith [hsum' F, Finset.sum_nonneg fun S (_ : S ∈ F) => h2 S]
  have hs2 : Summable fun S => c S * h₂ S := summable_of_sum_le (c := 1) h2 fun F => by
    linarith [hsum' F, Finset.sum_nonneg fun S (_ : S ∈ F) => h1 S]
  set t := ∑' S, c S * h₁ S with ht
  set s := ∑' S, c S * h₂ S with hs
  have ht0 : 0 ≤ t := tsum_nonneg h1
  have hs0 : 0 ≤ s := tsum_nonneg h2
  have hts : t + s ≤ 1 := by
    rw [ht, hs, ← hs1.tsum_add hs2]
    refine Real.tsum_le_of_sum_le (fun S => add_nonneg (h1 S) (h2 S)) fun F => ?_
    rw [Finset.sum_add_distrib]
    exact hsum' F
  have key {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hrt : r * t + r' * s ≤ 1) :
      r • h₁ + r' • h₂ ∈ cap c := by
    refine ⟨(hh₁.smul hr).add (hh₂.smul hr'), fun F => le_trans ?_ hrt⟩
    calc
      ∑ S ∈ F, c S * (r • h₁ + r' • h₂) S =
          r * ∑ S ∈ F, c S * h₁ S + r' * ∑ S ∈ F, c S * h₂ S := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ ≤ r * t + r' * s := add_le_add
        (mul_le_mul_of_nonneg_left (hs1.sum_le_tsum F fun S _ => h1 S) hr)
        (mul_le_mul_of_nonneg_left (hs2.sum_le_tsum F fun S _ => h2 S) hr')
  have hp : (1 + s) • h₁ + (1 - t) • h₂ ∈ cap c :=
    key (by linarith) (by linarith) (by nlinarith)
  have hm : (1 - s) • h₁ + (1 + t) • h₂ ∈ cap c :=
    key (by linarith) (by linarith) (by nlinarith)
  have hseg : h ∈ openSegment ℝ ((1 + s) • h₁ + (1 - t) • h₂) ((1 - s) • h₁ + (1 + t) • h₂) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum]
    ring
  have h3 (S : Finset K) : s * h₁ S = t * h₂ S := by
    have h4 := congrFun (hh.2 hp hm hseg) S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum] at h4
    linarith
  rcases ht0.eq_or_lt with ht0 | ht0
  · right
    have h4 : c {1, a⁻¹} * h₁ {1, a⁻¹} ≤ 0 := by
      rw [ht0]
      exact hs1.le_tsum _ fun S _ => h1 S
    have h5 : h₁ {1, a⁻¹} = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h4 (hc _)) (hh₁.nonneg _)
    rw [← h5, hdef, h0.lower_pair_inv ha]
  · left
    have h4 := h3 {1, a}
    rw [show h₁ {1, a} = 0 from h0.lower_pair a, mul_zero, eq_comm, mul_eq_zero] at h4
    rw [hsum, show h₁ {1, a} = 0 from h0.lower_pair a, h4.resolve_left ht0.ne', add_zero]

/-- Every additive height on a countable field is an integral over place heights, with respect to a
probability measure. -/
theorem IsAdditiveHeight.exists_measure [Countable K] (hh : IsAdditiveHeight h) :
    ∃ μ : Measure (Finset K → ℝ), IsProbabilityMeasure μ ∧ (∀ᵐ v ∂μ, IsPlaceHeight v) ∧
      ∀ S, Integrable (fun v => v S) μ ∧ ∫ v, v S ∂μ = h S := by
  obtain ⟨ε, hε, hε1⟩ :=
    (Set.countable_univ (α := Finset K)).exists_pos_forall_sum_le (zero_lt_one' ℝ)
  have h1 (S : Finset K) : 0 < 1 + h S := by linarith [hh.nonneg S]
  have hc (S : Finset K) : 0 < ε S / (1 + h S) := div_pos (hε S) (h1 S)
  have hmem : h ∈ cap fun S => ε S / (1 + h S) := by
    refine ⟨hh, fun F => (Finset.sum_le_sum fun S _ => ?_).trans (hε1 F (Set.subset_univ _))⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (h1 S)]
    exact mul_le_mul_of_nonneg_left (by linarith) (hε S).le
  obtain ⟨μ, hμ, hm, h2, -, h3⟩ :=
    Convex.exists_measure_extremePoints_barycenter (convex_cap _) (isCompact_cap hc) hmem
  refine ⟨μ, hμ, ?_, fun S => ?_⟩
  · filter_upwards [(mem_ae_iff_prob_eq_one hm).2 h2] with v hv
    exact isPlaceHeight_of_mem_extremePoints hc hv
  · have h4 := h3 (ContinuousLinearMap.proj S)
    exact ⟨h4.1, h4.2.symm⟩

end P0102.Places
