module

public import Formalized.P0102.Height
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Heights as integrals over absolute values

A global height on a countable field is an integral over a family of absolute values [BDHS, Theorem
7.7, Corollary 7.11 and Remark 5.15]; this is Fact 2.1 of the paper on P0102. This file only says
what such a family is. That every global height on a countable field has one is the statement
`P0102.HasRepr`; it is proved in `Formalized.P0102.Places.Main` (`P0102.hasRepr`).

## References

* [BDHS] I. Ben Yaacov, P. Destic, E. Hrushovski, M. Szachniewicz, *Globally valued fields:
  foundations*, arXiv:2409.04570
-/

@[expose] public section

universe w

namespace P0102

open MeasureTheory

/-- A family of nontrivial absolute values on `K`, indexed by a measure space, that gives the global
height `H`: the height of a tuple `x ≠ 0` is the integral of `log max |x i|`. The Archimedean
absolute values in the family are restrictions of the usual absolute value of `ℂ`. -/
structure GVFHeight.Repr {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) where
  /-- The index set of the absolute values. -/
  Ω : Type w
  /-- The measurable sets of indices. -/
  [measurableSpace : MeasurableSpace Ω]
  /-- The measure. -/
  ν : Measure Ω
  /-- The absolute values. -/
  abv : Ω → AbsoluteValue K ℝ
  isNontrivial : ∀ v, (abv v).IsNontrivial
  measurable_abv : ∀ c : K, Measurable fun v => abv v c
  integrable_log : ∀ c : K, c ≠ 0 → Integrable (fun v => Real.log (abv v c)) ν
  toFun_eq : ∀ {n : ℕ} (x : Fin n → K), x ≠ 0 → H.toFun x = ∫ v, Real.log (⨆ i, abv v (x i)) ∂ν
  exists_ringHom : ∀ v, ¬ IsNonarchimedean (abv v) → ∃ σ : K →+* ℂ, ∀ c, abv v c = ‖σ c‖

attribute [instance] GVFHeight.Repr.measurableSpace

/-- Every global height on a countable field is an integral over absolute values [BDHS, Theorem
7.7]; Fact 2.1 of the paper. -/
def HasRepr : Prop :=
  ∀ {e : ℝ} {K : Type w} [Field K] [Countable K] (H : GVFHeight e K), Nonempty H.Repr

end P0102
