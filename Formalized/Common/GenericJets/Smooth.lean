module

public import Formalized.Common.GenericJets.PolyBounded
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Generic smooth functions on compact intervals

Smooth functions `f j : ℝ → ℝ` and intervals `[a j, b j]` with rational end points give data in the
sense of `GenericJets.JetData` (`GenericJets.JetData.ofContDiff`): at the left end points there is
nothing special. For one function `h` and the interval `[0, 1]` the general theorems say the
following (`GenericJets.isOMinimal_isPolynomiallyBounded_indicator`). Suppose that for any `N`
different numbers `z` in `[0, 1]` and every `m` the numbers `z` and the values at `z` of the first
`m` derivatives of `h`, beginning with `h` itself, have together at least the transcendence degree
`N * m` over the rational numbers. Then the expansion of the field of real numbers by the
restriction of `h` to `[0, 1]` is o-minimal and polynomially bounded.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set
open scoped ContDiff

namespace GenericJets

theorem hasDerivAt_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv i (by exact_mod_cast ENat.natCast_lt_top i)
    x).hasDerivAt

/-- Smooth functions `f j` on the intervals `[a j, b j]`. -/
noncomputable def JetData.ofContDiff {J : Type} (a b : J → ℚ) (hab : ∀ j, a j < b j) (f : J → ℝ → ℝ)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) : JetData J where
  a := a
  b := b
  a_lt_b := hab
  f j i := (Icc (a j : ℝ) (b j)).indicator (iteratedDeriv i (f j))
  hasDerivWithinAt j i x hx := by
    have hx' := Ioc_subset_Icc_self hx
    rw [indicator_of_mem hx']
    exact (hasDerivAt_iteratedDeriv (hf j) i x).hasDerivWithinAt.congr
      (fun y hy => indicator_of_mem hy _) (indicator_of_mem hx' _)
  hasLeftExpansion j := by
    have h1 : (a j : ℝ) ∈ Icc (a j : ℝ) (b j) := ⟨le_rfl, by exact_mod_cast (hab j).le⟩
    refine ⟨fun _ => 1, fun i => iteratedDeriv i (f j), fun _ => one_pos,
      fun x hx => (indicator_of_mem hx _).symm, fun i => (indicator_of_mem h1 _).symm,
      fun i => ((hf j).continuous_iteratedDeriv i
        (by exact_mod_cast (ENat.natCast_lt_top i).le)).continuousOn, fun i x _ => ?_⟩
    simpa using (hasDerivAt_iteratedDeriv (hf j) i x).hasDerivWithinAt
  f_of_notMem j i x hx := indicator_of_notMem hx _

/-- One smooth function on the interval `[0, 1]`. -/
noncomputable abbrev JetData.ofUnit (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) : JetData Unit :=
  .ofContDiff (fun _ => 0) (fun _ => 1) (fun _ => one_pos) (fun _ => h) fun _ => hh

/-- If a function `f` on an interval is generic, then the expansion of the field of real numbers by
`f` is o-minimal and polynomially bounded. Outside of the interval the values of `f` are zero. -/
theorem isOMinimal_isPolynomiallyBounded_of_isGeneric {D : JetData Unit} (hgen : D.IsGeneric) :
    letI := realFieldWith fun v : Fin 1 → ℝ => D.f () 0 (v 0)
    (realFieldLang 1).IsOMinimal ℝ ∧ (realFieldLang 1).IsPolynomiallyBounded := by
  let := jetStructure D.f
  have := orderedStructure D.f
  have h1 : (lang Unit).DefinableField ℝ :=
    ⟨DefinableFun.fun_symbol (L := lang Unit) (Fun.add : Fun Unit 2),
      DefinableFun.fun_symbol (L := lang Unit) (Fun.mul : Fun Unit 2)⟩
  have h2 : (lang Unit).IsOMinimal ℝ := isOMinimal_of_isGeneric hgen
  have h3 : (lang Unit).DefinableOver (univ : Set ℝ) fun v : Fin 1 → ℝ => D.f () 0 (v 0) :=
    (definableOver_iff_definableFun.2 (DefinableFun.fun_symbol (L := lang Unit)
      (Fun.jet () 0 : Fun Unit 1))).mono (empty_subset _)
  exact ⟨isOMinimal_realFieldWith h3,
    isPolynomiallyBounded_realFieldWith (isPolynomiallyBounded_of_isGeneric hgen) h3⟩

/-- If the smooth function `h` is generic on `[0, 1]`, then the expansion of the field of real
numbers by the restriction of `h` to `[0, 1]` is o-minimal and polynomially bounded. The restriction
is given by the function that is equal to `h` on `[0, 1]` and zero elsewhere. -/
theorem isOMinimal_isPolynomiallyBounded_indicator {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hgen : (JetData.ofUnit h hh).IsGeneric) :
    letI := realFieldWith fun v : Fin 1 → ℝ => (Icc (0 : ℝ) 1).indicator h (v 0)
    (realFieldLang 1).IsOMinimal ℝ ∧ (realFieldLang 1).IsPolynomiallyBounded := by
  have h1 : (JetData.ofUnit h hh).f () 0 = (Icc (0 : ℝ) 1).indicator h := by
    change (Icc ((0 : ℚ) : ℝ) ((1 : ℚ) : ℝ)).indicator (iteratedDeriv 0 h) = _
    rw [iteratedDeriv_zero, Rat.cast_zero, Rat.cast_one]
  have h2 := isOMinimal_isPolynomiallyBounded_of_isGeneric hgen
  rwa [h1] at h2

end GenericJets
