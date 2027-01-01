module

public import Formalized.P0069.Full.Language

/-!
# Integrals of definable functions need not be definable in any o-minimal structure

The theorems of `P0069.Challenge` with their proofs. The definitions come from the library PaperLib
and from the files of `Formalized`, and the proofs are in `Formalized.P0069.Full`. The comparison of
the two files checks that the definitions there and the ones in `P0069.Challenge` are the same.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language
open scoped ContDiff

universe u v

namespace P0069

theorem exists_smooth_integral_not_definable :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (letI := realFieldWith (onUnit h);
        (realFieldLang 1).IsOMinimal ℝ ∧ (realFieldLang 1).IsPolynomiallyBounded) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ B : (Fin n → ℝ) → ℝ,
        (∀ x, B x = ∫ t in (0 : ℝ)..1, h (1 / (1 + ∑ i, x i ^ 2 + t ^ 2))) →
        (∀ (L : Language.{u, v}) [L.IsOrdered] [L.Structure ℝ] [L.OrderedStructure ℝ],
          L.IsOMinimal ℝ → ¬ (univ : Set ℝ).Definable L {v : Fin n ⊕ Unit → ℝ |
            v (.inr ()) = B fun i => v (.inl i)}) ∧
        letI := realFieldWith B
        (∅ : Set ℝ).Definable₁ (realFieldLang n) (range ((↑) : ℤ → ℝ)) :=
  exists_smooth_counterexample

theorem exists_integral_not_definable_square :
    ∃ (L : Language.{0, 0}) (_ : L.IsOrdered) (_ : L.Structure ℝ) (_ : L.OrderedStructure ℝ)
      (f : ℝ → ℝ → ℝ),
      L.IsOMinimal ℝ ∧
      (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 + v 1 = v 2} ∧
      (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 * v 1 = v 2} ∧
      Continuous (Function.uncurry f) ∧
      (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 2 = f (v 0) (v 1)} ∧
      ∀ (L' : Language.{u, v}) [L'.IsOrdered] [L'.Structure ℝ] [L'.OrderedStructure ℝ],
        L'.IsOMinimal ℝ → ¬ (univ : Set ℝ).Definable L' {v : Fin 2 → ℝ |
          v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = ∫ t in (0 : ℝ)..1, f (v 0) t} :=
  exists_counterexample_square

theorem definable_fracIntegral_nat {L : Language.{u, v}} [L.IsOrdered] [L.Structure ℝ]
    [L.OrderedStructure ℝ] (hO : L.IsOMinimal ℝ)
    (hadd : (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 + v 1 = v 2})
    (hmul : (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 * v 1 = v 2}) (hP : L.IsPfaffianClosed)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfd : (univ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = f (v 0)})
    {k : ℕ} (hk : 1 ≤ k) : (univ : Set ℝ).Definable L
      {v : Fin 2 → ℝ | v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = fracIntegral k f (v 0)} :=
  definable_fracIntegral_of_isPfaffianClosed hO hadd hmul hP hf hfd hk

theorem exists_fracIntegral_eq {α : ℝ} (hα : 0 < α) (hα' : ∀ k : ℤ, α ≠ k) {c d : ℝ}
    (hc : 0 < c) (hd : d ≤ 1) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ (Icc c d)) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (letI := realFieldWith (onUnit h);
        (realFieldLang 1).IsOMinimal ℝ ∧ (realFieldLang 1).IsPolynomiallyBounded) ∧
      ∀ x ∈ Icc c d, fracIntegral α h x = φ x :=
  exists_oMinimal_fracIntegral_eq hα hα' hc hd hφ

end P0069
