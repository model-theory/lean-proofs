module

public import Formalized.Common.GenericJets.AffineFamily
import PaperLib.Analysis.Calculus.BorelLemma

/-!
# Extension of smooth functions from an interval

A smooth function on a compact interval, with one-sided derivatives at the end points, is the
restriction of a smooth function on the real line (`P0069.exists_contDiff_eqOn`). By Borel's lemma
there are smooth functions on the real line with the same derivatives at the end points.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace P0069

/-- A smooth function on a compact interval extends to a smooth function on the real line. -/
theorem exists_contDiff_eqOn {φ : ℝ → ℝ} {c d : ℝ} (hφ : ContDiffOn ℝ ∞ φ (Icc c d)) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ EqOn ψ φ (Icc c d) := by
  rcases lt_or_ge c d with hcd | hcd
  swap
  · refine ⟨fun _ => φ c, contDiff_const, fun x hx => ?_⟩
    rw [le_antisymm (hx.2.trans hcd) hx.1]
  obtain ⟨u, hu, huc⟩ :=
    ContDiff.exists_contDiff_real_iteratedDeriv_eq (fun n => iteratedDerivWithin n φ (Icc c d) c) c
  obtain ⟨w, hw, hwd⟩ :=
    ContDiff.exists_contDiff_real_iteratedDeriv_eq (fun n => iteratedDerivWithin n φ (Icc c d) d) d
  let F (n : ℕ) (x : ℝ) : ℝ := if x < c then iteratedDeriv n u x else
    if x ≤ d then iteratedDerivWithin n φ (Icc c d) x else iteratedDeriv n w x
  have h1 (n : ℕ) : EqOn (F n) (iteratedDeriv n u) (Iic c) := fun x hx => by
    rcases (show x ≤ c from hx).lt_or_eq with h | h
    · simp only [F, h, ↓reduceIte]
    · simp only [F, h, lt_irrefl, hcd.le, ↓reduceIte, huc]
  have h2 (n : ℕ) : EqOn (F n) (iteratedDerivWithin n φ (Icc c d)) (Icc c d) := fun x hx => by
    simp only [F, hx.1.not_gt, hx.2, ↓reduceIte]
  have h3 (n : ℕ) : EqOn (F n) (iteratedDeriv n w) (Ici d) := fun x hx => by
    have hxc : ¬ x < c := (hcd.le.trans hx).not_gt
    rcases (show d ≤ x from hx).lt_or_eq with h | h
    · simp only [F, hxc, h.not_ge, ↓reduceIte]
    · simp only [F, ← h, hcd.not_gt, le_refl, ↓reduceIte, hwd]
  have hF (n : ℕ) (x : ℝ) : HasDerivAt (F n) (F (n + 1) x) x := by
    have h4 : HasDerivWithinAt (F n) (F (n + 1) x) (Iic c) x := by
      by_cases hx : x ∈ Iic c
      · rw [h1 (n + 1) hx]
        exact (GenericJets.hasDerivAt_iteratedDeriv hu n x).hasDerivWithinAt.congr (h1 n) (h1 n hx)
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [closure_Iic])
    have h5 : HasDerivWithinAt (F n) (F (n + 1) x) (Icc c d) x := by
      by_cases hx : x ∈ Icc c d
      · rw [h2 (n + 1) hx, iteratedDerivWithin_succ]
        refine HasDerivWithinAt.congr (DifferentiableWithinAt.hasDerivWithinAt ?_) (h2 n) (h2 n hx)
        exact hφ.differentiableOn_iteratedDerivWithin (by exact_mod_cast ENat.natCast_lt_top n)
          (uniqueDiffOn_Icc hcd) x hx
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [closure_Icc])
    have h6 : HasDerivWithinAt (F n) (F (n + 1) x) (Ici d) x := by
      by_cases hx : x ∈ Ici d
      · rw [h3 (n + 1) hx]
        exact (GenericJets.hasDerivAt_iteratedDeriv hw n x).hasDerivWithinAt.congr (h3 n) (h3 n hx)
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [closure_Ici])
    have h7 := (h4.union h5).union h6
    have h8 : Iic c ∪ Icc c d ∪ Ici d = univ := by
      rw [Iic_union_Icc_eq_Iic hcd.le, Iic_union_Ici]
    rwa [h8, hasDerivWithinAt_univ] at h7
  refine ⟨F 0, (GenericJets.contDiff_of_hasDerivAt hF).1, fun x hx => ?_⟩
  rw [h2 0 hx, iteratedDerivWithin_zero]

end P0069
