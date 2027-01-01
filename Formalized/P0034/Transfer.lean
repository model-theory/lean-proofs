module

public import Formalized.Common.PeanoMathlib.Extension
public import Formalized.Common.PeanoMathlib.Saturation
public import Formalized.P0034.Defs
public import Formalized.P0034.Main

/-!
# P0034: the notions of Mathlib and of Foundation

The theorem `P0034.exists_aut` is about formulas of the library Foundation. This file shows that its
hypotheses follow from those that are stated with the notions of Mathlib.

* `P0034.isStrong_of_isStrongCut`: strong cuts.
* `P0034.scl_coe_subset`: an elementary substructure is closed under definable functions.
* `P0034.scl_fixedPoints_subset`, `P0034.isElementary_fixedPoints`: the fixed points of an
  automorphism form an elementary substructure.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open FFL.FirstOrder (Semiformula ArithmeticSemisentence)
open FFL.FirstOrder.Arithmetic (scl DefFun DefPred IsNonstandardElement aut)
open scoped FFL.FirstOrder.Arithmetic

namespace P0034

variable {M : Type} [PA.Model M]

/-- A strong cut in the sense of `PA.IsStrongCut` gives the property that the proof uses. -/
theorem isStrong_of_isStrongCut {M : Type} [i : PA.Model M]
    (h : PA.IsStrongCut (Set.range ((↑) : ℕ → M))) :
    haveI := PA.models_peano M; IsStrong M := by
  have := PA.models_peano M
  intro f hf
  obtain ⟨c, hc, hfc⟩ := h.exists_bound f
    (PA.definable₂_iff.mpr ((hf.retraction ![1, 0]).of_iff fun v ↦ eq_comm))
  refine ⟨c, (PA.isNonstandardElement_iff c).mpr fun n ↦ hc _ ⟨n, rfl⟩, fun n ↦ ?_⟩
  have hn (n : ℕ) := PA.natCast_congr (M := M) (PA.modelOfPeano M).toCommSemiring
    i.toCommSemiring rfl rfl rfl n
  exact (hfc n ⟨n, rfl⟩).imp (fun ⟨m, hm⟩ ↦ ⟨m, (congrArg f (hn n)).trans (hm.symm.trans
    (hn m).symm)⟩) fun h ↦ h.trans_eq (congrArg f (hn n)).symm

/-- An elementary substructure is closed under all functions that are definable without
parameters. -/
theorem scl_coe_subset (A : PA.lang.ElementarySubstructure M) :
    haveI := PA.models_peano M; scl (A : Set M) ⊆ A := by
  have := PA.models_peano M
  rintro _ ⟨k, a, f, ha, ⟨φ, hφ⟩, rfl⟩
  let ψ : PA.lang.BoundedFormula Empty (k + 1) := PA.toFormula φ true
  let b (i : Fin k) : A := ⟨a i.rev, ha _⟩
  have h (y : M) : ψ.Realize Empty.elim (Fin.snoc (a ∘ Fin.rev) y) ↔ y = f a := by
    rw [← PA.vecCons_comp_rev]
    exact (PA.realize_toFormula_empty φ (y :> a)).trans (hφ y a)
  have h₁ : ψ.ex.Realize (Empty.elim : Empty → A) b := by
    rw [← A.subtype.map_boundedFormula, BoundedFormula.realize_ex]
    have h₂ := (h (f a)).mpr rfl
    exact ⟨f a, by convert h₂; rfl⟩
  obtain ⟨y, hy⟩ := BoundedFormula.realize_ex.mp h₁
  rw [← A.subtype.map_boundedFormula] at hy
  have h₂ : (y : M) = f a := (h y).mp (by
    convert hy
    exact (Fin.comp_snoc A.subtype b y).symm)
  exact h₂ ▸ y.2

/-- The fixed points of an automorphism are closed under all functions that are definable without
parameters. -/
theorem scl_fixedPoints_subset (f : RingAut M) :
    haveI := PA.models_peano M; scl (PA.fixedPoints f : Set M) ⊆ PA.fixedPoints f := by
  have := PA.models_peano M
  intro y hy
  exact FFL.FirstOrder.Arithmetic.aut_eqOn_scl (g := f.toEquiv) (h := 1)
    ⟨map_add f, map_mul f⟩ (one_mem _) (fun x hx ↦ hx) y hy

/-- A substructure that is closed under all functions that are definable without parameters is an
elementary substructure. -/
theorem isElementary_of_scl_subset (S : PA.lang.Substructure M)
    (hS : haveI := PA.models_peano M; scl (S : Set M) ⊆ S) : S.IsElementary := by
  have := PA.models_peano M
  refine S.isElementary_of_exists fun n φ x a ha ↦ ?_
  obtain ⟨ψ, rfl⟩ := PA.toFormula_surjective φ
  have h (y : M) : (PA.toFormula ψ true).Realize default (Fin.snoc ((↑) ∘ x) y : _ → M) ↔
      M ⊧/(y :> fun i ↦ (x i.rev : M)) ψ := by
    rw [← PA.realize_toFormula_empty, PA.vecCons_comp_rev,
      show (fun i ↦ (x i.rev : M)) ∘ Fin.rev = (↑) ∘ x from funext fun i ↦ by simp,
      Subsingleton.elim (Empty.elim : Empty → M) default]
  obtain ⟨b, hb, hb'⟩ := FFL.FirstOrder.Arithmetic.exists_mem_scl (X := (S : Set M))
    (P := fun v ↦ M ⊧/v ψ) ⟨ψ, fun _ ↦ Iff.rfl⟩ (b := fun i ↦ (x i.rev : M))
      (fun i ↦ FFL.FirstOrder.Arithmetic.subset_scl _ (x i.rev).2) ⟨a, (h a).mp ha⟩
  exact ⟨⟨b, hS hb⟩, (h b).mpr hb'⟩

end P0034
