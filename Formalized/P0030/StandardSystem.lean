module

public import Formalized.Common.PeanoMathlib.Extension
public import Formalized.P0027.Extensions
public import Formalized.P0030.Defs

/-!
# P0030: the sets in the standard system have codes

Let `M` be a nonstandard model of Peano arithmetic. The standard system of `M` consists of the sets
`D ∩ ℕ`, where `D` is a definable subset of `M`. Every element `B` of `M` is the code of a finite
set in the sense of `M`: the elements of this set are the positions of the digit `1` in the binary
expansion of `B`. By induction in `M`, every bounded part of a definable set has a code. So the
standard system also consists of the sets `{n : ℕ | n ∈ B}` with `B` in `M`
(`P0030.standardSystem_eq`).

The models of Peano arithmetic in the definitions of `Formalized.P0030.Defs` are those of Mathlib
(`PA.Model`). Our library has most facts for the models in the sense of the library Foundation.
`P0030.exists_model_standardSystem_eq` is the passage from there to `PA.Model`, and
`P0030.standardSystem_eq` is used for the other direction.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0030

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Every bounded part of a definable set has a code. -/
theorem exists_mem_iff_of_definable {P : M → Prop} (hP : ℒₒᵣ-predicate P) (b : M) :
    ∃ s : M, ∀ x, x ∈ s ↔ x < b ∧ P x := by
  classical
  have hS : ℒₒᵣ-predicate fun b : M => ∃ s : M, ∀ x, x ∈ s ↔ x < b ∧ P x := by
    have h₁ : ℒₒᵣ-relation fun x s : M => x ∈ s :=
      definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)
    have h₂ : ℒₒᵣ-relation fun x b : M => x < b := Language.Definable.lt
    apply Language.Definable.exs
    apply Language.Definable.all
    exact (h₁.retraction ![0, 1]).biconditional ((h₂.retraction ![0, 2]).and (hP.retraction ![0]))
  refine definable_induction hS ⟨∅, by simp⟩ ?_ b
  rintro b ⟨s, hs⟩
  by_cases hb : P b
  · refine ⟨insert b s, fun x => ?_⟩
    simp only [mem_bitInsert_iff, hs, lt_succ_iff_le, le_iff_eq_or_lt]
    constructor
    · rintro (rfl | h)
      · exact ⟨.inl rfl, hb⟩
      · exact ⟨.inr h.1, h.2⟩
    · rintro ⟨rfl | h, h'⟩
      · exact .inl rfl
      · exact .inr ⟨h, h'⟩
  · refine ⟨s, fun x => ?_⟩
    simp only [hs, lt_succ_iff_le, le_iff_eq_or_lt]
    constructor
    · exact fun h => ⟨.inr h.1, h.2⟩
    · rintro ⟨rfl | h, h'⟩
      · exact absurd h' hb
      · exact ⟨h, h'⟩

/-- The trace on the natural numbers of a definable set of a nonstandard model belongs to the
standard system. -/
theorem setOf_mem_standardSystem {e : M} (he : IsNonstandardElement e) {P : M → Prop}
    (hP : ℒₒᵣ-predicate P) : {n : ℕ | P n} ∈ P0027.standardSystem M := by
  obtain ⟨B, hB⟩ := exists_mem_iff_of_definable hP e
  exact ⟨B, Set.ext fun n => ((hB n).trans (and_iff_right (he n))).symm⟩

end

/-- **The standard system and codes.** In a nonstandard model of Peano arithmetic, the sets `D ∩ ℕ`
with a definable set `D` are the sets of natural numbers that are coded by elements of the model. -/
theorem standardSystem_eq (M : Type*) [i : PA.Model M] (hn : PA.IsNonstandard M) :
    PA.standardSystem M = (haveI := PA.models_peano M; P0027.standardSystem M) := by
  have := PA.models_peano M
  have hcast (n : ℕ) : ((n : ℕ) : M) = (letI := (PA.modelOfPeano M).toCommSemiring; (n : M)) :=
    PA.natCast_congr i.toCommSemiring (PA.modelOfPeano M).toCommSemiring rfl rfl rfl n
  ext A
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨e, he⟩ := hn
    obtain ⟨B, hB⟩ := exists_mem_iff_of_definable (PA.definable₁_iff.1 hD) e
    refine ⟨B, Set.ext fun n => ?_⟩
    have hn := (PA.isNonstandardElement_iff e).2 he n
    change (n : M) ∈ D ↔ _
    rw [hcast]
    exact ((hB _).trans (and_iff_right hn)).symm
  · rintro ⟨B, rfl⟩
    have h : ℒₒᵣ-predicate fun x : M => x ∈ B :=
      definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)
    refine ⟨{x | x ∈ B}, PA.definable₁_iff.2 h, Set.ext fun n => ?_⟩
    change _ ↔ (n : M) ∈ B
    rw [hcast]
    exact Iff.rfl

/-- A nonstandard model of Peano arithmetic in the sense of Foundation is one in the sense of
Mathlib, with the same standard system. -/
theorem exists_model_standardSystem_eq (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (hn : ∃ e : M, IsNonstandardElement e) :
    ∃ _ : PA.Model M, PA.IsNonstandard M ∧ PA.standardSystem M = P0027.standardSystem M := by
  let i : PA.Model M := PA.modelOfPeano M
  have h : PA.IsNonstandard M := hn
  exact ⟨i, h, standardSystem_eq M h⟩

end P0030
