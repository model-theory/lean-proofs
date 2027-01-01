module

public import Formalized.Common.Simple.Rank
import Formalized.Common.Simple.Calculus

/-!
# The SU-rank and nonforking extensions

* `FirstOrder.Language.ForkRankGE.of_forkIndep`: a nonforking extension of a type has the same
  SU-rank.
* `FirstOrder.Language.forkIndep_of_forkRankGE`: if the type of `U` over `B` has at least the finite
  SU-rank `n` and the type of `U` over `A ⊆ B` does not have SU-rank `n + 1`, then the type of `U`
  over `B` does not fork over `A`.
-/

@[expose] public section

universe u v w

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A B U V : Set 𝕄} {n : ℕ}
  {κ : Cardinal.{w}}

theorem ForkRankGE.mono_left (h : L.ForkRankGE κ n U A) (hU : U ⊆ V) : L.ForkRankGE κ n V A := by
  induction n generalizing A with
  | zero => trivial
  | succ n ih =>
    obtain ⟨D, hD, hAD, hUD, h⟩ := h
    exact ⟨D, hD, hAD, fun h' => hUD (h'.mono_left hU), ih h⟩

/-- An automorphism preserves the SU-rank. -/
theorem ForkRankGE.map (h : L.ForkRankGE κ n U A) (σ : 𝕄 ≃[L] 𝕄) :
    L.ForkRankGE κ n (σ '' U) (σ '' A) := by
  induction n generalizing A with
  | zero => trivial
  | succ n ih =>
    obtain ⟨D, hD, hAD, hf, h⟩ := h
    exact ⟨σ '' D, inferInstance, image_mono hAD,
      fun h' => hf ((IndepOf.image_iff forkSmall_isInvariant σ).1 h'), ih h⟩

theorem ForkRankGE.map_iff {σ : 𝕄 ≃[L] 𝕄} :
    L.ForkRankGE κ n (σ '' U) (σ '' A) ↔ L.ForkRankGE κ n U A := by
  refine ⟨fun h => ?_, fun h => h.map σ⟩
  have := h.map σ.symm
  rwa [Equiv.symm_image_image, Equiv.symm_image_image] at this

theorem forkIndep_of_forkRankGE [SmallerThan κ B] (hAB : A ⊆ B) (h : L.ForkRankGE κ n U B)
    (h' : ¬ L.ForkRankGE κ (n + 1) U A) : L.ForkIndep A U B := by
  by_contra hf
  exact h' ⟨B, inferInstance, hAB, hf, h⟩

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ A]
  [SmallerThan κ B] [SmallerThan κ U]

include κ

/-- A nonforking extension of a type has at least the same SU-rank. -/
theorem ForkRankGE.of_forkIndep (h : L.ForkRankGE κ n U A) (hB : L.ForkIndep A U B) :
    L.ForkRankGE κ n U (A ∪ B) := by
  induction n generalizing A with
  | zero => trivial
  | succ n ih =>
    obtain ⟨D, hD, hAD, hUD, h⟩ := h
    -- a copy of `D` over `A ∪ U` that is independent from `B`
    obtain ⟨σ, hσ, hσB⟩ := exists_fixes_forkIndep L (A ∪ U) D B
    have hσA : σ '' A = A := (hσ.mono subset_union_left).image_eq
    have hσU : σ '' U = U := (hσ.mono subset_union_right).image_eq
    have hAD' : A ⊆ σ '' D := hσA ▸ image_mono hAD
    have h₁ : ¬ L.ForkIndep A U (σ '' D) := fun h' => hUD <| by
      refine (IndepOf.image_iff forkSmall_isInvariant σ).1 ?_
      rw [hσA, hσU]
      exact h'
    have h₂ : L.ForkRankGE κ n U (σ '' D) := by
      rw [← hσU]
      exact h.map σ
    have h₃ : L.ForkIndep (σ '' D) U B := by indep only [hσB, hB, hAD']
    exact ⟨σ '' D ∪ B, inferInstance, union_subset_union_left B hAD',
      fun h' => h₁ (by indep only [h', hB, hAD']), ih h₂ h₃⟩

end FirstOrder.Language
