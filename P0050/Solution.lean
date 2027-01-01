module

public import Formalized.P0050
public import Formalized.P0050.Source

/-!
# A dp-minimal theory without a linear bound on the number of types

The theorems of `P0050.Challenge` with their proofs. The definitions come from
`Formalized.Common.VCMinimalBasic`, `Formalized.Common.DpRank` and `Formalized.P0050.Defs`, and the
proofs from `Formalized.P0050` and `Formalized.Common.DpRank`. The comparison of the two files
checks that the definitions there and those in `P0050.Challenge` are the same.

The theorems do not need the file `Formalized.P0050.Source`. It is loaded here because it contains
the definitions of Guingona and Hill in a monster model and the proof that they agree with those in
`P0050.Challenge`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v

namespace P0050

theorem exists_dpMinimal_not_vcDensityLE_one :
    ∃ T : Language.graph.Theory, Theory.simpleGraph ⊆ T ∧ T.IsComplete ∧
      T.DpRankLE (∅ : Set (Language.graph.Formula (Fin 1))) 1 ∧ ¬ T.HasVCDensityLEOn ∅ edge 1 := by
  obtain ⟨T, hG, hT, hdp, hE⟩ := exists_dpMinimal_theory
  exact ⟨T, hG, hT, Theory.isDpMinimal_iff_dpRankLE.1 hdp,
    fun h => hE (Theory.hasVCDensityLEOn_empty.1 h)⟩

theorem not_forall_dpRankLE_one_iff :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete →
      ∀ (l : ℕ) (p : Set (L.Formula (Fin l))),
        T.DpRankLE p 1 ↔ ∀ (m : ℕ) (φ : L.Formula (Fin l ⊕ Fin m)), T.HasVCDensityLEOn p φ 1 := by
  intro H
  obtain ⟨T, -, hT, hdp, hE⟩ := exists_dpMinimal_not_vcDensityLE_one
  exact hE ((H _ T hT 1 ∅).1 hdp 1 edge)

theorem not_forall_dpMinimal_iff :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete →
      (T.DpRankLE (∅ : Set (L.Formula (Fin 1))) 1 ↔
        ∀ (l m : ℕ) (φ : L.Formula (Fin l ⊕ Fin m)), T.HasVCDensityLEOn ∅ φ l) := by
  intro H
  obtain ⟨T, -, hT, hdp, hE⟩ := exists_dpMinimal_not_vcDensityLE_one
  exact hE ((H _ T hT).1 hdp 1 1 edge)

theorem dpRankLE_of_forall_vcDensityLE (L : Language.{u, v}) (T : L.Theory) (l : ℕ)
    (p : Set (L.Formula (Fin l))) (n : ℕ)
    (h : ∀ (m : ℕ) (φ : L.Formula (Fin l ⊕ Fin m)), T.HasVCDensityLEOn p φ n) : T.DpRankLE p n :=
  Theory.dpRankLE_of_hasVCDensityLEOn h

end P0050
