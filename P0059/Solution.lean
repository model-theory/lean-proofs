module

public import Formalized.Common.RosyExamples
public import Formalized.Common.SimpleNSOP1
public import Formalized.P0059

/-!
# A rosy NSOP₁ theory that is not simple

The theorems of `P0059.Challenge` with their proofs. The definitions come from
`Formalized.Common.SameType`, `Formalized.Common.Forking`, `Formalized.Common.Rosy`,
`Formalized.Common.WeakElimination`, `Formalized.Common.InvariantTypes`,
`Formalized.Common.KimForking` and `Formalized.Common.Monster`, and from the library TauCeti
(quantifier elimination and saturated structures). The proof of the first three theorems is in
`Formalized.P0059`, and that of the last one is in `Formalized.Common.SimpleNSOP1` and
`Formalized.Common.RosyExamples`. The comparison of the two files checks that the definitions there
and those in `P0059.Challenge` are the same.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe u v w

namespace P0059

theorem exists_nsop1_rosy_not_simple :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNSOP1 ∧ T.IsRosy ∧
      ¬ T.IsNTP2 ∧ ¬ T.IsSimple :=
  exists_isNSOP1_isRosy_not_isSimple

theorem not_forall_nsop1_rosy_simple :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsNSOP1 → T.IsRosy →
      T.IsSimple :=
  not_forall_isNSOP1_isRosy_isSimple

theorem exists_nsop1_rosy_not_hasStableKimForking :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧
      Theory.HasQuantifierElimination.{0} T ∧ T.HasWeakEliminationOfImaginaries ∧
      ¬ T.IsNTP2 ∧ ¬ T.IsSimple ∧ T.IsNSOP1 ∧ T.IsRosy ∧
      ∀ κ : Cardinal.{w}, ℵ₀ < κ →
        (∃ (𝕄 : Type w) (_ : L.Structure 𝕄) (_ : Nonempty 𝕄) (_ : 𝕄 ⊨ T), L.IsMonster κ 𝕄) ∧
        ∀ (𝕄 : Type w) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T], L.IsMonster κ 𝕄 →
          ¬ L.HasStableKimForkingIn 𝕄 κ :=
  let ⟨L, T, hL, hT, ⟨hQE, hW⟩, ⟨hTP, hS⟩, hN, hR, hK⟩ := exists_theory.{w}
  ⟨L, T, hL, hT, hQE, hW, hTP, hS, hN, hR, fun κ hκ =>
    ⟨let ⟨𝕄, h⟩ := hT.1.exists_isMonster κ; ⟨𝕄, inferInstance, inferInstance, inferInstance, h⟩,
      fun 𝕄 _ _ _ h => hK κ 𝕄 hκ h⟩⟩

theorem nsop1_and_rosy_of_simple (L : Language.{u, v}) (T : L.Theory) (h : T.IsSimple) :
    T.IsNSOP1 ∧ T.IsRosy :=
  ⟨h.isNSOP1, h.isRosy⟩

end P0059
