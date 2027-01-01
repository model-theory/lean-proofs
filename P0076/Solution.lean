module

public import Formalized.Common.VCMinimalMonster
public import Formalized.P0076

/-!
# Dense cyclic orders are not weakly VC-minimal

The theorems of `P0076.Challenge` with their proofs. The definitions come from
`Formalized.Common.VCMinimal` and `Formalized.P0076.CyclicOrder`, and the proofs from
`Formalized.P0076`.

The file `Formalized.Common.VCMinimalMonster` is not needed for the proofs. It shows that the
definitions of these properties agree with those in a monster model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0076

theorem exists_theory_of_denseCyclicOrders :
    ∃ T : cyclicLang.Theory,
      (∀ (M : Type) [cyclicLang.Structure M],
        M ⊨ T ↔ IsDenseCyclicOrder (C : M → M → M → Prop)) ∧
      T.IsComplete ∧ T.HasLowVCDensity ∧ T.IsDpMinimal ∧ T.IsConvexlyOrderable ∧
      ¬ T.IsWeaklyVCMinimal :=
  ⟨denseCyclicOrder, fun _ _ => model_denseCyclicOrder_iff, isComplete_denseCyclicOrder,
    hasLowVCDensity_denseCyclicOrder, isDpMinimal_denseCyclicOrder,
    isConvexlyOrderable_denseCyclicOrder, not_isWeaklyVCMinimal_denseCyclicOrder⟩

theorem not_forall_isDpMinimal_isWeaklyVCMinimal :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory),
      T.IsComplete → T.IsDpMinimal → T.IsWeaklyVCMinimal :=
  question_one

theorem not_forall_hasLowVCDensity_isWeaklyVCMinimal :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory),
      T.IsComplete → T.HasLowVCDensity → T.IsWeaklyVCMinimal :=
  question_two

theorem not_forall_isConvexlyOrderable_isWeaklyVCMinimal :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory),
      T.IsComplete → T.IsConvexlyOrderable → T.IsWeaklyVCMinimal :=
  question_convexlyOrderable

end P0076
