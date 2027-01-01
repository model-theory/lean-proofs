module

public import Formalized.P0077

/-!
# A convexly orderable theory that is not a reduct of a VC-minimal theory

The theorems of `P0077.Challenge` with their proofs. The definitions come from
`Formalized.Common.VCMinimal` and `Formalized.Vendor.PaperLib.ModelTheory.Stability`, and the proofs
from `Formalized.P0077`. The comparison of the two files checks that the definitions there and those
in `P0077.Challenge` are the same.
-/

@[expose] public section

open FirstOrder

universe u v

namespace P0077

theorem exists_convexlyOrderable_not_reduct :
    ∃ (L : Language.{0, 0}) (T : L.Theory), Countable L.Symbols ∧ T.IsComplete ∧
      T.IsConvexlyOrderable ∧ T.IsStable ∧ T.IsWeaklyVCMinimal ∧
      ∀ (L' : Language.{u, v}) (ι : L →ᴸ L') (T' : L'.Theory),
        (∀ σ : L.Sentence, T ⊨ᵇ σ ↔ T' ⊨ᵇ ι.onSentence σ) → ¬ T'.IsVCMinimal := by
  obtain ⟨L, T, hL, hT, hS, hC, hW, h⟩ := main.{u, v}
  exact ⟨L, T, hL, hT, hC, hS, hW, h⟩

theorem exists_convexlyOrderable_structure_not_reduct :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (_ : L.Structure M),
      Countable L.Symbols ∧ L.IsConvexlyOrderable M ∧
      ∀ (L' : Language.{u, v}) (ι : L →ᴸ L') [L'.Structure M] [ι.IsExpansionOn M],
        ¬ (L'.completeTheory M).IsVCMinimal :=
  ⟨lang, Point, inferInstance, inferInstance, inferInstance, isConvexlyOrderable Point,
    fun _ ι _ _ => not_isVCMinimal_completeTheory Point ι⟩

end P0077
