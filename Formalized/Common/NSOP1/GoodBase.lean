module

public import Formalized.Common.NSOP1.JointExtension
public import Formalized.Common.NSOP1.Lascar

/-!
# Joint extension and amalgamation over good bases

Let `𝕄` be a monster model in which no formula has the property SOP₁, and let `E` be a small set
that is a good base (`FirstOrder.Language.IsGoodBase`): the existence axiom is true in `𝕄`, or `E`
is a model. This file contains the two theorems on Kim-independence over good bases that have
different proofs in these two cases.

* `FirstOrder.Language.KimIndepSet.exists_isModelSet_three`: **joint extension.** If `Y` is
  Kim-independent over `E` from each of three sets, then some small model that contains `E ∪ Y` has
  the same property.
* `FirstOrder.Language.KimIndepSet.exists_conjOver_models`: **amalgamation over two models.** Let
  `N₀` and `N₁` be small models that contain `E` and are Kim-independent over `E`. Let `z₀` and `z₁`
  be tuples with the same Lascar strong type over `E` that are Kim-independent over `E` from `N₀`
  and from `N₁`. Then there is a tuple `z` with the type of `z₀` over `N₀` and the type of `z₁` over
  `N₁` that is Kim-independent from `N₁` over `N₀` and from `N₀` over `N₁`.

If the existence axiom is true, then there is a small model that contains `E ∪ Y` and is independent
from the three sets over `E ∪ Y` in the sense of nonforking. This gives the first theorem. The
second one is a special case of a theorem of B. Kim
(`FirstOrder.Language.KimIndepSet.exists_conjOver_sets`). If `E` is a model, then the theorems are
`FirstOrder.Language.KimIndepModel.exists_isModelSet_three` and
`FirstOrder.Language.KimIndepModel.exists_conjOver_models`.
-/

@[expose] public section

universe u v w u₁

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {E Y A B C N₀ N₁ : Set 𝕄}
  {γ : Type u₁} {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [IsNSOP1In L 𝕄]
  [IsGoodBase L E] [SmallerThan κ E]

include κ

/-- **Joint extension** over a good base `E`. Let `Y` be Kim-independent over `E` from each of the
sets `A`, `B` and `C`. Then `E ∪ Y` is contained in a small model that is Kim-independent over `E`
from each of these sets. -/
theorem KimIndepSet.exists_isModelSet_three [SmallerThan κ Y] [SmallerThan κ A] [SmallerThan κ B]
    [SmallerThan κ C] (hA : L.KimIndepSet E Y A) (hB : L.KimIndepSet E Y B)
    (hC : L.KimIndepSet E Y C) : ∃ N : Set 𝕄, IsModelSet L N ∧ SmallerThan κ N ∧ E ∪ Y ⊆ N ∧
      L.KimIndepSet E N A ∧ L.KimIndepSet E N B ∧ L.KimIndepSet E N C := by
  obtain _ | _ := IsGoodBase.hasExistenceIn_or_isModelSet (L := L) (E := E)
  · obtain ⟨N, hN, hsmall, hsub, h⟩ := exists_isModelSet_forkIndep L (E ∪ Y) (A ∪ B ∪ C)
    have key {D : Set 𝕄} [SmallerThan κ D] (hD : L.KimIndepSet E Y D) (hD' : D ⊆ A ∪ B ∪ C) :
        L.KimIndepSet E N D :=
      (hD.union_of_forkIndep (h.mono_right hD')).mono_left subset_union_right
    exact ⟨N, hN, hsmall, hsub, key hA (subset_union_left.trans subset_union_left),
      key hB (subset_union_right.trans subset_union_left), key hC subset_union_right⟩
  · simp only [kimIndepSet_iff_kimIndepModel] at hA hB hC ⊢
    exact hA.exists_isModelSet_three hB hC

/-- **Amalgamation over two models** that contain the good base `E`. Let `N₀` and `N₁` be
Kim-independent over `E`. Let `z₀` and `z₁` have the same Lascar strong type over `E`, and let `zᵢ`
be Kim-independent from `Nᵢ` over `E`. Then there is `z` with the type of `zᵢ` over `Nᵢ` that is
Kim-independent from `N₁` over `N₀` and from `N₀` over `N₁`. -/
theorem KimIndepSet.exists_conjOver_models [IsModelSet L N₀] [IsModelSet L N₁] [SmallerThan κ N₀]
    [SmallerThan κ N₁] [SmallerThan κ γ] (h₀ : E ⊆ N₀) (h₁ : E ⊆ N₁) (h : L.KimIndepSet E N₀ N₁)
    {z₀ z₁ : γ → 𝕄} (hz : L.SameLascarType E z₀ z₁) (hz₀ : L.KimIndepSet E (range z₀) N₀)
    (hz₁ : L.KimIndepSet E (range z₁) N₁) :
    ∃ z : γ → 𝕄, L.ConjOver N₀ z₀ z ∧ L.ConjOver N₁ z₁ z ∧ L.KimIndepModel N₀ (range z) N₁ ∧
      L.KimIndepModel N₁ (range z) N₀ := by
  obtain _ | _ := IsGoodBase.hasExistenceIn_or_isModelSet (L := L) (E := E)
  · obtain ⟨z, hz⟩ := KimIndepSet.exists_conjOver_sets hz hz₀ hz₁ h
    rw [union_eq_self_of_subset_left h₀, union_eq_self_of_subset_left h₁,
      kimIndepSet_iff_kimIndepModel, kimIndepSet_iff_kimIndepModel] at hz
    exact ⟨z, hz⟩
  · rw [kimIndepSet_iff_kimIndepModel] at h hz₀ hz₁
    exact h.exists_conjOver_models h₀ h₁ (conjOver_iff_sameTypeOver.2 hz.sameTypeOver) hz₀ hz₁

end FirstOrder.Language
