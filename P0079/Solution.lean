module

public import Formalized.P0079

/-!
# An unstable theory whose generic automorphisms are axiomatizable

The theorems of `P0079.Challenge` with their proofs. The definition of symplectic spaces is repeated
here, and `model_sympTheory_iff_isSymplecticSpace` shows that the infinite symplectic spaces are the
models of the theory `P0079.sympTheory` of the library. All other definitions come from
`Formalized.Vendor.PaperLib.ModelTheory.Stability`, `Formalized.Common.IndependenceProperty`,
`Formalized.Common.DividingLines`, `Formalized.Common.Automorphism`,
`Formalized.Vendor.TauCeti.ModelTheory.ModelCompleteness`,
`Formalized.Vendor.TauCeti.ModelTheory.ModelCompleteness.Companion` and `Formalized.P0079.Theory`,
and the proofs from `Formalized.P0079`. The comparison of the two files checks that the definitions
are the same as in `P0079.Challenge`.
-/

@[expose] public noncomputable section

open FirstOrder

namespace P0079

open FirstOrder.Language Structure

/-- The structure `M` is a **symplectic space** over the field with two elements: it is a vector
space over this field with a bilinear form `B` that is alternating (`B v v = 0` for all `v`) and
nondegenerate (for every `v ≠ 0` there is some `w` with `B v w ≠ 0`). The symbols `zero` and `add`
have their usual meaning, and `one` is the relation `B v w = 1`. -/
def IsSymplecticSpace (M : Type*) [sympLanguage.Structure M] : Prop :=
  ∃ (_ : AddCommGroup M) (_ : Module (ZMod 2) M) (B : LinearMap.BilinForm (ZMod 2) M),
    (∀ v, B v v = 0) ∧ (∀ v, v ≠ 0 → ∃ w, B v w ≠ 0) ∧
    funMap (L := sympLanguage) (M := M) SympFunc.zero ![] = 0 ∧
    (∀ v w : M, funMap (L := sympLanguage) SympFunc.add ![v, w] = v + w) ∧
    ∀ v w : M, RelMap (L := sympLanguage) SympRel.one ![v, w] ↔ B v w = 1

/-- The models of the theory `P0079.sympTheory` are the infinite symplectic spaces. -/
theorem model_sympTheory_iff_isSymplecticSpace {M : Type*} [sympLanguage.Structure M] :
    M ⊨ sympTheory ↔ Infinite M ∧ IsSymplecticSpace M := by
  have eta : ∀ x : Fin 2 → M, ![x 0, x 1] = x := fun x =>
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [model_sympTheory_iff]
  constructor
  · rintro ⟨i₁, i₂, B, hB, h₁, h₂, h₃⟩
    refine ⟨h₃, i₁, i₂, B, h₁, fun v hv => ?_, hB.funMap_zero _, fun v w => hB.funMap_add _,
      fun v w => hB.relMap_one _⟩
    obtain ⟨w, hw⟩ := h₂ v hv
    exact ⟨w, hw ▸ one_ne_zero⟩
  · rintro ⟨h₃, i₁, i₂, B, h₁, h₂, h₄, h₅, h₆⟩
    refine ⟨i₁, i₂, B, ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩, h₁, fun v hv => ?_, h₃⟩
    · rw [Subsingleton.elim x ![] ]
      exact h₄
    · rw [← eta x]
      exact h₅ _ _
    · rw [← eta x]
      exact h₆ _ _
    · obtain ⟨w, hw⟩ := h₂ v hv
      exact ⟨w, (k_eq_zero_or_one _).resolve_left hw⟩

theorem exists_unstable_modelCompanion_withAut :
    ∃ T : sympLanguage.Theory,
      (∀ (M : Type) [sympLanguage.Structure M], M ⊨ T ↔ Infinite M ∧ IsSymplecticSpace M) ∧
      T.IsComplete ∧
      (∀ (n : ℕ) (φ : sympLanguage.Formula (Fin n)),
        ∃ ψ : sympLanguage.Formula (Fin n), ψ.IsQF ∧ φ ⇔[T] ψ) ∧
      T.IsModelComplete ∧ ¬ T.IsStable ∧ ¬ T.IsNIP ∧ ¬ T.IsNFCP ∧
      ∃ S : sympLanguage.withAut.Theory, S.IsModelCompanion T.withAut ∧ S.IsComplete :=
  ⟨sympTheory, fun _ _ => model_sympTheory_iff_isSymplecticSpace, isComplete_sympTheory,
    fun _ φ => (sympTheory.isQFEquivalent_iff φ).1
      ((Theory.hasQuantifierElimination_iff _).1 hasQuantifierElimination_sympTheory φ),
    isModelComplete_sympTheory, not_isStable_sympTheory, not_isNIP_sympTheory,
    not_isNFCP_sympTheory, iterCompanion 1, isModelCompanion_iterCompanion 1,
    isComplete_iterCompanion 1⟩

theorem not_forall_modelCompanion_withAut_isStable :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsModelComplete →
      (∃ S : L.withAut.Theory, S.IsModelCompanion T.withAut) → T.IsStable :=
  not_kikyo_pillay_conjecture

theorem not_forall_fcp_not_modelCompanion_withAut :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsModelComplete → ¬ T.IsNFCP →
      ¬ ∃ S : L.withAut.Theory, S.IsModelCompanion T.withAut :=
  not_kikyo_pillay_conjecture_fcp

end P0079
