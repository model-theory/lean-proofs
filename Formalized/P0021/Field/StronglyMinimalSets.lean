module

public import Formalized.Common.DefinableRelations
public import Formalized.Common.Trichotomy.Defs
public import Formalized.P0021.Basic
public import Formalized.P0021.Field.FormulaLanguage
public import Formalized.P0021.Field.SaturatedInterpretation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Formalized.Common.Monster
import Formalized.Common.Monster.Saturated
import Formalized.Common.ValuedFieldEmbedding
import Formalized.Common.ValuedFieldQE
import Formalized.P0021.Subsets.PlaneFamilies

/-!
# Strongly minimal sets in elementary extensions

Let the structure `N` be interpreted in the algebraically closed valued field `K`, and let `S` be a
strongly minimal set that is definable in an elementary extension `N₁` of `N` and not locally
modular. The extension `N₁` need not be interpretable in an extension of `K`. But we show that there
are an elementary extension `K₁` of `K` and a set with the same properties that is definable in the
structure `N₂` that is given in `K₁` by the same formulas as `N` in `K`
(`P0021.exists_stronglyMinimal_of_extension`).

*Proof.* For `K₁` we take a sufficiently saturated extension (`P0021.exists_isSaturated_extension`).
Then `N₂` is saturated as well (`P0021.SameDefinition.isSaturated`), and so there is an elementary
embedding of `N₁` in `N₂`. The formulas that define the set `S` in `N₁` define an elementary
extension of `S` in `N₂` (`P0021.exists_interpreted_extension`). It is strongly minimal and not
locally modular, because `S` has these properties.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language TauCeti

universe u v w w₁ u' v' w' u₂ v₂ w₂

namespace P0021

/-- Every algebraically closed valued field has a saturated elementary extension. -/
theorem exists_isSaturated_extension (K : Type u) [Field K] [IsAlgClosed K] [ValuedField K]
    (κ₀ : Cardinal.{max u w}) :
    ∃ (K₁ : Type (max u w)) (_ : Field K₁) (_ : IsAlgClosed K₁) (_ : ValuedField K₁)
      (κ : Cardinal.{max u w}) (j : K ↪ₑ[valLang] K₁), κ₀ < κ ∧ ℵ₀ < κ ∧ #(range j) < κ ∧
        valLang.IsSaturated κ K₁ ∧ (∀ x y, j (x + y) = j x + j y) ∧
        (∀ x y, j (x * y) = j x * j y) ∧ ∀ x, j x ∈ O K₁ ↔ x ∈ O K := by
  let κ : Cardinal.{max u w} := Order.succ (max ℵ₀ (max κ₀ (lift.{w} #K)))
  obtain ⟨K₁, S, ⟨j⟩, hK⟩ := exists_isMonster.{0, 0, u, w} (L := valLang) K κ
  have hmod : K ⊨ Theory.acvf := model_acvf (O K) ValuedField.ne_top
  have hmodK : K₁ ⊨ Theory.acvf := (j.theory_model_iff _).1 hmod
  obtain ⟨_, _, V, hV, rfl⟩ := exists_valStructure_eq_of_model_acvf K₁
  let _ : ValuedField K₁ := ⟨V, hV⟩
  obtain ⟨e, he, hVe⟩ := (O K).exists_ringHom_eq V j.toEmbedding
  refine ⟨K₁, _, inferInstance, _, κ, j, ?_, ?_, ?_, hK.isSaturated, fun x y => ?_, fun x y => ?_,
    fun x => ?_⟩
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _)
  · exact (le_max_left _ _).trans_lt (Order.lt_succ _)
  · refine lt_of_le_of_lt ?_ (((le_max_right _ _).trans (le_max_right _ _)).trans_lt
      (Order.lt_succ _))
    refine lift_le.{u}.1 ((mk_range_le_lift (f := j)).trans_eq ?_)
    rw [lift_lift]
  · exact ((he _).symm.trans (map_add e x y)).trans (congrArg₂ _ (he x) (he y))
  · exact ((he _).symm.trans (map_mul e x y)).trans (congrArg₂ _ (he x) (he y))
  · have h : x ∈ O K ↔ e x ∈ V := by
      rw [← hVe]
      rfl
    rw [h, he]
    rfl

/-- **Strongly minimal sets in elementary extensions.** Let the structure `N` be interpreted in the
algebraically closed valued field `K`. Let `N₁` be an elementary extension of `N`, and let `S` be a
strongly minimal structure that is interpreted in `N₁` and is not locally modular. Then there are an
elementary extension `K₁` of `K` and a strongly minimal structure `S₂` that is not locally modular
and is interpreted in the structure `N₂` that is defined in `K₁` by the same formulas as `N` in
`K`. Here we regard `N₂` as a structure for the language whose relation symbols are formulas. -/
theorem exists_stronglyMinimal_of_extension {K : Type u} [Field K] [IsAlgClosed K] [ValuedField K]
    {L : Language.{u', v'}} {N : Type w} [L.Structure N]
    (I : Trichotomy.InducedReduct valLang K L N)
    {N₁ : Type w₁} [L.Structure N₁] (j₁ : N ↪ₑ[L] N₁) {L' : Language.{u₂, v₂}} {S : Type w₂}
    [L'.Structure S] (Q : Trichotomy.InducedReduct L N₁ L' S) (hS : L'.IsStronglyMinimal S)
    (hlm : ¬ Trichotomy.IsLocallyModular L' S) :
    ∃ (K₁ : Type (max u w₁)) (_ : Field K₁) (_ : IsAlgClosed K₁) (_ : ValuedField K₁)
      (j : K ↪ₑ[valLang] K₁) (N₂ : Type (max u w₁)) (_ : (formulaLang L).Structure N₂)
      (C₁ : Set (Fin I.n → K₁)) (p₁ : (Fin I.n → K₁) → N₂) (S₂ : Type (max u w₁))
      (_ : (definableRel L' S).Structure S₂)
      (_ : Trichotomy.InducedReduct (formulaLang L) N₂ (definableRel L' S) S₂),
      (∀ x y, j (x + y) = j x + j y) ∧ (∀ x y, j (x * y) = j x * j y) ∧
        (∀ x, j x ∈ O K₁ ↔ x ∈ O K) ∧ SameDefinition j (formulaLang L) I.carrier I.proj C₁ p₁ ∧
          (definableRel L' S).IsStronglyMinimal S₂ ∧
            ¬ Trichotomy.IsLocallyModular (definableRel L' S) S₂ := by
  have _ : Infinite S := hS.1
  have _ : Nonempty N₁ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h₁ : Function.Surjective Q.proj := fun s => (Q.surjOn (mem_univ s)).imp fun _ h => h.2
    exact (Finite.of_surjective _ h₁).false
  have _ : Nonempty N := j₁.elementarilyEquivalent.nonempty_iff.2 inferInstance
  -- the structure that is defined in a saturated extension of `K`
  obtain ⟨K₁, _, _, _, κ, j, hκ₀, hκ, hj, hsat, hadd, hmul, hO⟩ :=
    exists_isSaturated_extension.{u, w₁} K (lift.{u} #N₁)
  obtain ⟨N₂, _, C₁, p₁, h₁⟩ := exists_interpreted_extension (L' := formulaLang L) j I.surjOn
    fun k T hT => isDefinableSetOver_iff_definable.2 (I.definable k T
      (isDefinableSetOver_iff_definable.1
        ((isDefinableSetOver_formulaLang_iff.1 hT).mono (empty_subset _))))
  obtain ⟨jN, -⟩ := h₁.exists_elementaryEmbedding
  have _ : Nonempty N₂ := ⟨jN (Classical.arbitrary N)⟩
  have hsat₂ := h₁.isSaturated hsat hκ hj
  -- the structure `N₁` is an elementary substructure of it
  obtain ⟨j₁'⟩ := nonempty_formulaLang_embedding j₁
  obtain ⟨J⟩ := hsat₂.exists_elementaryEmbedding hκ.le (N := N₁) (by
    have h := lift_lt.{max u w₁, w₁}.2 hκ₀
    rwa [lift_lift] at h)
    (j₁'.elementarilyEquivalent.symm.trans jN.elementarilyEquivalent)
  -- the extension of `S`
  obtain ⟨S₂, _, C₂, p₂, h₂⟩ := exists_interpreted_extension (L' := definableRel L' S) J Q.surjOn
    fun k T hT => isDefinableSetOver_formulaLang_iff.2 (isDefinableSetOver_iff_definable.2
      (Q.definable k T (isDefinableSetOver_iff_definable.1
        (isDefinableSetOver_definableRel_iff.1 hT))))
  obtain ⟨jS, -⟩ := h₂.exists_elementaryEmbedding
  exact ⟨K₁, _, inferInstance, _, j, N₂, _, C₁, p₁, S₂, _, h₂.inducedReduct, hadd, hmul, hO, h₁,
    jS.elementarilyEquivalent.isStronglyMinimal_iff.1 (isStronglyMinimal_definableRel hS),
    not_isLocallyModular_of_elementary hS jS hlm⟩

end P0021
