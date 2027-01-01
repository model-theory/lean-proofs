module

public import Mathlib.ModelTheory.ElementaryMaps
public import Formalized.Common.PeanoMathlib.Model

/-!
# Structures that are elementarily equivalent to a model of Peano arithmetic

* `PA.exists_model_eq`: let `N` be a structure for the language `PA.lang` of Mathlib that satisfies
  the same sentences as some model of Peano arithmetic. Then `N` is itself a model of Peano
  arithmetic in the sense of `PA.Model`, for the operations and the relation `<` that are given by
  the symbols of the language.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open FFL.FirstOrder (Semiformula)
open FFL (ORingStructure)

namespace PA

/-- The translation of a sentence has the same meaning. -/
theorem realize_toFormula_sentence {M : Type*} [ORingStructure M]
    (σ : FFL.FirstOrder.ArithmeticSentence) :
    M ⊨ (toFormula σ true : lang.Sentence) ↔ M↓[ℒₒᵣ] ⊧ σ := by
  refine Iff.trans (iff_of_eq ?_) (realize_toFormula_true σ Empty.elim ![])
  exact congrArg₂ (BoundedFormula.Realize _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The operations and the relation `<` of a structure for the language of arithmetic. -/
@[instance_reducible]
def operations (N : Type*) [lang.Structure N] : ORingStructure N where
  zero := Structure.funMap (L := lang) Func.zero ![]
  one := Structure.funMap (L := lang) Func.one ![]
  add x y := Structure.funMap (L := lang) Func.add ![x, y]
  mul x y := Structure.funMap (L := lang) Func.mul ![x, y]
  lt x y := Structure.RelMap (L := lang) Rel.lt ![x, y]

/-- Every structure for the language of arithmetic is given by its operations. -/
theorem instStructure_operations (N : Type*) [i : lang.Structure N] :
    (letI := operations N; instStructure N) = i := by
  have h₀ (x : Fin 0 → N) : ![] = x := Subsingleton.elim _ _
  have h₂ (x : Fin 2 → N) : ![x 0, x 1] = x := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  refine Structure.ext ?_ ?_
  · funext n f x
    cases f
    · exact congrArg (Structure.funMap (L := lang) Func.zero) (h₀ x)
    · exact congrArg (Structure.funMap (L := lang) Func.one) (h₀ x)
    · exact congrArg (Structure.funMap (L := lang) Func.add) (h₂ x)
    · exact congrArg (Structure.funMap (L := lang) Func.mul) (h₂ x)
  · funext n R x
    cases R
    exact congrArg (Structure.RelMap (L := lang) Rel.lt) (h₂ x)

/-- **Structures with the theory of a model of Peano arithmetic.** If the structure `N` for the
language of arithmetic satisfies the same sentences as a model `M` of Peano arithmetic, then `N` is
a model of Peano arithmetic, too. -/
theorem exists_model_eq {M : Type*} [Model M] {N : Type*} [i : lang.Structure N]
    (h : M ≅[lang] N) : ∃ _ : Model N, i = instStructure N := by
  let := operations N
  have hi : i = instStructure N := (instStructure_operations N).symm
  have hM := models_peano M
  have hN : N↓[ℒₒᵣ] ⊧* 𝗣𝗔 := FFL.FirstOrder.models_theory_iff.mpr fun σ hσ => by
    have h₁ := (realize_toFormula_sentence σ).mpr (FFL.FirstOrder.models_theory_iff.mp hM σ hσ)
    have h₂ := (elementarilyEquivalent_iff.mp h _).mp h₁
    rw [hi] at h₂
    exact (realize_toFormula_sentence σ).mp h₂
  exact ⟨modelOfPeano N, hi⟩

end PA
