module

public import Formalized.Common.CountablySaturated
public import Formalized.P0027.Hull

/-!
# P0027: one large model

Every model of Peano arithmetic has a countably saturated elementary extension. We work in such an
extension `V` of the given countable model.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

/-- Every model of Peano arithmetic has a countably saturated elementary extension. -/
theorem exists_saturated (K : Type) [ORingStructure K] [K↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    ∃ (V : Type) (_ : ORingStructure V) (_ : V↓[ℒₒᵣ] ⊧* 𝗣𝗔) (j : K → V), IsElementary j ∧
      CountablySaturated V := by
  obtain ⟨V, j, hj, hV, -⟩ := MarkedModel.exists_countablySaturated ⟨K, fun _ _ ↦ False⟩
  exact ⟨V, inferInstance, inferInstance, j, fun n φ v ↦ (hj (.of_formula φ) v).symm, hV⟩

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- In a countably saturated model, countably many definable conditions are satisfied by one
element, if any finitely many of them are. -/
theorem _root_.FFL.FirstOrder.Arithmetic.CountablySaturated.exists_forall
    (hV : CountablySaturated V) {ι : Type*} [Countable ι] {P : ι → V → Prop}
    (hP : ∀ i, PredOver ⊤ fun v : Fin 1 → V ↦ P i (v 0))
    (h : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, P i x) : ∃ x, ∀ i, P i x := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun i ↦ hι.elim i⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  have h₁ (i : ι) : ℒₒᵣ-predicate (P i) := by
    obtain ⟨p, -, Q, hQ, hPQ⟩ := hP i
    have h₂ : DefPred fun w : Fin 2 → V ↦ Q (w 1 :> w 0 :> ![]) := hQ.comp fun j ↦ by
      cases j using Fin.cases with
      | zero => exact .proj 1
      | succ j =>
        cases j using Fin.cases with
        | zero => exact .proj 0
        | succ j => exact j.elim0
    have h₃ : P i = fun x ↦ Q (p :> x :> ![]) := funext fun x ↦ propext (hPQ ![x])
    rw [h₃]
    exact h₂.predicate ![p]
  obtain ⟨x, hx⟩ := hV (fun j ↦ P (f j)) (fun j ↦ h₁ (f j)) fun j ↦ by
    obtain ⟨x, hx⟩ := h ((Finset.range (j + 1)).image f)
    exact ⟨x, fun i hi ↦ hx _ (Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)))⟩
  exact ⟨x, fun i ↦ by obtain ⟨j, rfl⟩ := hf i; exact hx j⟩

end P0027
