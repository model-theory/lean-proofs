module

public import Formalized.Common.PeanoMathlib.Existence
public import Formalized.Common.PeanoMathlib.Saturation
public import Formalized.P0032.Main

/-!
# P0032: the notions are the usual ones

The theorems of this file are not used in the proof. They are meant for the reader who wants to
check that the final theorem speaks about the usual notions.

* `P0032.exists_countable_recursivelySaturated`: there are countable recursively saturated models of
  Peano arithmetic.
* `P0032.ringAut_eval`: the bijections that preserve `+` and `·` preserve all formulas of
  arithmetic. So they are the automorphisms of the model.
* `P0032.exists_finset_iff_isOpen`: a group of automorphisms contains the pointwise stabilizer of a
  finite set if and only if it is open in the topology of pointwise convergence.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

/-- There are countable recursively saturated models of Peano arithmetic. -/
theorem exists_countable_recursivelySaturated : ∃ (M : Type) (_ : ORingStructure M),
    M↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∧ Countable M ∧ RecursivelySaturated ℒₒᵣ M := by
  have : PA.Model ℕ := PA.modelOfPeano ℕ
  obtain ⟨M, _, hc, hM, -⟩ := PA.exists_countable_isRecursivelySaturated ℕ
  exact ⟨M, inferInstance, PA.models_peano M, hc, (PA.isRecursivelySaturated_iff M).mp hM⟩

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The bijections that preserve `+` and `·` preserve all formulas of arithmetic. -/
theorem ringAut_eval (g : RingAut M) {n : ℕ} (φ : ArithmeticSemisentence n) (v : Fin n → M) :
    M ⊧/(g ∘ v) φ ↔ M ⊧/v φ :=
  eval_aut (ringAutEquiv g).2 φ v

/-- A group of automorphisms contains the pointwise stabilizer of a finite set if and only if it is
open in the topology of pointwise convergence. -/
theorem exists_finset_iff_isOpen [TopologicalSpace M] [DiscreteTopology M]
    (H : Subgroup (aut M)) : (∃ A : Finset M, ∀ g : aut M,
      (∀ a ∈ A, (g : Equiv.Perm M) a = a) → g ∈ H) ↔ IsOpen (H : Set (aut M)) := by
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨a, ha⟩ := exists_code_tuple fun i : Fin A.card ↦ ((A.equivFin.symm i : A) : M)
    refine (isOpen_iff_exists_stabilizer le_rfl).mpr ⟨a, fun g hg ↦ hA g fun x hx ↦ ?_⟩
    have h₁ := ha g g.2 1 (aut M).one_mem hg (A.equivFin ⟨x, hx⟩)
    simpa using h₁
  · intro h
    obtain ⟨a, ha⟩ := (isOpen_iff_exists_stabilizer le_rfl).mp h
    exact ⟨{a}, fun g hg ↦ ha g (hg a (Finset.mem_singleton_self a))⟩

end P0032
