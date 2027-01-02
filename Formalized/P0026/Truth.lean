module

public import Formalized.Common.PeanoInduction
public import Formalized.P0026.Defs

/-!
# P0026: the two notions that connect the parts of the negative half
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- `Tr` satisfies Tarski's clauses for the sentences of complexity at most `c`, and closed terms
with the same value may be exchanged. -/
structure IsTruthUpTo (c : M) (Tr : M → Prop) : Prop where
  eq_iff {s t : M} : (ℒₒᵣ).IsClosedTerm s → (ℒₒᵣ).IsClosedTerm t →
    (Tr (s ^= t) ↔ termVal 0 s = termVal 0 t)
  lt_iff {s t : M} : (ℒₒᵣ).IsClosedTerm s → (ℒₒᵣ).IsClosedTerm t →
    (Tr (s ^< t) ↔ termVal 0 s < termVal 0 t)
  verum : Tr ^⊤
  neg_iff {σ : M} : (ℒₒᵣ).IsSentence σ → formulaComplexity ℒₒᵣ σ ≤ c →
    (Tr (neg ℒₒᵣ σ) ↔ ¬Tr σ)
  and_iff {σ τ : M} : (ℒₒᵣ).IsSentence σ → (ℒₒᵣ).IsSentence τ →
    formulaComplexity ℒₒᵣ (σ ^⋏ τ) ≤ c → (Tr (σ ^⋏ τ) ↔ Tr σ ∧ Tr τ)
  or_iff {σ τ : M} : (ℒₒᵣ).IsSentence σ → (ℒₒᵣ).IsSentence τ →
    formulaComplexity ℒₒᵣ (σ ^⋎ τ) ≤ c → (Tr (σ ^⋎ τ) ↔ Tr σ ∨ Tr τ)
  all_iff {φ : M} : (ℒₒᵣ).IsSemisentence 1 φ → formulaComplexity ℒₒᵣ (^∀ φ) ≤ c →
    (Tr (^∀ φ) ↔ ∀ a : M, Tr (substs1 ℒₒᵣ (numeral a) φ))
  exs_iff {φ : M} : (ℒₒᵣ).IsSemisentence 1 φ → formulaComplexity ℒₒᵣ (^∃ φ) ≤ c →
    (Tr (^∃ φ) ↔ ∃ a : M, Tr (substs1 ℒₒᵣ (numeral a) φ))
  substs1_congr {φ s t : M} : (ℒₒᵣ).IsSemisentence 1 φ → formulaComplexity ℒₒᵣ φ ≤ c →
    (ℒₒᵣ).IsClosedTerm s → (ℒₒᵣ).IsClosedTerm t → termVal 0 s = termVal 0 t →
    (Tr (substs1 ℒₒᵣ s φ) ↔ Tr (substs1 ℒₒᵣ t φ))

/-- The predicates that the truth class `T` evaluates: for some formula `ψ` of `M` with one
variable, `P a` holds if and only if `ψ(a)` belongs to `T`. -/
def Evaluated (T : Set M) : Set (M → Prop) :=
  {P | ∃ ψ : M, (ℒₒᵣ).IsSemisentence 1 ψ ∧ ∀ a, (substs1 ℒₒᵣ (numeral a) ψ ∈ T ↔ P a)}

end P0026
