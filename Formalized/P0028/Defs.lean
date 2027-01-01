module

public import Formalized.Vendor.AlphaCentauri.FirstOrder.Arithmetic.Model.Saturation
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# P0028: definitions

The notions that occur in the main theorem, for models of Peano arithmetic. The models are taken
from the library Foundation: a type `M` with `0`, `1`, `+`, `·` and a relation `<`
(`ORingStructure M`) is a structure for the language `ℒₒᵣ` with the symbols `0`, `1`, `+`, `·`, `=`,
`<`, and `M↓[ℒₒᵣ] ⊧* 𝗣𝗔` says that it is a model of Peano arithmetic.

The theorems in `Formalized.P0028.Sanity` compare these notions with the usual ones and show that
they are not trivial.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinal

namespace P0028

/-- The ordered structure `M` is **`ω₁`-like**: it has `ℵ₁` elements, but for every `a` there are
only countably many elements below `a`. -/
def IsOmegaOneLike (M : Type) [LT M] : Prop :=
  Cardinal.mk M = ℵ₁ ∧ ∀ a : M, {x | x < a}.Countable

section

variable {M : Type} [ORingStructure M]

/-- The set `R` has exactly `e` elements in the sense of `M`: there is a function, definable with
parameters, that maps the set of all `i < e` bijectively onto `R`. -/
def HasCard (R : Set M) (e : M) : Prop :=
  ∃ f : M → M, (ℒₒᵣ).DefinableFunction₁ f ∧ Set.BijOn f {i | i < e} R

/-- The model `M` is **`e`-lofty**. Let `p` be a recursive set of formulas in one variable with
finitely many parameters from `M`, and suppose that every finite subset of `p` is satisfied by an
element of `M`. Then there is a definable set `R` that has exactly `e` elements in the sense of `M`,
such that every finite subset of `p` is satisfied by an element of `R`. -/
def IsLofty (e : M) : Prop :=
  ∀ (m : ℕ) (p : FirstOrder.Type ℒₒᵣ (Fin m) 1) (b : Fin m → M), p.IsRecursive →
    p.FinitelySatisfied M b →
      ∃ R : Set M, HasCard R e ∧
        ∀ s : Finset (Semiformula ℒₒᵣ (Fin m) 1), ↑s ⊆ p → ∃ x ∈ R, ∀ φ ∈ s, φ.Eval ![x] b

end

/-- The model `M` **codes its theory**: there is an element `u` such that the finite set with the
code `u` contains the Gödel number of a sentence if and only if the sentence is true in `M`. -/
def CodesTheory (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Prop :=
  ∃ u : M, ∀ σ : ArithmeticSentence, (⌜σ⌝ : M) ∈ u ↔ M↓[ℒₒᵣ] ⊧ σ

/-- The map `j` is an **elementary embedding**: a tuple satisfies the same formulas as its image. So
`N` is an elementary extension of `M`, up to the identification of `M` with its image. -/
def IsElementary {M N : Type} [ORingStructure M] [ORingStructure N] (j : M → N) : Prop :=
  ∀ (n : ℕ) (φ : ArithmeticSemisentence n) (v : Fin n → M), M ⊧/v φ ↔ N ⊧/(j ∘ v) φ

/-- The elementary extension `N` of `M` that is given by `j` is **simple**: there is an element `w`
such that no proper elementary submodel of `N` contains `M` and `w`. -/
def IsSimpleExtension {M N : Type} [ORingStructure M] [ORingStructure N] (j : M → N) : Prop :=
  IsElementary j ∧ ∃ w : N, ∀ (A : Type) [ORingStructure A] (i : A → N), IsElementary i →
    Set.range j ⊆ Set.range i → w ∈ Set.range i → Function.Surjective i

end P0028
