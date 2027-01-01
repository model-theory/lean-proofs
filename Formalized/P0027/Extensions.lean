module

public import Formalized.Common.PeanoDefinable
public import Formalized.Vendor.AlphaCentauri.FirstOrder.Arithmetic.Model.Basic

/-!
# P0027: extensions of models of Peano arithmetic

This file contains the notions that occur in the main theorems. The models are taken from the
library Foundation: a type `M` with `0`, `1`, `+`, `·` and a relation `<` (`ORingStructure M`) is a
structure for the language `ℒₒᵣ` with the symbols `0`, `1`, `+`, `·`, `=`, `<`, and
`M↓[ℒₒᵣ] ⊧* 𝗣𝗔` says that it is a model of Peano arithmetic. An element is *nonstandard*
(`IsNonstandardElement`) if it is larger than all numerals.

An extension of `M` is given by a map `j : M → N`. We identify `M` with its image.

* `P0027.IsElementary j`: a tuple of `M` satisfies the same formulas in `M` as its image in `N`. So
  `N` is an elementary extension of `M`.
* `P0027.IsCofinalMap j`: every element of `N` lies below an element of `M`.
* `P0027.IsMinimalExtension j`: the extension is elementary and proper, and there is no model
  strictly between `M` and `N`. A model between `M` and `N` is an elementary submodel of `N` that
  contains `M`, and an elementary submodel of `N` is the image of an elementary embedding.
* `P0027.standardSystem M`: the family of all sets `{n : ℕ | n ∈ B}` with `B : M`. Here `v ∈ B`
  means that the power `2 ^ v` occurs in the binary expansion of the number `B`.
* `P0027.FillsStandardCut j`: some element of `N` is larger than all standard numbers and smaller
  than all nonstandard elements of `M`.

In the paper all extensions are elementary, and minimal cofinal extensions are extensions that are
minimal and cofinal.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

universe u v w

variable {M : Type u} {N : Type v} [ORingStructure M] [ORingStructure N]

/-- The map `j` is an *elementary embedding*: a tuple satisfies the same formulas as its image. So
`N` is an elementary extension of `M`, up to the identification of `M` with its image. -/
def IsElementary (j : M → N) : Prop :=
  ∀ (n : ℕ) (φ : ArithmeticSemisentence n) (v : Fin n → M), M ⊧/v φ ↔ N ⊧/(j ∘ v) φ

/-- `N` is a *cofinal* extension of `M`: every element of `N` lies below an element of `M`. -/
def IsCofinalMap (j : M → N) : Prop := ∀ y : N, ∃ x : M, y < j x

/-- `N` is a *minimal* extension of `M`: it is a proper elementary extension, and if `A` is an
elementary submodel of `N` that contains `M`, then `A = M` or `A = N`. -/
structure IsMinimalExtension (j : M → N) : Prop where
  isElementary : IsElementary j
  not_surjective : ¬Function.Surjective j
  eq_or_eq : ∀ (A : Type v) [ORingStructure A] (i : A → N), IsElementary i →
    Set.range j ⊆ Set.range i → Set.range i = Set.range j ∨ Function.Surjective i

/-- The *standard system* of a model `M` of Peano arithmetic: all sets of natural numbers that are
coded in `M`. The element `B` codes the set of all `n` such that `2 ^ n` occurs in the binary
expansion of `B`. -/
def standardSystem (M : Type u) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Set (Set ℕ) :=
  {A | ∃ B : M, A = {n : ℕ | (n : M) ∈ B}}

/-- The extension `N` *fills the standard cut* of `M`: some element of `N` is larger than all
standard numbers and smaller than all nonstandard elements of `M`. -/
def FillsStandardCut [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] (j : M → N) : Prop :=
  ∃ u : N, IsNonstandardElement u ∧ ∀ d : M, IsNonstandardElement d → u < j d

end P0027
