module

public import Formalized.Common.DefinableOver
public import Mathlib.ModelTheory.ElementaryMaps

/-!
# Definable sets and elementary embeddings

Let `j : N → N'` be an elementary embedding of structures. This file has two facts on sets of tuples
from `N'` that are definable over the image of `N`.

* If such a set is not empty, then it has a point in `N`
  (`ElementaryEmbedding.exists_comp_mem`). This is the Tarski–Vaught criterion.
* The set of the points in `N` is definable in `N` (`ElementaryEmbedding.isDefinableSetOver_comp`).

With these facts a statement about definable sets can be transferred from `N'` to `N`. First one
shows that the set of all parameters for which the statement is true in `N'` is definable without
parameters; so there are such parameters in `N`. Then one considers the points in `N` of the sets
that are defined with these parameters.
-/

@[expose] public section

open Set

universe u v w w'

namespace FirstOrder.Language.ElementaryEmbedding

variable {L : Language.{u, v}} {N : Type w} {N' : Type w'} [L.Structure N] [L.Structure N']
  (j : N ↪ₑ[L] N') {α : Type} [Finite α] {A : Set N} {S : Set (α → N')}

/-- A set of tuples that is definable over the image of `A` is given in `N` and in `N'` by the same
formula, with parameters from `A`. -/
theorem exists_formula_of_isDefinableSetOver (hS : L.IsDefinableSetOver (j '' A) S) :
    ∃ φ : L.Formula ((j '' A : Set N') ⊕ α), ∃ c : (j '' A : Set N') → A,
      (∀ a, j (c a) = a) ∧ S = {x | φ.Realize (Sum.elim (fun a => (a : N')) x)} ∧
      ∀ v : α → N, j ∘ v ∈ S ↔ φ.Realize (Sum.elim (fun a => (c a : N)) v) := by
  obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 (isDefinableSetOver_iff_definable.1 hS)
  choose c hc hj using fun a : (j '' A : Set N') => a.2
  refine ⟨φ, fun a => ⟨c a, hc a⟩, hj, hφ, fun v => ?_⟩
  rw [hφ, mem_ofPred_eq, ← j.map_formula φ (Sum.elim (fun a => c a) v)]
  refine iff_of_eq (congrArg _ ?_)
  ext (a | i)
  · exact (hj a).symm
  · rfl

/-- **The Tarski–Vaught criterion.** A nonempty set of tuples from `N'` that is definable over the
image of `N` has a point in `N`. -/
theorem exists_comp_mem (hS : L.IsDefinableSetOver (Set.range j) S) (hne : S.Nonempty) :
    ∃ v : α → N, j ∘ v ∈ S := by
  rw [← image_univ] at hS
  obtain ⟨φ, c, hc, h, h'⟩ := j.exists_formula_of_isDefinableSetOver hS
  obtain ⟨x, hx⟩ := hne
  have h₁ : (φ.iExs α).Realize fun a : (j '' univ : Set N') => (a : N') := by
    rw [Formula.realize_iExs]
    exact ⟨x, by rwa [h] at hx⟩
  have h₂ : (fun a : (j '' univ : Set N') => (a : N')) = j ∘ fun a => (c a : N) :=
    funext fun a => (hc a).symm
  rw [h₂, j.map_formula, Formula.realize_iExs] at h₁
  obtain ⟨v, hv⟩ := h₁
  exact ⟨v, (h' v).2 hv⟩

/-- If a set of tuples from `N'` is definable over the image of `A`, then the set of its points in
`N` is definable over `A`. -/
theorem isDefinableSetOver_comp (hS : L.IsDefinableSetOver (j '' A) S) :
    L.IsDefinableSetOver A {v : α → N | j ∘ v ∈ S} := by
  obtain ⟨φ, c, -, -, h⟩ := j.exists_formula_of_isDefinableSetOver hS
  rw [isDefinableSetOver_iff_definable, definable_iff_exists_formula_sum]
  refine ⟨φ.relabel (Sum.map c id), ?_⟩
  ext v
  rw [mem_ofPred_eq, h v, mem_ofPred_eq, Formula.realize_relabel]
  refine iff_of_eq (congrArg _ ?_)
  ext (a | i) <;> rfl

end FirstOrder.Language.ElementaryEmbedding
