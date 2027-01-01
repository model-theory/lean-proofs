module

public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Order

/-!
# P0118: definitions for order-invariant sentences

Let `L` be a first-order language that has only relation symbols.

* `P0118.RealizeWithOrder M o φ` says that the sentence `φ` is true in the structure `(M, <)`, where
  `<` is the linear order `o` on `M`. Here `φ` is a sentence of the language `L.sum Language.order`,
  which has the symbols of `L` and one more symbol `≤` for the order. For example, the sentence
  `∃ x ∀ y, x ≤ y` is true if and only if the order `o` has a least element
  (`P0118.realizeWithOrder_exists_least`).
* `P0118.gaifmanGraph L M` is the *Gaifman graph* of the `L`-structure `M`: two different elements
  are adjacent if they occur together in a tuple of one of the relations. If `M` is a simple graph,
  this is the graph itself (`P0118.gaifmanGraph_simpleGraph`).
* `P0118.quantifierRank φ` is the quantifier rank of the formula `φ`, that is, the largest number of
  quantifiers that are nested in `φ`.
-/

@[expose] public section

namespace P0118

open FirstOrder Language Structure

universe u v w

/-- `RealizeWithOrder M o φ` says that the sentence `φ` is true in `(M, <)`, where `<` is the linear
order `o`. -/
def RealizeWithOrder {L : Language.{u, v}} (M : Type w) [L.Structure M] (o : LinearOrder M)
    (φ : (L.sum Language.order).Sentence) : Prop :=
  letI : Language.order.Structure M := orderStructure M
  M ⊨ φ

/-- An example: the sentence `∃ x ∀ y, x ≤ y` says that the order `o` has a least element. -/
theorem realizeWithOrder_exists_least {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (o : LinearOrder M) :
    RealizeWithOrder (L := L) M o ((Term.le (&0) (&1)).all.ex) ↔ ∃ x : M, ∀ y, x ≤ y := by
  let : Language.order.Structure M := orderStructure M
  change Sentence.Realize M _ ↔ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all]
  exact Iff.rfl

/-- The Gaifman graph of an `L`-structure `M`: two different elements are adjacent if they occur
together in a tuple of some relation of the structure. -/
def gaifmanGraph (L : Language.{u, v}) (M : Type w) [L.Structure M] : SimpleGraph M where
  Adj x y := x ≠ y ∧ ∃ (n : ℕ) (R : L.Relations n) (a : Fin n → M),
    RelMap R a ∧ x ∈ Set.range a ∧ y ∈ Set.range a
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨n, R, a, hR, hx, hy⟩ := h.2; ⟨n, R, a, hR, hy, hx⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The Gaifman graph of a simple graph is the graph itself. -/
theorem gaifmanGraph_simpleGraph {V : Type w} (G : SimpleGraph V) :
    @gaifmanGraph Language.graph V G.structure = G := by
  ext x y
  constructor
  · rintro ⟨hne, n, R, a, hR, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    cases R
    change G.Adj (a 0) (a 1) at hR
    have key : ∀ i j : Fin 2, a i ≠ a j → G.Adj (a i) (a j) := by
      simp [Fin.forall_fin_two, hR, hR.symm]
    exact key i j hne
  · intro h
    exact ⟨h.ne, 2, adj, ![x, y], h, ⟨0, rfl⟩, ⟨1, rfl⟩⟩

/-- The quantifier rank of a formula: the largest number of nested quantifiers. -/
def quantifierRank {L : Language.{u, v}} {α : Type w} : ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (quantifierRank φ) (quantifierRank ψ)
  | _, .all φ => quantifierRank φ + 1

/-- An example: the sentence `∃ x ∀ y, x ≤ y` has the quantifier rank `2`. -/
theorem quantifierRank_exists_least {L : Language.{u, v}} :
    quantifierRank (((Term.le (&0) (&1)).all.ex : (L.sum Language.order).Sentence)) = 2 :=
  rfl

end P0118
