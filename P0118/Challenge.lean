module

public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Order

/-!
# Order-invariant first-order logic collapses on graphs of bounded degree

Let `σ` be a finite set of relation symbols. A first-order sentence `φ` with these symbols and a
symbol for a linear order is *order-invariant* on a class `C` of finite structures for `σ` if, for
every structure in `C`, the truth of `φ` in the structure with a linear order does not depend on the
choice of the order. Such a sentence can use the order, but it says something about the structures
without the order. On the class of all finite structures there are order-invariant sentences that
are not equivalent to any first-order sentence without the order, by an example of Y. Gurevich.

**The question** is about classes of bounded degree. For graphs it reads as follows. Fix a number
`d`. *Is every sentence that is order-invariant on the finite simple graphs in which every vertex
has at most `d` neighbours equivalent, on these graphs, to a first-order sentence without the
order?* It is asked by F. Ghasemi and J. Grange in the introduction of *Order-invariant cluster
first-order logic on graph classes of bounded degree*, arXiv:2604.27693v3, and for relational
structures by S. Weinstein, *Some questions about invariant definability*, Dagstuhl Reports 7
(2018), Section 4.6, Question 1. J. Grange conjectures in *Order-invariance in the two-variable
fragment of first-order logic*, CSL 2023, Section 7, that the answer is yes.

**The answer is yes.** This is a theorem of H. Y.-S. Hwang, *Order-invariant first-order logic
collapses on graphs of bounded degree*, 2026, https://doi.org/10.13140/RG.2.2.32275.72486.

* `P0118.collapse_graphs`: the answer to the question for finite simple graphs.
* `P0118.collapse_structures`: the same for every class of finite structures for finitely many
  relation symbols whose Gaifman graphs have degree at most `d`. This is Theorem 1, for graphs
  whose vertices may have labels, and Corollary 20, for relational structures.
* `P0118.order_lifting`: Theorem 2, from which the collapse follows. If two structures of degree at
  most `d` satisfy the same sentences up to a sufficiently high quantifier rank, then they have
  linear orders such that the structures with the orders satisfy the same sentences up to the
  quantifier rank `q`.

## Conventions

* From Mathlib: a `Language` is a set of function symbols and relation symbols, `L.IsRelational`
  says that `L` has no function symbols (and so no constants), and `L.Relations n` is the set of the
  relation symbols with `n` arguments. `Finite (Σ n, L.Relations n)` says that there are only
  finitely many relation symbols. An instance of `L.Structure M` is a structure for `L` with the set
  `M` of elements, `RelMap R a` says that the relation `R` holds for the tuple `a`, `L.Sentence` is
  the set of first-order sentences, and `M ⊨ ψ` says that `ψ` is true in `M`.
* `Language.graph` is the language with one relation symbol, which has two arguments. For a simple
  graph `G` with the set `V` of vertices, `G.structure` is the structure on `V` in which this symbol
  means adjacency.
* `Language.order` is the language with one relation symbol `≤` with two arguments, and
  `L.sum Language.order` is the language with the symbols of `L` and this symbol. The relation
  `x < y` is the same as `x ≤ y ∧ x ≠ y`, and `x ≤ y` is the same as `x < y ∨ x = y`. So it does not
  matter which of the two symbols is used, also for the quantifier rank.
* `LinearOrder M` is the type of all linear orders on `M`.
* `G.neighborSet v` is the set of the neighbours of the vertex `v` of the graph `G`, and `encard` is
  the number of elements of a set, as a natural number or `∞`. So `(G.neighborSet v).encard ≤ d`
  says that `v` has at most `d` neighbours.
* The sets of vertices and elements are finite, and they may be empty. They belong to an arbitrary
  universe `Type w` of Lean.
-/

@[expose] public section

open FirstOrder Language Structure

universe u v w

namespace P0118

/-! ### Definitions -/

/-- `RealizeWithOrder M o φ` says that the sentence `φ`, which may use the symbol `≤`, is true in
the structure `M` with the linear order `o`. -/
def RealizeWithOrder {L : Language.{u, v}} (M : Type w) [L.Structure M] (o : LinearOrder M)
    (φ : (L.sum Language.order).Sentence) : Prop :=
  letI : Language.order.Structure M := orderStructure M
  M ⊨ φ

/-- The **Gaifman graph** of an `L`-structure `M`: two different elements are adjacent if they occur
together in a tuple of some relation of the structure. For a simple graph this is the graph
itself. Labels, that is, relations with one argument, do not change the Gaifman graph. -/
def gaifmanGraph (L : Language.{u, v}) (M : Type w) [L.Structure M] : SimpleGraph M where
  Adj x y := x ≠ y ∧ ∃ (n : ℕ) (R : L.Relations n) (a : Fin n → M),
    RelMap R a ∧ x ∈ Set.range a ∧ y ∈ Set.range a
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨n, R, a, hR, hx, hy⟩ := h.2; ⟨n, R, a, hR, hy, hx⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The **quantifier rank** of a formula: the largest number of nested quantifiers. In Mathlib
formulas are built from `⊥`, equations and relations with `→` and `∀`, and the other connectives and
`∃` are defined from these. For example, `∃ x, φ` is `¬ ∀ x, ¬ φ`, and its rank is the rank of `φ`
plus one. -/
def quantifierRank {L : Language.{u, v}} {α : Type w} : ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (quantifierRank φ) (quantifierRank ψ)
  | _, .all φ => quantifierRank φ + 1

/-! ### The theorems -/

/-- **Order-invariant first-order logic collapses on the graphs of degree at most `d`** (H. Y.-S.
Hwang). Let `φ` be a first-order sentence about graphs with a linear order of the vertices. Suppose
that for every finite simple graph in which every vertex has at most `d` neighbours the truth of `φ`
does not depend on the choice of the order. Then there is a first-order sentence `ψ` about graphs,
without the order, which is equivalent to `φ` on all these graphs. -/
theorem collapse_graphs (d : ℕ) (φ : (Language.graph.sum Language.order).Sentence)
    (hφ : ∀ (V : Type w) [Finite V] (G : SimpleGraph V), (∀ v, (G.neighborSet v).encard ≤ d) →
      letI := G.structure
      ∀ o₁ o₂ : LinearOrder V, RealizeWithOrder V o₁ φ ↔ RealizeWithOrder V o₂ φ) :
    ∃ ψ : Language.graph.Sentence,
      ∀ (V : Type w) [Finite V] (G : SimpleGraph V), (∀ v, (G.neighborSet v).encard ≤ d) →
        letI := G.structure
        ∀ o : LinearOrder V, RealizeWithOrder V o φ ↔ V ⊨ ψ := by
  sorry

/-- **Order-invariant first-order logic collapses on classes of bounded degree** (H. Y.-S. Hwang,
Theorem 1 for graphs with labels, Corollary 20 for relational structures). Let `L` be a language
with finitely many relation symbols and no other symbols. Let `C` be a class of finite
`L`-structures in whose Gaifman graphs every element has at most `d` neighbours. Let `φ` be a
first-order sentence with the symbols of `L` and `≤`, and suppose that for every structure in `C`
the truth of `φ` does not depend on the choice of the order. Then there is a first-order sentence
`ψ` with the symbols of `L` which is equivalent to `φ` on `C`. Nothing else is assumed: the class
need not be closed under isomorphisms, and in structures outside of `C` the truth of `φ` may depend
on the order. -/
theorem collapse_structures (L : Language.{u, v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (d : ℕ) (C : ∀ M : Type w, L.Structure M → Prop)
    (hC : ∀ (M : Type w) [S : L.Structure M], C M S →
      Finite M ∧ ∀ x, ((gaifmanGraph L M).neighborSet x).encard ≤ d)
    (φ : (L.sum Language.order).Sentence)
    (hφ : ∀ (M : Type w) [S : L.Structure M], C M S →
      ∀ o₁ o₂ : LinearOrder M, RealizeWithOrder M o₁ φ ↔ RealizeWithOrder M o₂ φ) :
    ∃ ψ : L.Sentence, ∀ (M : Type w) [S : L.Structure M], C M S →
      ∀ o : LinearOrder M, RealizeWithOrder M o φ ↔ M ⊨ ψ := by
  sorry

/-- **Order lifting** (H. Y.-S. Hwang, Theorem 2, there for graphs with labels). Let `L` be a
language with finitely many relation symbols and no other symbols. For all numbers `d` and `q` there
is a number `f` with the following property. Let `A` and `B` be finite `L`-structures in whose
Gaifman graphs every element has at most `d` neighbours, and suppose that they satisfy the same
sentences of quantifier rank at most `f`. Then there are linear orders on `A` and on `B` such that
the two structures with these orders satisfy the same sentences of quantifier rank at most `q`. -/
theorem order_lifting (L : Language.{u, v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (d q : ℕ) :
    ∃ f : ℕ, ∀ (A B : Type w) [L.Structure A] [L.Structure B] [Finite A] [Finite B],
      (∀ x, ((gaifmanGraph L A).neighborSet x).encard ≤ d) →
      (∀ y, ((gaifmanGraph L B).neighborSet y).encard ≤ d) →
      (∀ ψ : L.Sentence, quantifierRank ψ ≤ f → (A ⊨ ψ ↔ B ⊨ ψ)) →
      ∃ (oA : LinearOrder A) (oB : LinearOrder B), ∀ φ : (L.sum Language.order).Sentence,
        quantifierRank φ ≤ q → (RealizeWithOrder A oA φ ↔ RealizeWithOrder B oB φ) := by
  sorry

end P0118
