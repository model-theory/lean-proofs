module

public import Formalized.P0118

/-!
# Order-invariant first-order logic collapses on graphs of bounded degree

The theorems of `P0118.Challenge` with their proofs. The definitions come from
`Formalized.P0118.Defs`, and the proofs from `Formalized.P0118`. The comparison of the two files
checks that the definitions there and those in `P0118.Challenge` are the same.
-/

@[expose] public section

open FirstOrder Language Structure

universe u v w

namespace P0118

theorem collapse_graphs (d : ℕ) (φ : (Language.graph.sum Language.order).Sentence)
    (hφ : ∀ (V : Type w) [Finite V] (G : SimpleGraph V), (∀ v, (G.neighborSet v).encard ≤ d) →
      letI := G.structure
      ∀ o₁ o₂ : LinearOrder V, RealizeWithOrder V o₁ φ ↔ RealizeWithOrder V o₂ φ) :
    ∃ ψ : Language.graph.Sentence,
      ∀ (V : Type w) [Finite V] (G : SimpleGraph V), (∀ v, (G.neighborSet v).encard ≤ d) →
        letI := G.structure
        ∀ o : LinearOrder V, RealizeWithOrder V o φ ↔ V ⊨ ψ :=
  answer d φ hφ

theorem collapse_structures (L : Language.{u, v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (d : ℕ) (C : ∀ M : Type w, L.Structure M → Prop)
    (hC : ∀ (M : Type w) [S : L.Structure M], C M S →
      Finite M ∧ ∀ x, ((gaifmanGraph L M).neighborSet x).encard ≤ d)
    (φ : (L.sum Language.order).Sentence)
    (hφ : ∀ (M : Type w) [S : L.Structure M], C M S →
      ∀ o₁ o₂ : LinearOrder M, RealizeWithOrder M o₁ φ ↔ RealizeWithOrder M o₂ φ) :
    ∃ ψ : L.Sentence, ∀ (M : Type w) [S : L.Structure M], C M S →
      ∀ o : LinearOrder M, RealizeWithOrder M o φ ↔ M ⊨ ψ :=
  collapse L d C hC φ hφ

theorem order_lifting (L : Language.{u, v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (d q : ℕ) :
    ∃ f : ℕ, ∀ (A B : Type w) [L.Structure A] [L.Structure B] [Finite A] [Finite B],
      (∀ x, ((gaifmanGraph L A).neighborSet x).encard ≤ d) →
      (∀ y, ((gaifmanGraph L B).neighborSet y).encard ≤ d) →
      (∀ ψ : L.Sentence, quantifierRank ψ ≤ f → (A ⊨ ψ ↔ B ⊨ ψ)) →
      ∃ (oA : LinearOrder A) (oB : LinearOrder B), ∀ φ : (L.sum Language.order).Sentence,
        quantifierRank φ ≤ q → (RealizeWithOrder A oA φ ↔ RealizeWithOrder B oB φ) :=
  exists_orders L d q

end P0118
