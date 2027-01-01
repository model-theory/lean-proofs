module

public import Formalized.Common.InvariantTypes

/-!
# Generically stable types and Morley products: the definitions

Let `U` be a structure, for example a monster model, and let `A` be a subset of `U`, for example a
small elementary submodel. The theory of `U` is arbitrary.

* `FirstOrder.Language.GlobalType.IsGenericallyStable`: the global type `p` is generically stable
  over `A`, that is, `p` is invariant over `A`, and every Morley sequence `a₀, a₁, …` of `p` over
  `A` converges to `p`. This definition is the one of G. Conant, K. Gannon and J. E. Hanson,
  *Generically stable Keisler measures*, arXiv:2608.24605v2, Definition 3.1. It goes back to
  A. Pillay and P. Tanović.
* `FirstOrder.Language.GlobalType.IsMorleyProduct`: the global type `r(x, y)` is the Morley product
  `p(x) ⊗ q(y)` of two types that are invariant over `A`.

In theories without the independence property, a type is generically stable over a small model if
and only if it is definable over this model and finitely satisfiable in it. This is the definition
`FirstOrder.Language.GlobalType.IsGenericallyStableOver` in the folder
`Formalized.Common.GenericallyStable`. In arbitrary theories the two notions are different, and here
only the first one is used.
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language.GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type u₁} {β : Type u₂}

/-- The global type `p` is **generically stable** over the set `A`: it is invariant over `A`, and
every Morley sequence `a₀, a₁, …` of `p` over `A` converges to `p`. This means that every formula in
`p`, with arbitrary parameters, is true of all but finitely many of the tuples `aᵢ`. -/
def IsGenericallyStable (p : L.GlobalType U α) (A : Set U) : Prop :=
  p.IsInvariant A ∧ ∀ a : ℕ → α → U, p.IsMorleySequence A a →
    ∀ φ ∈ p.formulas, ∃ N, ∀ i ≥ N, φ.Realize (Sum.elim (a i) id)

/-- The global type `r(x, y)` is the **Morley product** `p(x) ⊗ q(y)` of the global types `p` and
`q`, which are invariant over the set `A`: a formula `φ(x, y; c)` with a finite tuple `c` of
parameters belongs to `r` if and only if `φ(x; b, c)` belongs to `p`, where `b` is any tuple that
realizes the restriction of `q` to `A` and `c`. -/
def IsMorleyProduct (r : L.GlobalType U (α ⊕ β)) (A : Set U) (p : L.GlobalType U α)
    (q : L.GlobalType U β) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula ((α ⊕ β) ⊕ Fin n)) (c : Fin n → U) (b : β → U),
    q.Realizes (A ∪ Set.range c) b →
      (r.Contains φ c ↔ p.Contains (φ.relabel (Equiv.sumAssoc α β (Fin n))) (Sum.elim b c))

end FirstOrder.Language.GlobalType
