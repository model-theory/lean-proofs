module

public import Formalized.Common.Forking
public import Formalized.Common.Indiscernible

/-!
# Morley sequences over sets, and the existence axiom

Two definitions from the theory of forking, for arbitrary sets of parameters.

* `FirstOrder.Language.Theory.HasExistence`: the existence axiom: no type over a set `A` forks
  over `A`.
* `FirstOrder.Language.IsMorleySequenceOver`: Morley sequences over a set.

Forking and dividing are defined in `Formalized.Common.Forking`. Kim-independence over sets is
defined with these sequences in `Formalized.Common.KimIndependence`.
-/

@[expose] public section

universe u v w u₂

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {β : Type u₂}

/-- The theory `T` satisfies the **existence axiom**: no complete type over a set `A` forks over
`A`. It is enough to consider types of finite tuples, because every formula has only finitely many
variables. -/
def Theory.HasExistence (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Set M) (m : ℕ) (a : Fin m → M),
    ¬ L.TypeForks a A A

variable {M : Type w} [L.Structure M]

variable (L) in
/-- The sequence `c₀, c₁, …` of tuples is a **Morley sequence over the set `C`**: it is
indiscernible over `C`, and for every `i` the type of `cᵢ` over `C` and the entries of the `cⱼ` for
`j < i` does not fork over `C`. -/
def IsMorleySequenceOver (C : Set M) (c : ℕ → β → M) : Prop :=
  L.IsIndiscernibleSeq C c ∧ ∀ i, ¬ L.TypeForks (c i) (C ∪ {x | ∃ j < i, ∃ k, x = c j k}) C

end FirstOrder.Language
