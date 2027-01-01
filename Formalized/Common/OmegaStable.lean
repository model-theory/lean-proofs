module

public import Mathlib.ModelTheory.Types

/-!
# ω-stable theories

* `FirstOrder.Language.Theory.IsOmegaStable`: a theory is ω-stable if there are only countably many
  complete types in `n` variables over each countable set of parameters in a model, for each `n`.

A criterion by means of the orbits in monster models is in `Formalized.Common.OmegaStable.Orbits`,
and `Formalized.Common.OmegaStable.Supersimple` has the theorem that ω-stable theories are
supersimple.
-/

@[expose] public section

universe u v

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- The theory `T` is **ω-stable**: for every countable set `A` in a model `M` of `T` and every `n`,
there are only countably many complete types over `A` in `n` variables. Here `L[[A]]` is the
language `L` with a constant for each element of `A`, and a complete type over `A` is a complete
type of the theory of `M` in this language. -/
def Theory.IsOmegaStable (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Set M), A.Countable →
    ∀ n : ℕ, Countable ((L[[A]].completeTheory M).CompleteType (Fin n))

end FirstOrder.Language
