module

public import Formalized.Common.PeanoMathlib.Defs
public import Mathlib.ModelTheory.ElementarySubstructures

/-!
# Minimal and cofinal extensions of models of Peano arithmetic, with Mathlib alone

An elementary extension `N` of a model `M` of Peano arithmetic is given by an elementary embedding
`j : M ↪ₑ[PA.lang] N` of Mathlib, and `M` is identified with its image.

* `PA.IsMinimalExtension j`: the extension is proper, and no model lies strictly between `M` and
  `N`.
* `PA.IsCofinalExtension j`: every element of `N` lies below an element of `M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace PA

/-! ### Extensions -/

section

variable {M N : Type*} [Model M] [Model N]

/-- The elementary extension `N` of `M` that is given by `j` is **minimal**: it is proper, and there
is no model strictly between `M` and `N`. In other words, if `A` is an elementary submodel of `N`
that contains `M`, then `A` is `M` or `N`. Here `M` is identified with its image `Set.range j`. -/
def IsMinimalExtension (j : M ↪ₑ[lang] N) : Prop :=
  ¬ Function.Surjective j ∧ ∀ A : lang.ElementarySubstructure N, Set.range j ⊆ A →
    (A : Set N) = Set.range j ∨ (A : Set N) = Set.univ

/-- The model `M` is **cofinal** in its elementary extension `N` that is given by `j`: every element
of `N` is smaller than some element of `M`. -/
def IsCofinalExtension (j : M ↪ₑ[lang] N) : Prop :=
  ∀ y : N, ∃ x : M, y < j x

end

end PA
