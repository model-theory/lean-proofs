module

public import Mathlib.ModelTheory.Definability

/-!
# Imaginary elements and their algebraic closure

Let `M` be a structure. An *imaginary element* of `M` is the class of a finite tuple modulo an
equivalence relation that is definable without parameters. The imaginary elements are the elements
of the structure `M^eq`. We describe the algebraic closure in `M^eq` by means of definable sets of
`M`.

* `FirstOrder.Language.ImaginarySort`: a sort of `M^eq`, that is, a number `n` and an equivalence
  relation `E` on the `n`-tuples that is definable without parameters.
* `FirstOrder.Language.Imaginary`: an imaginary element, that is, a class `x/E`.
* `FirstOrder.Language.aclEq`: the algebraic closure `acl^eq(A)` of a set `A` of elements of `M`. An
  imaginary element belongs to it if it belongs to a finite set of imaginary elements of the same
  sort that is definable with parameters from `A`. Here a set of classes is definable over `A` if it
  consists of the classes `x/E` for all `x` in a set `X` of `n`-tuples that is definable over `A`.
-/

@[expose] public section

universe u v w

open Set

namespace FirstOrder.Language

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- A **sort of imaginary elements** of `M`: the classes of the tuples of a given finite length
modulo an equivalence relation that is definable without parameters. -/
structure ImaginarySort where
  /-- The length of the tuples. -/
  arity : ℕ
  /-- The equivalence relation. -/
  rel : Setoid (Fin arity → M)
  /-- The equivalence relation is definable without parameters. -/
  definable : (∅ : Set M).Definable L
    {x : Fin arity ⊕ Fin arity → M | rel (x ∘ Sum.inl) (x ∘ Sum.inr)}

/-- An **imaginary element** of `M`: the class of a finite tuple modulo an equivalence relation that
is definable without parameters. -/
structure Imaginary where
  /-- The equivalence relation. -/
  sort : ImaginarySort L M
  /-- The class. -/
  cls : Quotient sort.rel

variable {M}

/-- The **algebraic closure** `acl^eq(A)` of the set `A` in `M^eq`: the imaginary elements that
belong to a finite set of the form `{x/E | x ∈ X}`, where `X` is definable over `A`. -/
def aclEq (A : Set M) : Set (Imaginary L M) :=
  {e | ∃ X : Set (Fin e.sort.arity → M), A.Definable L X ∧
    (Quotient.mk e.sort.rel '' X).Finite ∧ e.cls ∈ Quotient.mk e.sort.rel '' X}

variable {L} {A B : Set M}

theorem aclEq_mono (h : A ⊆ B) : L.aclEq A ⊆ L.aclEq B := by
  rintro e ⟨X, hX, hfin, he⟩
  exact ⟨X, hX.mono h, hfin, he⟩

end FirstOrder.Language
