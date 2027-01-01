module

public import Formalized.Common.Hyperimaginary

/-!
# Canonical bases over sets of hyperimaginaries

Let `a` be a tuple of elements and `B` a set of hyperimaginaries in a monster model of a simple
theory. The *canonical base* `Cb(a/B)` is the smallest definably closed subset `C` of `bdd B` such
that `a` is independent from `B` over `C` and all realizations of the type of `a` over `C` have the
same Lascar strong type over `C`. We follow D. Palacín and F. O. Wagner, *Elimination of
hyperimaginaries and stable independence in simple CM-trivial theories*, Notre Dame J. Form. Log. 54
(2013), 541–551, Section 3.

* `FirstOrder.Language.IsDefinablyClosed`: a set of hyperimaginaries is definably closed.
* `FirstOrder.Language.SameLascarTypeOver`: two tuples have the same Lascar strong type over a set
  of hyperimaginaries.
* `FirstOrder.Language.IsCanonicalBaseOver`: the set `C` is the canonical base of `a` over `B`.
* `FirstOrder.Language.IsQuasiFinitary`: a hyperimaginary that is bounded over a finite tuple.

For a set `B` of elements, `Formalized.Common.Hyperimaginary.CanonicalBase` has another description,
by means of parallel types.
-/

@[expose] public section

universe u v w l u₁

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁}

/-- The set `C` of hyperimaginaries is **definably closed**: it contains all hyperimaginaries that
are fixed by all automorphisms over `C`. -/
def IsDefinablyClosed (C : Set (Hyperimaginary.{u, v, w, l} L M)) : Prop :=
  ∀ e : Hyperimaginary.{u, v, w, l} L M, (∀ σ : M ≃[L] M, FixesAll σ C → e.map σ = e) → e ∈ C

/-- The tuples `x` and `y` have the same **Lascar strong type** over the set `C` of
hyperimaginaries: they are equivalent with respect to every equivalence relation on tuples that is
invariant under the automorphisms over `C` and has only a small number of classes. -/
def SameLascarTypeOver (C : Set (Hyperimaginary.{u, v, w, l} L M)) (x y : α → M) : Prop :=
  ∀ E : Setoid (α → M), (∀ σ : M ≃[L] M, FixesAll σ C → ∀ x y, E x y → E (σ ∘ x) (σ ∘ y)) →
    Small.{l} (Quotient E) → E x y

/-- The set `C` of hyperimaginaries has the properties that are required of the **canonical base**
of `a` over `B`, apart from minimality: it is a definably closed subset of `bdd B`, the tuple `a` is
independent from `B` over `C`, and all realizations of the type of `a` over `C` have the same Lascar
strong type over `C`. -/
structure IsBaseOver (C : Set (Hyperimaginary.{u, v, w, l} L M)) (a : α → M)
    (B : Set (Hyperimaginary.{u, v, w, l} L M)) : Prop where
  subset_bdd : C ⊆ bdd B
  isDefinablyClosed : IsDefinablyClosed C
  independent : Independent (Hyperimaginary.ofElem '' Set.range a) C B
  sameLascarTypeOver : ∀ σ : M ≃[L] M, FixesAll σ C → SameLascarTypeOver C a (σ ∘ a)

/-- The set `C` is the **canonical base** `Cb(a/B)` of the tuple `a` over the set `B` of
hyperimaginaries: it is the smallest definably closed subset of `bdd B` such that `a` is independent
from `B` over it and all realizations of the type of `a` over it have the same Lascar strong type
over it. -/
structure IsCanonicalBaseOver (C : Set (Hyperimaginary.{u, v, w, l} L M)) (a : α → M)
    (B : Set (Hyperimaginary.{u, v, w, l} L M)) : Prop extends IsBaseOver C a B where
  subset_of_isBaseOver : ∀ C' : Set (Hyperimaginary.{u, v, w, l} L M), IsBaseOver C' a B → C ⊆ C'

/-- A hyperimaginary is **quasi-finitary** if it is bounded over a finite tuple of elements. -/
def IsQuasiFinitary (e : Hyperimaginary.{u, v, w, l} L M) : Prop :=
  ∃ F : Set M, F.Finite ∧ e ∈ bdd (Hyperimaginary.ofElem '' F)

end FirstOrder.Language
