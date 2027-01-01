module

public import Formalized.Common.DCF.Defs
public import Mathlib.ModelTheory.Definability
public import Mathlib.RingTheory.Derivation.Basic

/-!
# P0117: strongly minimal vector fields

Let `A` be a commutative algebra over the field `k` with a derivation `D`. We think of `A` as the
ring of functions on an affine variety `U`, and of `D` as a vector field on `U`. Let `𝕌` be a
differentially closed field whose field of constants contains `k`, that is, a differentially closed
field with an algebra structure over `k` such that the derivation `δ` of `𝕌` is `k`-linear.

* The `𝕌`-points of `U` are the homomorphisms of `k`-algebras `a : A → 𝕌`. The point `a` is a
  solution of the differential equation `x' = D(x)` if `δ (a f) = a (D f)` for all `f` in `A`.
* `P0117.solSet D δ g`: the set of solutions, where a point is written as the tuple of the values of
  the functions `g₁, …, gₙ`. If these functions generate `A`, then they are the coordinates of a
  closed embedding of `U` in the affine space.
* `P0117.IsStronglyMinimal D`: the vector field `D` is strongly minimal. This means that in every
  differentially closed field whose constants contain `k` the set of solutions is infinite, and each
  of its definable subsets is finite or has a finite complement in it. Here *definable* means
  definable in the language of differential rings, with parameters from `𝕌`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0117

/-- The solutions of the differential equation of the vector field `D` in the differential field
`(𝕌, δ)`, as tuples of the values of the functions `g`. -/
def solSet {k A 𝕌 : Type*} [Field k] [CommRing A] [Algebra k A] [Field 𝕌] [Algebra k 𝕌]
    (D : Derivation k A A) (δ : Derivation k 𝕌 𝕌) {n : ℕ} (g : Fin n → A) : Set (Fin n → 𝕌) :=
  {p | ∃ a : A →ₐ[k] 𝕌, (∀ f, δ (a f) = a (D f)) ∧ p = a ∘ g}

/-- The vector field `D` on the affine variety with the ring of functions `A` is **strongly
minimal**: in every differentially closed field `𝕌` whose constants contain `k`, the set of
solutions is infinite, and each definable subset of it is finite or has a finite complement. Every
elementary extension of `𝕌` is again such a field. So this is the usual notion of model theory.

The algebra `A` is meant to be finitely generated over `k`, as the ring of functions of an affine
variety is. Otherwise there are no coordinates `g`, and the condition is empty. The field `k` is
meant to have characteristic zero, and the universe of the fields `𝕌` has to be large enough for
`k`. Otherwise there are no fields `𝕌`. For the complex numbers every universe is large enough (see
`P0117.exists_isDifferentiallyClosed`). -/
def IsStronglyMinimal.{u, v, w} {k : Type v} {A : Type w} [Field k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) : Prop :=
  ∀ (𝕌 : Type u) [Field 𝕌] [Algebra k 𝕌] (δ : Derivation k 𝕌 𝕌),
    IsDifferentiallyClosed (δ.restrictScalars ℤ) →
      ∀ (n : ℕ) (g : Fin n → A), Algebra.adjoin k (Set.range g) = ⊤ →
        (solSet D δ g).Infinite ∧
          ∀ Y ⊆ solSet D δ g,
            (letI := diffStructure (δ.restrictScalars ℤ);
              (Set.univ : Set 𝕌).Definable diffLang Y) →
              Y.Finite ∨ (solSet D δ g \ Y).Finite

end P0117
