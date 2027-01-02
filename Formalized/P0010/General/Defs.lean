module

public import Formalized.Common.Trichotomy.Defs
public import Mathlib.Data.Set.Card

/-!
# Strongly minimal interpretable rings, and correspondences with the structure

This file has the definitions that the statement of Theorem 1.2 of the paper needs beyond those in
`Formalized.Common.Trichotomy.Defs`. Let `F` be a ring that is interpretable in a structure `U`.

* `Trichotomy.InterpRing.IsStronglyMinimal`: the universe of `F` is a strongly minimal set: `F` is
  infinite, and in every definable family of subsets of `F` there is a number `k` such that every
  member of the family has at most `k` elements or a complement with at most `k` elements.
* `Trichotomy.InterpRing.IsDefinableRel`: a relation between `F` and `U` is interpretable in `U`.
* `P0010.IsFiniteCorrespondence`: a subset of a product of two sets such that the projections to the
  two sets have finite fibres and images with finite complements.

*Definable* always means definable with parameters.
-/

@[expose] public section

open Set FirstOrder

universe u v w w'

namespace Trichotomy

/-- The universe of the interpretable ring is a *strongly minimal* set: it is infinite, and for
every definable family of definable subsets there is a number `k` such that every member of the
family has at most `k` elements, or its complement has at most `k` elements. -/
def InterpRing.IsStronglyMinimal {L : Language.{u, v}} {U : Type w} [L.Structure U] {F : Type w'}
    [Ring F] (D : InterpRing L U F) : Prop :=
  Infinite F ∧ ∀ (m : ℕ) (S : Set (Fin D.n ⊕ Fin m → U)), (univ : Set U).Definable L S →
    ∃ k : ℕ, ∀ c : Fin m → U,
      (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}).encard ≤ k ∨
        (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S})ᶜ.encard ≤ k

/-- The relation `Γ` between the elements of an interpretable ring and the elements of the structure
is interpretable: the corresponding relation between tuples and elements is definable. -/
def InterpRing.IsDefinableRel {L : Language.{u, v}} {U : Type w} [L.Structure U] {F : Type w'}
    [Ring F] (D : InterpRing L U F) (Γ : Set (F × U)) : Prop :=
  (univ : Set U).Definable L {z : Fin D.n ⊕ Fin 1 → U |
    z ∘ Sum.inl ∈ D.carrier ∧ (D.proj (z ∘ Sum.inl), z (Sum.inr 0)) ∈ Γ}

end Trichotomy

namespace P0010

/-- The projections of the set `Γ ⊆ X × Y` to `X` and to `Y` have finite fibres, and their images
have finite complements. -/
def IsFiniteCorrespondence {X : Type*} {Y : Type*} (Γ : Set (X × Y)) : Prop :=
  (∀ x, {y | (x, y) ∈ Γ}.Finite) ∧ (∀ y, {x | (x, y) ∈ Γ}.Finite) ∧
    {x | ∃ y, (x, y) ∈ Γ}ᶜ.Finite ∧ {y | ∃ x, (x, y) ∈ Γ}ᶜ.Finite

end P0010
