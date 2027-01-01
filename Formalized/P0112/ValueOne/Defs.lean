module

public import Formalized.Common.Imaginary
public import Formalized.P0112

/-!
# Types with `F_Mb(p) = 1`: definitions

Let `p` be a complete type over a set `A`. This file has the notions of Theorem 1.7 of the paper on
P0112. The tuples and the sets lie in elementary extensions of the model that contains `A`.

* `P0112.CompleteType.HasAlgebraicForking`: whenever a realization `a` of `p` depends over `A` on a
  set `B`, there is an imaginary element in `acl^eq(Aa) ∩ acl^eq(AB)` that is not in `acl^eq(A)`
  (J. Baldwin, J. Freitag and S. Mutchnik, arXiv:2405.08211, Definition 2.1.7).
* `P0112.CompleteType.IsRegular`: the type is not algebraic, and it is orthogonal to all its forking
  extensions.
* `P0112.CompleteType.HasTrivialPregeometry`: a realization of `p` that depends over `A` on the
  union of two sets of realizations depends on one of them (loc. cit., Definition 4.12).
-/

@[expose] public section

universe u v w u₁

open FirstOrder FirstOrder.Language Set

namespace P0112.CompleteType

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {A : Set M} {α : Type u₁}
  (p : CompleteType L A α)

/-- The type `p` over `A` has **algebraic forking**: for every realization `a` of `p` and every set
`B` such that the type of `a` over `A ∪ B` forks over `A`, the intersection of `acl^eq(Aa)` and
`acl^eq(AB)` is larger than `acl^eq(A)`. -/
def HasAlgebraicForking : Prop :=
  ∀ (N : Type (max u v w u₁)) [L.Structure N] (e : M ↪ₑ[L] N) (a : α → N) (B : Set N),
    p.Realizes e a → L.TypeForks a (e '' A ∪ B) (e '' A) →
      L.aclEq (e '' A ∪ range a) ∩ L.aclEq (e '' A ∪ B) ≠ L.aclEq (e '' A)

/-- The type `p` over `A` is **regular**: it is not algebraic, and it is orthogonal to all its
forking extensions. -/
structure IsRegular : Prop where
  /-- The type is not algebraic: some entry of a realization is not algebraic over `A`. -/
  exists_notMem_acl (N : Type (max u v w u₁)) [L.Structure N] (e : M ↪ₑ[L] N) (a : α → N)
    (ha : p.Realizes e a) : ∃ i, a i ∉ L.acl N (e '' A)
  /-- The type is orthogonal to its forking extensions: let `a` and `b` be realizations of `p`, and
  let `D ⊇ A` be a set such that the type of `a` over `D` does not fork over `A` and the type of `b`
  over `D` forks over `A`. Then the type of `a` over `D ∪ b` does not fork over `D`. -/
  not_typeForks (N : Type (max u v w u₁)) [L.Structure N] (e : M ↪ₑ[L] N) (D : Set N) (a b : α → N)
    (hD : e '' A ⊆ D) (ha : p.Realizes e a) (hb : p.Realizes e b) (haD : ¬ L.TypeForks a D (e '' A))
    (hbD : L.TypeForks b D (e '' A)) : ¬ L.TypeForks a (D ∪ range b) D

/-- The **pregeometry** of the type `p` over `A` is **trivial**: if `X` and `Y` are sets of
realizations of `p`, and a realization `a` of `p` depends on `X ∪ Y` over `A`, then it depends on
`X` or on `Y` over `A`. Here `a` depends on `X` if the type of `a` over `A` and the entries of all
members of `X` forks over `A`. -/
def HasTrivialPregeometry : Prop :=
  ∀ (N : Type (max u v w u₁)) [L.Structure N] (e : M ↪ₑ[L] N) (a : α → N) (X Y : Set (α → N)),
    p.Realizes e a → (∀ x ∈ X ∪ Y, p.Realizes e x) →
      L.TypeForks a (e '' A ∪ ⋃ x ∈ X ∪ Y, range x) (e '' A) →
        L.TypeForks a (e '' A ∪ ⋃ x ∈ X, range x) (e '' A) ∨
          L.TypeForks a (e '' A ∪ ⋃ x ∈ Y, range x) (e '' A)

end P0112.CompleteType
