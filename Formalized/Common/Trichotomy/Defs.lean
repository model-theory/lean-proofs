module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.ModelTheory.Definability

/-!
# Local modularity, and interpretable structures and rings

This file has the definitions that are needed to state theorems like Zilber's trichotomy for the
strongly minimal structures that are interpretable in a given structure, for example in a field.

* `Trichotomy.RankGE m S`, `Trichotomy.HasRank m S`: the rank of a definable subset `S` of a power
  of a strongly minimal structure, defined by counting. The rank is at least `m` if for some choice
  of `m` coordinates there are infinitely many `x₀` such that there are infinitely many `x₁` such
  that … such that `(x₀, …, x_{m-1})` is the tuple of these coordinates of a point of `S`. In a
  strongly minimal structure this is the Morley rank of `S`.
* `Trichotomy.IsLocallyModular L M`: the strongly minimal structure `M` is locally modular. This is
  the definition by families of plane curves: there is no definable family of plane curves whose set
  of parameters has rank two such that every curve of the family has an infinite intersection with
  only finitely many others. For the equivalence with the other usual definitions see B. Castle,
  *Zilber's restricted trichotomy in characteristic zero*, J. Amer. Math. Soc. 37 (2024), Definition
  2.28 and Remark 2.29.
* `Trichotomy.InducedReduct L R L' M`: the set `M` is interpretable in the `L`-structure `R`, and
  the `L'`-structure `M` is a reduct of the structure that `R` induces on `M`.
* `Trichotomy.InterpRing L U F`: the ring `F` is interpretable in the `L`-structure `U`. This is the
  analogue of `FirstOrder.Language.InterpGroup` for rings.

*Definable* always means definable with parameters.
-/

@[expose] public section

open Set FirstOrder

universe u v u' v' w w'

namespace Trichotomy

/-- `IteratedInfinite Y`, for a set `Y` of tuples: there are infinitely many `x₀` such that there
are infinitely many `x₁` such that … such that `(x₀, …, x_{m-1}) ∈ Y`. -/
def IteratedInfinite {M : Type w} : ∀ {m : ℕ}, Set (Fin m → M) → Prop
  | 0, Y => Y.Nonempty
  | _ + 1, Y => {a : M | IteratedInfinite {y | (Fin.cons a y : Fin _ → M) ∈ Y}}.Infinite

/-- The rank of the set `S` of tuples is at least `m`: for some choice `σ` of `m` coordinates there
are infinitely many `x₀` such that there are infinitely many `x₁` such that … such that
`(x₀, …, x_{m-1})` is the tuple of these coordinates of an element of `S`. -/
def RankGE {M : Type w} {α : Type*} (m : ℕ) (S : Set (α → M)) : Prop :=
  ∃ σ : Fin m → α, IteratedInfinite ((fun x : α → M => x ∘ σ) '' S)

/-- The rank of the set `S` of tuples is `m`. -/
def HasRank {M : Type w} {α : Type*} (m : ℕ) (S : Set (α → M)) : Prop :=
  RankGE m S ∧ ¬ RankGE (m + 1) S

/-- A strongly minimal structure `M` is *locally modular* if there is no definable family of plane
curves `C_s = {P | (s, P) ∈ C}`, `s ∈ S`, such that the set `S` of parameters has rank two, all sets
`C_s` have rank one, and every curve `C_s` has an infinite intersection with only finitely many
curves `C_{s'}`, `s' ∈ S`. -/
def IsLocallyModular (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ¬ ∃ (k : ℕ) (S : Set (Fin k → M)) (C : Set (Fin k ⊕ Fin 2 → M)),
    (univ : Set M).Definable L S ∧ (univ : Set M).Definable L C ∧ HasRank 2 S ∧
    (∀ s ∈ S, HasRank 1 {P : Fin 2 → M | Sum.elim s P ∈ C}) ∧
    ∀ s ∈ S, {s' ∈ S | {P : Fin 2 → M | Sum.elim s P ∈ C ∧ Sum.elim s' P ∈ C}.Infinite}.Finite

/-- The set `M` is interpretable in the structure `R`, and the structure of `M` is a reduct of the
structure that `R` induces on `M`: there is a map `proj` of a set `carrier` of tuples from `R` onto
`M` such that for every relation on `M` that is definable in `M`, the corresponding relation on
`carrier` is definable in `R`.

If we apply this to the set `M` itself and to the diagonal of `M × M`, we see that the set `carrier`
and the relation `proj u = proj v` on `carrier` are definable in `R`. So `M` is the quotient of a
definable set by a definable equivalence relation. -/
structure InducedReduct (L : Language.{u, v}) (R : Type w) [L.Structure R]
    (L' : Language.{u', v'}) (M : Type w') [L'.Structure M] where
  /-- The length of the tuples that represent the elements of `M`. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of `M`. -/
  carrier : Set (Fin n → R)
  /-- The element of `M` that is represented by a tuple. The values outside of `carrier` do not
  matter. -/
  proj : (Fin n → R) → M
  /-- Every element of `M` is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  /-- The relations that are definable in `M` are definable in `R`. -/
  definable : ∀ (k : ℕ) (S : Set (Fin k → M)), (univ : Set M).Definable L' S →
    (univ : Set R).Definable L {z : Fin k × Fin n → R |
      (∀ i, (fun j => z (i, j)) ∈ carrier) ∧ (fun i => proj fun j => z (i, j)) ∈ S}

/-- The ring `F` is interpretable in the structure `U` with parameters: there is a map `proj` from a
definable set `carrier` of tuples onto `F` such that the equality, the addition and the
multiplication of `F` are definable relations on the tuples. -/
structure InterpRing (L : Language.{u, v}) (U : Type w) [L.Structure U] (F : Type w') [Ring F] where
  /-- The length of the tuples. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of the ring. -/
  carrier : Set (Fin n → U)
  /-- The element that is represented by a tuple. The values outside of `carrier` do not matter. -/
  proj : (Fin n → U) → F
  /-- Every element is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  definable_carrier : (univ : Set U).Definable L carrier
  definable_eq : (univ : Set U).Definable L {z : Fin n ⊕ Fin n → U |
    (z ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧ proj (z ∘ Sum.inl) = proj (z ∘ Sum.inr)}
  definable_add : (univ : Set U).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → U |
    (z ∘ Sum.inl ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧
      proj (z ∘ Sum.inl ∘ Sum.inl) + proj (z ∘ Sum.inl ∘ Sum.inr) = proj (z ∘ Sum.inr)}
  definable_mul : (univ : Set U).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → U |
    (z ∘ Sum.inl ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧
      proj (z ∘ Sum.inl ∘ Sum.inl) * proj (z ∘ Sum.inl ∘ Sum.inr) = proj (z ∘ Sum.inr)}

end Trichotomy
