module

public import Formalized.P0095.Structures

/-!
# P0095: fields that are a part of a structure, definitions

In the paper *Minimal fields are algebraically closed*, a structure `M` *contains* the field `K` if
`K` is one of the sorts of `M` and the field operations of `K` are definable in `M`. For example,
`K` may be a field that is interpretable in the structure and that has been added as a new sort. The
theorems in `Formalized.P0095.Arithmetic`, `Formalized.P0095.Consequences` and
`Formalized.P0095.LocallyFinite` are about the case in which `K` is the universe of `M`. This file
contains the definitions for the general case. Definable always means definable with parameters.

## Interpretable fields

* `P0095.ImaginarySort L M X`: the set `X` is a sort of `M^eq`, where parameters from `M` may occur
  in the definition of the sort. Every element of `X` is represented by tuples of elements of `M`,
  the set of the representing tuples is definable, and it is a definable relation that two tuples
  represent the same element. So `X` is the quotient of a definable set by a definable equivalence
  relation.
* `P0095.ImaginarySort.DefinesRing`: the addition and the multiplication of `X` are definable. If
  `X` is a field, this is the usual definition of a field that is interpretable in `M`.
* `P0095.ImaginarySort.Definable₁`, `P0095.ImaginarySort.Definable`: definable subsets of the sort
  `X`, and definable sets of tuples of elements of `X`.
* `P0095.ImaginarySort.IsUniformlyDefinable`, `P0095.ImaginarySort.HasCofinalFamily`: uniformly
  definable families of subsets of `X`, and cofinal families of finite subsets of `X`. The
  parameters of a family are tuples of elements of `M`, and not of `X`.
* `P0095.ImaginarySort.DefinesNat`: a structure that is isomorphic to `(ℕ, +, ·)` is definable, and
  its universe is a definable subset of `X`.

## Fields whose universe is a definable set

* `P0095.IsDefinableRing L e`: the map `e` from the field or ring `K` to `M` is injective, its image
  is definable, and the operations of `K` are definable operations on the image. So we can regard
  `K` as a definable subset of `M`. Then the definable subsets of `K`, and the uniformly definable
  families of subsets of `K`, are those of the structure `M`.
* `P0095.HasCofinalFamilyOn L P`: some uniformly definable family of finite subsets of the set `P`
  is cofinal: every finite subset of `P` is contained in a member of the family.

## Structures with several sorts

The languages of Mathlib have only one sort. As usual, a structure with several sorts is coded by a
structure `M` with one sort: the universe of `M` is the disjoint union of all sorts, there is a
predicate for each sort, and the functions and relations of the given structure are relations on
`M`. If the field `K` is one of the sorts and its operations are definable, then the inclusion `e`
of `K` in `M` satisfies `P0095.IsDefinableRing L e` (`P0095.isDefinableRing_sigmaMk`). The
parameters of a family are arbitrary elements of `M`, and so they may come from all sorts.

A set of tuples of elements of given sorts is definable in the given structure if and only if it is
definable in `M`. This fact explains the definitions, but it is not used here. It is proved in
`Formalized.P0095.Sorts.Coding` (`P0095.ManySorted.definable_iff`), where structures with several
sorts and their definable sets are defined directly.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w w'

namespace P0095

/-! ### Imaginary sorts -/

/-- **Sorts of `M^eq`.** The set `X` is presented as the quotient of a definable set by a definable
equivalence relation: the elements of `X` are represented by tuples of length `dim` of elements of
the structure `M`, by means of the map `proj`. The set `domain` of the representing tuples is
definable in `M` with parameters, and so is the relation that two tuples represent the same element
of `X`.

If `X` is a field with definable operations (`P0095.ImaginarySort.DefinesRing`), then this is an
interpretation of the field in `M`. -/
structure ImaginarySort (L : Language.{u, v}) (M : Type w) [L.Structure M] (X : Type w') where
  /-- The length of the tuples that represent elements of `X`. -/
  dim : ℕ
  /-- The set of the tuples that represent elements of `X`. -/
  domain : Set (Fin dim → M)
  /-- The element that a tuple represents. The values outside of `domain` do not matter. -/
  proj : (Fin dim → M) → X
  /-- Every element of `X` is represented by a tuple. -/
  surjOn : SurjOn proj domain univ
  /-- The set of the representing tuples is definable. -/
  definable_domain : (univ : Set M).Definable L domain
  /-- It is a definable relation that two tuples represent the same element. -/
  definable_eq : (univ : Set M).Definable L {v : Fin 2 × Fin dim → M |
    (∀ a, (fun i => v (a, i)) ∈ domain) ∧ proj (fun i => v (0, i)) = proj fun i => v (1, i)}

namespace ImaginarySort

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {X : Type w'}
  (s : ImaginarySort L M X)

/-- The set of all tuples that represent elements of the subset `S` of the sort `X`. -/
def reps (S : Set X) : Set (Fin s.dim → M) := {t | t ∈ s.domain ∧ s.proj t ∈ S}

/-- A subset `S` of the sort `X` is *definable* in `M` if the set of all tuples that represent
elements of `S` is definable with parameters. -/
def Definable₁ (S : Set X) : Prop := (univ : Set M).Definable L (s.reps S)

/-- A set `S` of tuples of elements of the sort `X`, for example a set of triples, is *definable* in
`M` if the following set is definable with parameters: the set of all families of tuples of elements
of `M` such that these tuples represent elements of `X` and the elements form a tuple in `S`. -/
def Definable {α : Type*} (S : Set (α → X)) : Prop :=
  (univ : Set M).Definable L {v : α × Fin s.dim → M |
    (∀ a, (fun i => v (a, i)) ∈ s.domain) ∧ (fun a => s.proj fun i => v (a, i)) ∈ S}

/-- A family `𝓕` of subsets of the sort `X` is *uniformly definable* in `M` if there are a natural
number `n`, a definable set `Y` of `n`-tuples of elements of `M` and a definable set `Φ` such that a
set `S` belongs to `𝓕` if and only if there is a tuple `c` in `Y` with the following property: the
tuples `t` that represent elements of `S` are the tuples with `(t, c) ∈ Φ`. In other words, the
members of `𝓕` are the sets that a formula `φ(x, c)` defines, where `x` is a variable for elements
of `X` and `c` runs through a definable set of tuples of elements of `M`. A tuple `c` gives no
member of `𝓕` if the set of all `t` with `(t, c) ∈ Φ` does not consist of all representatives of the
elements of some subset of `X`. It would not be more general to allow also elements of `X` as
parameters, because they can be replaced by tuples of elements of `M` that represent them. -/
def IsUniformlyDefinable (𝓕 : Set (Set X)) : Prop :=
  ∃ (n : ℕ) (Y : Set (Fin n → M)) (Φ : Set (Fin s.dim ⊕ Fin n → M)),
    (univ : Set M).Definable L Y ∧ (univ : Set M).Definable L Φ ∧
      ∀ S : Set X, S ∈ 𝓕 ↔ ∃ c ∈ Y, s.reps S = {t | Sum.elim t c ∈ Φ}

/-- Some uniformly definable family of finite subsets of the sort `X` is *cofinal*: every finite
subset of `X` is contained in a member of the family. -/
def HasCofinalFamily : Prop :=
  ∃ 𝓕 : Set (Set X), s.IsUniformlyDefinable 𝓕 ∧ (∀ S ∈ 𝓕, S.Finite) ∧
    ∀ A : Set X, A.Finite → ∃ S ∈ 𝓕, A ⊆ S

/-- A structure that is isomorphic to `(ℕ, +, ·)` is definable in `M`, and its universe is a subset
of the sort `X`: there is an injective map `e` from `ℕ` to `X` such that the image of `e` is
definable, and also the graphs of the two operations on the image that correspond to the addition
and the multiplication of natural numbers. -/
def DefinesNat : Prop :=
  ∃ e : ℕ → X, Function.Injective e ∧ s.Definable₁ (range e) ∧
    s.Definable {v : Fin 3 → X | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (a + b)} ∧
    s.Definable {v : Fin 3 → X | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (a * b)}

/-- The addition and the multiplication of the sort `X` are definable in `M`. If `X` is a field,
this says that the field `X` is interpretable in `M`. The subtraction, the division and the elements
`0` and `1` do not occur in the condition, because they are definable from the addition and the
multiplication. -/
structure DefinesRing [Add X] [Mul X] : Prop where
  /-- The graph of the addition is definable in `M`. -/
  definable_add : s.Definable {v : Fin 3 → X | v 0 + v 1 = v 2}
  /-- The graph of the multiplication is definable in `M`. -/
  definable_mul : s.Definable {v : Fin 3 → X | v 0 * v 1 = v 2}

variable {s} in
/-- A tuple represents an element of `S` if it represents an element of the sort that lies in `S`.
-/
theorem mem_reps_iff {S : Set X} {t : Fin s.dim → M} :
    t ∈ s.reps S ↔ t ∈ s.domain ∧ s.proj t ∈ S :=
  Iff.rfl

/-- Every element of the sort is represented by a tuple. -/
theorem exists_rep (x : X) : ∃ t ∈ s.domain, s.proj t = x := s.surjOn (mem_univ x)

/-- A subset of the sort `X` is determined by the set of the tuples that represent its elements. -/
theorem reps_injective : Function.Injective s.reps := fun S S' h => by
  ext x
  obtain ⟨t, ht, rfl⟩ := s.exists_rep x
  have := Set.ext_iff.1 h t
  simpa [mem_reps_iff, ht] using this

end ImaginarySort

/-! ### Rings whose universe is a definable set -/

/-- The injective map `e` identifies the field or ring `K` with a definable subset of the structure
`M`, and the operations of `K` are definable in `M`. Here an operation is definable if the image of
its graph is a definable set of triples of elements of `M`.

This holds for the inclusion of a sort `K` in a structure with several sorts, coded by a structure
with one sort (`P0095.isDefinableRing_sigmaMk`), and for the identity if the operations of the field
`K` are definable in a structure with universe `K` (`P0095.isDefinableRing_id`). -/
structure IsDefinableRing (L : Language.{u, v}) {M : Type w} [L.Structure M] {K : Type w'} [Add K]
    [Mul K] (e : K → M) : Prop where
  /-- Different elements of `K` correspond to different elements of `M`. -/
  injective : Function.Injective e
  /-- The image of `K` is a definable subset of `M`. -/
  definable_range : (univ : Set M).Definable₁ L (range e)
  /-- The addition of `K` is a definable operation on the image. -/
  definable_add : (univ : Set M).Definable L
    {v : Fin 3 → M | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (a + b)}
  /-- The multiplication of `K` is a definable operation on the image. -/
  definable_mul : (univ : Set M).Definable L
    {v : Fin 3 → M | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (a * b)}

/-- Some uniformly definable family of finite subsets of the set `P` is *cofinal*: every finite
subset of `P` is contained in a member of the family. The set `P` is a subset of the structure `M`,
and the parameters of the family are elements of `M`. -/
def HasCofinalFamilyOn (L : Language.{u, v}) {M : Type w} [L.Structure M] (P : Set M) : Prop :=
  ∃ 𝓕 : Set (Set M), IsUniformlyDefinable L 𝓕 ∧ (∀ S ∈ 𝓕, S.Finite ∧ S ⊆ P) ∧
    ∀ A : Set M, A.Finite → A ⊆ P → ∃ S ∈ 𝓕, A ⊆ S

/-- **Structures with several sorts.** Let `S i` be the sorts of a structure, and let the structure
on the disjoint union of these sets code it. If the sort `S j` is a field or a ring, if it is a
definable subset of the disjoint union, for example because there is a predicate for it, and if its
operations are definable, then the inclusion of `S j` identifies it with a definable ring. -/
theorem isDefinableRing_sigmaMk {L : Language.{u, v}} {ι : Type*} {S : ι → Type*}
    [L.Structure (Σ i, S i)] (j : ι) [Add (S j)] [Mul (S j)]
    (hS : (univ : Set (Σ i, S i)).Definable₁ L {x | x.1 = j})
    (hadd : (univ : Set (Σ i, S i)).Definable L
      {v : Fin 3 → Σ i, S i | ∃ a b, v 0 = ⟨j, a⟩ ∧ v 1 = ⟨j, b⟩ ∧ v 2 = ⟨j, a + b⟩})
    (hmul : (univ : Set (Σ i, S i)).Definable L
      {v : Fin 3 → Σ i, S i | ∃ a b, v 0 = ⟨j, a⟩ ∧ v 1 = ⟨j, b⟩ ∧ v 2 = ⟨j, a * b⟩}) :
    IsDefinableRing L (Sigma.mk j : S j → Σ i, S i) :=
  ⟨sigma_mk_injective, by rw [range_sigmaMk]; exact hS, hadd, hmul⟩

/-- Let `K` be a field that is also a structure for a language `L` in which the field operations are
definable. Then the identity identifies `K` with a definable field in this structure. -/
theorem isDefinableRing_id {L : Language.{u, v}} {K : Type w} [Add K] [Mul K] [L.Structure K]
    [DefinesRing L K] : IsDefinableRing L (id : K → K) where
  injective := Function.injective_id
  definable_range := by
    rw [range_id]
    exact Set.definable_univ
  definable_add := by
    convert DefinesRing.definable_add (L := L) (R := K) using 1
    ext v
    exact ⟨fun ⟨a, b, ha, hb, hab⟩ => by simp [ha, hb, hab], fun h => ⟨_, _, rfl, rfl, h.symm⟩⟩
  definable_mul := by
    convert DefinesRing.definable_mul (L := L) (R := K) using 1
    ext v
    exact ⟨fun ⟨a, b, ha, hb, hab⟩ => by simp [ha, hb, hab], fun h => ⟨_, _, rfl, rfl, h.symm⟩⟩

end P0095
