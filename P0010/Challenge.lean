module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.ModelTheory.Definability

/-!
# Castle and Hasson's theorem, conjectured by Peterzil: another proof

Peterzil's conjecture says that a strongly minimal structure that is interpreted in an o-minimal
structure and is not locally modular interprets an algebraically closed field. This is Castle and
Hasson's theorem: B. Castle and A. Hasson have announced it in *Strongly minimal relics of T-convex
fields*, Model Theory 5 (2026), page 184. Their proof has not yet appeared. The theorems of this
file have another proof.

B. Zilber conjectured that every strongly minimal structure that is not locally modular interprets
an algebraically closed field. E. Hrushovski refuted this, but it is true in several geometric
settings. In 2005, Y. Peterzil asked whether it "holds for strongly minimal structures interpretable
in o-minimal ones" (P. Kowalski and S. Randriambololona, *Strongly minimal reducts of valued
fields*, arXiv:1408.3298v2, page 1). For fields this is Conjecture 2 of B. Castle, *The o-minimal
Zilber conjecture in dimension greater than 2*, Adv. Math. 502 (2026), arXiv:2406.09285v1:

*Suppose `R` is an o-minimal expansion of a real closed field, and `M` is a non-locally modular
strongly minimal `R`-relic. Then `M` interprets a copy of the algebraically closed field `R[i]`.*

An `R`-relic is a structure whose definable sets are all interpretable in `R`. Castle writes that a
solution of the conjecture "would give a satisfying (local) description of all relics of o-minimal
structures (or at least relics of o-minimal expansions of fields)".

Such a structure `M` has the o-minimal dimension `2`: A. Hasson, A. Onshuus and Y. Peterzil excluded
the dimension `1`, and Castle the dimensions above `2`. P. Eleftheriou, A. Hasson and Y. Peterzil
proved the conjecture for the structures `M` of dimension `2` that expand a group. So Castle reduced
the conjecture to Step 3 in Section 1.2 of that paper: if the dimension of `M` is `2`, then `M`
interprets a strongly minimal group. This is what Castle and Hasson announce. In the paper of the
announcement they also show how the case of an arbitrary o-minimal structure with a dense order
follows from the case of expansions of real closed fields (arXiv:2410.22442v1, Corollary 3.7).

The theorems here are about all o-minimal structures. The order is not assumed to be dense.

* `P0010.interprets_field_on_interval`: let `M` be a strongly minimal structure that is interpreted
  in an o-minimal structure `U` and that is not locally modular. Then there is a real closed field
  whose universe is an open interval `J` of `U` and which is definable in `U`, such that the field
  `J[i]` is interpretable in `M`.
* `P0010.interprets_field_adjoin_i`: if `U` is an expansion of an ordered field `R`, then the
  theorem holds for the field `R` in place of `J`. This contains the conjecture as it is stated by
  Castle. (An ordered field that has an o-minimal expansion is always real closed.)
* `P0010.exists_definable_ringEquiv`: if `U` is an expansion of an ordered field `R`, then every
  algebraically closed field that is interpretable in `M` is isomorphic to `R[i]`, by an isomorphism
  that is definable in `R`.
* `P0010.dimension_eq_two`: if `U` is an expansion of an ordered field, then the dimension of `M`
  is `2`.
* `P0010.interprets_stronglyMinimal_group`: a strongly minimal group is interpretable in `M`. There
  is no assumption on the dimension of `M`.

## Conventions

* A structure on a set `M` is given by a first-order language `L` and an interpretation of its
  symbols in `M`, which is written `L.Structure M` in Mathlib. The assumptions `Field R`,
  `LinearOrder R` and `IsStrictOrderedRing R` say that `R` is an ordered field. A subset `J` of a
  linear order `U` has the order of `U`, and `↑x` is the element `x` of `J` as an element of `U`.
* `Fin n` is the set `{0, …, n - 1}`, and a function `x : Fin n → M` is an `n`-tuple of elements of
  `M`. A function `z : Fin m ⊕ Fin n → M` is a pair of an `m`-tuple `z ∘ Sum.inl` and an `n`-tuple
  `z ∘ Sum.inr`, and `Sum.elim x y` is the pair of the tuples `x` and `y`. A function
  `z : Fin k × Fin n → M` is a `k`-tuple of `n`-tuples.
* `(univ : Set M).Definable L S` says that the set `S` of tuples is definable in the structure `M`
  by a first-order formula of `L` with arbitrary parameters from `M`. For a set `S` of elements this
  is `(univ : Set M).Definable₁ L S`. An *interpretable* set is the quotient of a definable set of
  tuples by a definable equivalence relation; here, too, parameters are allowed.
* `φ.Realize (Sum.elim u y)` says that `φ(u; y)` is true, for a formula `φ` whose free variables are
  divided into two tuples. The tuple `fun _ ↦ y` of length `1` has the entry `y`.
* `S.encard` is the number of elements of the set `S`, which may be infinite, and `Sᶜ` is the
  complement of `S`. `f '' S` is the image of `S` under the function `f`, and `SurjOn f S univ` says
  that `f` maps `S` onto the whole set.
* `QuadraticAlgebra R (-1) 0` is the field `R[i]` with `i ^ 2 = -1`, and `⟨a, b⟩` is its element
  `a + b i`. If `R` is real closed, then `R[i]` is algebraically closed.
* The letters `u`, `v`, `w`, … in `Language.{u, v}` and `Type w` are parameters of Lean for the size
  of the languages and of the structures. They are arbitrary.
-/

@[expose] public section

open Set FirstOrder

universe u v u' v' w w' w''

/-! ### O-minimal structures -/

namespace Set

variable {M : Type*} [LinearOrder M]

/-- The set `I` is an **open interval**, which may be empty or unbounded: `∅`, the whole line,
`(-∞, b)`, `(a, ∞)` or `(a, b)`. -/
def IsOpenIntervalOrRay (I : Set M) : Prop :=
  I = ∅ ∨ I = Set.univ ∨ (∃ b : M, I = Set.Iio b) ∨ (∃ a : M, I = Set.Ioi a) ∨
    ∃ a b : M, I = Set.Ioo a b

/-- The set `S` is a **finite union of points and open intervals**: it is the union of a finite set
`P` of points and of the members of a finite set `ℐ` of open intervals. -/
def IsFiniteUnionOfPointsAndIntervals (S : Set M) : Prop :=
  ∃ (P : Set M) (ℐ : Set (Set M)),
    P.Finite ∧ ℐ.Finite ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧ S = P ∪ ⋃₀ ℐ

end Set

/-- A structure on a linearly ordered set `M` is **o-minimal** if every subset of `M` that is
definable with parameters from `M` is a finite union of points and open intervals. (P. Eleftheriou,
A. Hasson and Y. Peterzil, *Strongly minimal groups in o-minimal structures*, J. Eur. Math. Soc. 23
(2021), arXiv:1810.01650v3, Section 2.1. There the order is dense, has no end points and is a part
of the structure. Here the order is arbitrary. In the theorems below it is definable in the
structure by the assumption `hlt`.) -/
class FirstOrder.Language.IsOMinimal (L : Language) (M : Type*) [LinearOrder M] [L.Structure M] :
    Prop where
  /-- Every definable subset of `M` is a finite union of points and open intervals. -/
  isFiniteUnionOfPointsAndIntervals_of_definable₁ :
    ∀ ⦃s : Set M⦄, (Set.univ : Set M).Definable₁ L s → s.IsFiniteUnionOfPointsAndIntervals

/-! ### Strongly minimal structures -/

namespace FirstOrder.Language

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- The structure `M` is **strongly minimal**: it is infinite, and for every formula `φ(x; y)` with
a single variable `y` there is a number `k` such that, for every tuple `u`, the set of all `y` with
`φ(u; y)` has at most `k` elements or its complement has at most `k` elements. By compactness this
says that in every structure that is elementarily equivalent to `M`, all definable sets of elements
are finite or cofinite. (B. Castle, *The o-minimal Zilber conjecture in dimension greater than 2*,
Section 1.1: "every definable subset of `M` is finite or cofinite (uniformly in families)".) -/
def IsStronglyMinimal : Prop :=
  Infinite M ∧ ∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)), ∃ k : ℕ,
    ∀ u : Fin n → M,
      {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k ∨
        {y : M | ¬ φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k

end FirstOrder.Language

namespace P0010

/-- For a set `Y` of `m`-tuples: there are infinitely many `x₀` such that there are infinitely many
`x₁` such that … such that `(x₀, …, xₘ₋₁)` belongs to `Y`. For `m = 0` this says that `Y` is not
empty. (`Fin.cons a y` is the tuple with the first entry `a` that goes on with the tuple `y`.) -/
def IteratedInfinite {M : Type w} : ∀ {m : ℕ}, Set (Fin m → M) → Prop
  | 0, Y => Y.Nonempty
  | _ + 1, Y => {a : M | IteratedInfinite {y | (Fin.cons a y : Fin _ → M) ∈ Y}}.Infinite

/-- The **rank** of the set `S` of tuples is at least `m`: for some choice `σ` of `m` coordinates
there are infinitely many `x₀` such that there are infinitely many `x₁` such that … such that
`(x₀, …, xₘ₋₁)` is the tuple of these coordinates of an element of `S`. -/
def RankGE {M : Type w} {α : Type*} (m : ℕ) (S : Set (α → M)) : Prop :=
  ∃ σ : Fin m → α, IteratedInfinite ((fun x : α → M => x ∘ σ) '' S)

/-- The rank of the set `S` of tuples is `m`. For a definable set `S` in a strongly minimal
structure this is the Morley rank: in both cases the rank is at least `m` if and only if, in some
elementary extension, `S` has a point with `m` coordinates that are algebraically independent over
the parameters of `S`. -/
def HasRank {M : Type w} {α : Type*} (m : ℕ) (S : Set (α → M)) : Prop :=
  RankGE m S ∧ ¬ RankGE (m + 1) S

/-- The strongly minimal structure `M` is **locally modular**: there is no definable family of plane
curves `C_s = {P | (s, P) ∈ C}`, for `s` in `S`, such that the set `S` of parameters has rank `2`,
all sets `C_s` have rank `1`, and for every `s` in `S` there are only finitely many `s'` in `S` for
which `C_s ∩ C_{s'}` is infinite. (B. Castle, *Zilber's restricted trichotomy in characteristic
zero*, J. Amer. Math. Soc. 37 (2024), arXiv:2209.00730v1, Definition 2.28 and Remark 2.29. The
definition by the modular law for algebraically closed sets is equivalent, see M. Bays, *Geometric
stability theory*, Theorem 3.12.) -/
def IsLocallyModular (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ¬ ∃ (k : ℕ) (S : Set (Fin k → M)) (C : Set (Fin k ⊕ Fin 2 → M)),
    (univ : Set M).Definable L S ∧ (univ : Set M).Definable L C ∧ HasRank 2 S ∧
    (∀ s ∈ S, HasRank 1 {P : Fin 2 → M | Sum.elim s P ∈ C}) ∧
    ∀ s ∈ S, {s' ∈ S | {P : Fin 2 → M | Sum.elim s P ∈ C ∧ Sum.elim s' P ∈ C}.Infinite}.Finite

/-! ### Interpretations -/

/-- The structure `M` for the language `L'` is **interpreted** in the structure `R` for the language
`L`: there is a map `proj` of a set `carrier` of tuples from `R` onto `M` such that for every
relation on `M` that is definable in `M`, the corresponding relation on `carrier` is definable in
`R`. So `M` is an `R`-relic. (B. Castle, *The o-minimal Zilber conjecture in dimension greater than
2*, after Theorem 1: a structure "whose definable sets are all interpretable sets in `R`".)

For the set `M` itself and for the diagonal of `M × M` this says that `carrier` and the relation
`proj u = proj v` on `carrier` are definable in `R`. -/
structure InducedReduct (L : Language.{u, v}) (R : Type w) [L.Structure R]
    (L' : Language.{u', v'}) (M : Type w') [L'.Structure M] where
  /-- The length of the tuples that represent the elements of `M`. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of `M`. -/
  carrier : Set (Fin n → R)
  /-- The element of `M` that a tuple represents. Outside of `carrier` the values do not matter. -/
  proj : (Fin n → R) → M
  /-- Every element of `M` is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  /-- The relations that are definable in `M` are definable in `R`. -/
  definable : ∀ (k : ℕ) (S : Set (Fin k → M)), (univ : Set M).Definable L' S →
    (univ : Set R).Definable L {z : Fin k × Fin n → R |
      (∀ i, (fun j => z (i, j)) ∈ carrier) ∧ (fun i => proj fun j => z (i, j)) ∈ S}

/-- The ring `F` is **interpretable** in the structure `U`: there is a map `proj` of a definable set
`carrier` of tuples from `U` onto `F` such that the equality, the addition and the multiplication of
`F` are definable relations on `carrier`. -/
structure InterpRing (L : Language.{u, v}) (U : Type w) [L.Structure U] (F : Type w') [Ring F] where
  /-- The length of the tuples that represent the elements of the ring. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of the ring. -/
  carrier : Set (Fin n → U)
  /-- The element that a tuple represents. Outside of `carrier` the values do not matter. -/
  proj : (Fin n → U) → F
  /-- Every element of the ring is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  /-- The set of the representing tuples is definable. -/
  definable_carrier : (univ : Set U).Definable L carrier
  /-- That two tuples represent the same element is a definable relation. -/
  definable_eq : (univ : Set U).Definable L {z : Fin n ⊕ Fin n → U |
    (z ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧ proj (z ∘ Sum.inl) = proj (z ∘ Sum.inr)}
  /-- The addition is definable. -/
  definable_add : (univ : Set U).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → U |
    (z ∘ Sum.inl ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧
      proj (z ∘ Sum.inl ∘ Sum.inl) + proj (z ∘ Sum.inl ∘ Sum.inr) = proj (z ∘ Sum.inr)}
  /-- The multiplication is definable. -/
  definable_mul : (univ : Set U).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → U |
    (z ∘ Sum.inl ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧
      proj (z ∘ Sum.inl ∘ Sum.inl) * proj (z ∘ Sum.inl ∘ Sum.inr) = proj (z ∘ Sum.inr)}

/-- The universe of an interpretable ring `F` is a **strongly minimal set**: it is infinite, and for
every definable family of subsets there is a number `k` such that every member of the family has at
most `k` elements or its complement has at most `k` elements. Here the member of the family that
belongs to the parameter `c` consists of the elements that are represented by a tuple `x` with
`(x, c) ∈ S`. (The definition for structures above is the same condition for the set `M`.) -/
def InterpRing.IsStronglyMinimal {L : Language.{u, v}} {U : Type w} [L.Structure U] {F : Type w'}
    [Ring F] (D : InterpRing L U F) : Prop :=
  Infinite F ∧ ∀ (m : ℕ) (S : Set (Fin D.n ⊕ Fin m → U)), (univ : Set U).Definable L S →
    ∃ k : ℕ, ∀ c : Fin m → U,
      (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}).encard ≤ k ∨
        (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S})ᶜ.encard ≤ k

/-- The relation `Γ` between the elements of an interpretable ring `F` and the elements of the
structure `U` is **interpretable** in `U`: the set of all pairs of a tuple that represents an
element `x` of `F` and of an element `y` of `U` with `(x, y) ∈ Γ` is definable. -/
def InterpRing.IsDefinableRel {L : Language.{u, v}} {U : Type w} [L.Structure U] {F : Type w'}
    [Ring F] (D : InterpRing L U F) (Γ : Set (F × U)) : Prop :=
  (univ : Set U).Definable L {z : Fin D.n ⊕ Fin 1 → U |
    z ∘ Sum.inl ∈ D.carrier ∧ (D.proj (z ∘ Sum.inl), z (Sum.inr 0)) ∈ Γ}

/-- The projections of the set `Γ ⊆ X × Y` to `X` and to `Y` have finite fibres, and their images
have finite complements. -/
def IsFiniteCorrespondence {X : Type*} {Y : Type*} (Γ : Set (X × Y)) : Prop :=
  (∀ x, {y | (x, y) ∈ Γ}.Finite) ∧ (∀ y, {x | (x, y) ∈ Γ}.Finite) ∧
    {x | ∃ y, (x, y) ∈ Γ}ᶜ.Finite ∧ {y | ∃ x, (x, y) ∈ Γ}ᶜ.Finite

/-! ### The dimension -/

/-- The **dimension** of the set `A` of tuples is at least `d`: for some choice `σ` of `d`
coordinates, the projection of `A` to these coordinates contains an open box, that is, a product of
`d` open intervals `(a i, b i)` with `a i < b i`. For `d = 0` this says that `A` is not empty. (The
definition is used only for ordered fields. There the order is dense, and these intervals are not
empty.) -/
def DimGE {U : Type w} [LinearOrder U] {α : Type*} (d : ℕ) (A : Set (α → U)) : Prop :=
  ∃ (σ : Fin d → α) (a b : Fin d → U), (∀ i, a i < b i) ∧
    ∀ x : Fin d → U, (∀ i, a i < x i ∧ x i < b i) → ∃ y ∈ A, y ∘ σ = x

/-- The dimension of the set `A` of tuples is `d`. For a definable set in an o-minimal expansion of
an ordered field this is the usual dimension (L. van den Dries, *Tame topology and o-minimal
structures*, Chapter 4). -/
def HasDim {U : Type w} [LinearOrder U] {α : Type*} (d : ℕ) (A : Set (α → U)) : Prop :=
  DimGE d A ∧ ¬ DimGE (d + 1) A

end P0010

namespace FirstOrder.Language

/-- The group `Γ` is **interpretable** in the structure `U`: there is a map `proj` of a definable
set `carrier` of tuples from `U` onto `Γ` such that the equality and the multiplication of `Γ` are
definable relations on `carrier`. (For interpretable sets see B. Castle, *Zilber's restricted
trichotomy in characteristic zero*, Convention 2.1.) -/
structure InterpGroup (L : Language.{u, v}) (U : Type w) [L.Structure U] (Γ : Type w')
    [Group Γ] where
  /-- The length of the tuples that represent the elements of the group. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of the group. -/
  carrier : Set (Fin n → U)
  /-- The element that a tuple represents. Outside of `carrier` the values do not matter. -/
  proj : (Fin n → U) → Γ
  /-- Every element of the group is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  /-- The set of the representing tuples is definable. -/
  definable_carrier : (univ : Set U).Definable L carrier
  /-- That two tuples represent the same element is a definable relation. -/
  definable_eq : (univ : Set U).Definable L {z : Fin n ⊕ Fin n → U |
    (z ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧ proj (z ∘ Sum.inl) = proj (z ∘ Sum.inr)}
  /-- The multiplication is definable. -/
  definable_mul : (univ : Set U).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → U |
    (z ∘ Sum.inl ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧
      proj (z ∘ Sum.inl ∘ Sum.inl) * proj (z ∘ Sum.inl ∘ Sum.inr) = proj (z ∘ Sum.inr)}

/-- An interpretable group is **strongly minimal** if it is infinite and for every definable family
of subsets there is a number `k` such that every member of the family has at most `k` elements or
its complement has at most `k` elements. Here the member of the family that belongs to the parameter
`c` consists of the elements that are represented by a tuple `x` with `(x, c) ∈ S`. (The definition
for structures above is the same condition for the set `M`.) -/
def InterpGroup.IsStronglyMinimal {L : Language.{u, v}} {U : Type w} [L.Structure U] {G : Type w'}
    [Group G] (D : L.InterpGroup U G) : Prop :=
  Infinite G ∧ ∀ (m : ℕ) (S : Set (Fin D.n ⊕ Fin m → U)), (univ : Set U).Definable L S →
    ∃ k : ℕ, ∀ c : Fin m → U,
      (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}).encard ≤ k ∨
        (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S})ᶜ.encard ≤ k

end FirstOrder.Language

/-! ### The theorems -/

namespace P0010

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M]

/-- **Zilber's trichotomy for strongly minimal structures that are interpreted in an o-minimal
structure.** This is Castle and Hasson's theorem, conjectured by Peterzil, in a more general form:
the order need not be dense. Let `U` be an o-minimal structure; its order is
definable, but it need not be dense. Let `M` be a strongly minimal structure that is interpreted in
`U` and that is not locally modular. Then there are an open interval `J` of `U` and a field with the
universe `J` such that:

* with the order of `U` the field `J` is an ordered field, it is real closed, and its addition and
  its multiplication are definable in `U`;
* the algebraically closed field `J[i]` is interpretable in `M`, and its universe is a strongly
  minimal set;
* the isomorphism between the interpreted field and `J[i]` is definable in `U`: this is the
  statement about the set of all pairs of a tuple of representatives in `U` for a tuple in `M` that
  represents `x + y i`, and of the pair `(x, y)`;
* there is a relation `Γ` between the elements of `J[i]` and the elements of `M` that is
  interpretable in `M` and whose two projections have finite fibres and images with finite
  complements. -/
theorem interprets_field_on_interval {U : Type w} [LinearOrder U] [L.Structure U] [L.IsOMinimal U]
    (hlt : (univ : Set U).Definable L {z : Fin 2 → U | z 0 < z 1})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L U L' M) (hlm : ¬ IsLocallyModular L' M) :
    ∃ (J : Set U) (_ : Field J), J.IsOpenIntervalOrRay ∧ IsStrictOrderedRing J ∧ IsRealClosed J ∧
      (univ : Set U).Definable L {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x + y)]} ∧
      (univ : Set U).Definable L {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x * y)]} ∧
      ∃ D : InterpRing L' M (QuadraticAlgebra J (-1) 0), D.IsStronglyMinimal ∧
        (univ : Set U).Definable L {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → U |
          (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
          (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
          ∃ x y : J, z (.inr 0) = x ∧ z (.inr 1) = y ∧
            D.proj (fun i => I.proj fun j => z (.inl (i, j))) = ⟨x, y⟩} ∧
        ∃ Γ : Set (QuadraticAlgebra J (-1) 0 × M), D.IsDefinableRel Γ ∧
          IsFiniteCorrespondence Γ := by
  sorry

/-- **Peterzil's conjecture for fields.** Let `R` be an o-minimal expansion of an ordered field,
that is, an ordered field with an o-minimal structure in which the order, the addition and the
multiplication are definable. Let `M` be a strongly minimal structure that is interpreted in `R` and
that is not locally modular. Then the field `R` can be taken for `J` in the first theorem: `R` is
real closed, and the algebraically closed field `R[i]` is interpretable in `M`, by an interpretation
with a strongly minimal universe; the isomorphism between the interpreted field and `R[i]` is
definable in `R`; and there is a relation `Γ` between `R[i]` and `M` as in the first theorem. -/
theorem interprets_field_adjoin_i {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [L.Structure R] [L.IsOMinimal R]
    (hlt : (univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L R L' M) (hlm : ¬ IsLocallyModular L' M) :
    IsRealClosed R ∧ ∃ D : InterpRing L' M (QuadraticAlgebra R (-1) 0), D.IsStronglyMinimal ∧
      (univ : Set R).Definable L {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → R |
        (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
        (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
        D.proj (fun i => I.proj fun j => z (.inl (i, j))) = ⟨z (.inr 0), z (.inr 1)⟩} ∧
      ∃ Γ : Set (QuadraticAlgebra R (-1) 0 × M), D.IsDefinableRel Γ ∧
        IsFiniteCorrespondence Γ := by
  sorry

/-- **The algebraically closed fields that are interpretable in `M`.** Let `R` be an o-minimal
expansion of an ordered field, and let `M` be a structure that is interpreted in `R`. Every
algebraically closed field `F` that is interpretable in `M` is isomorphic to `R[i]`, by an
isomorphism `θ` that is definable in `R`: this is the statement about the set of all pairs of a
tuple of representatives in `R` for a tuple in `M` that represents an element `x` of `F`, and of the
pair `(a, b)` with `θ x = a + b i`. Here `M` need not be strongly minimal. So, up to isomorphisms
that are definable in `R`, there is at most one algebraically closed field that is interpretable in
`M`. (This is a case of Theorem 1.1 of M. Otero, Y. Peterzil and A. Pillay, *On groups and rings
definable in o-minimal expansions of real closed fields*, Bull. London Math. Soc. 28 (1996),
7–14.) -/
theorem exists_definable_ringEquiv {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [L.Structure R] [L.IsOMinimal R]
    (hlt : (univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2})
    (I : InducedReduct L R L' M) {F : Type w''} [Field F] [IsAlgClosed F] (D : InterpRing L' M F) :
    ∃ θ : F ≃+* QuadraticAlgebra R (-1) 0,
      (univ : Set R).Definable L {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → R |
        (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
        (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
        θ (D.proj fun i => I.proj fun j => z (.inl (i, j))) = ⟨z (.inr 0), z (.inr 1)⟩} := by
  sorry

/-- **The dimension of `M` is `2`.** Let `R` be an o-minimal expansion of an ordered field, and let
`M` be a strongly minimal structure that is interpreted in `R` and that is not locally modular. The
elements of `M` are represented by tuples from `R`. There is a definable set `A` of tuples that
contains exactly one representative of every element of `M`, and every set `A` of this kind has the
dimension `2`. (`BijOn I.proj A univ` says that `I.proj` maps `A` bijectively onto `M`.) -/
theorem dimension_eq_two {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [L.Structure R] [L.IsOMinimal R]
    (hlt : (univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L R L' M) (hlm : ¬ IsLocallyModular L' M) :
    (∃ A : Set (Fin I.n → R), (univ : Set R).Definable L A ∧ A ⊆ I.carrier ∧
      BijOn I.proj A univ) ∧
    ∀ A : Set (Fin I.n → R), (univ : Set R).Definable L A → A ⊆ I.carrier →
      BijOn I.proj A univ → HasDim 2 A := by
  sorry

/-- **The group.** Let `U` be an o-minimal structure whose order is definable, and let `M` be
a strongly minimal structure that is interpreted in `U` and that is not locally modular. Then a
strongly minimal group is interpretable in `M`. -/
theorem interprets_stronglyMinimal_group {U : Type w} [LinearOrder U] [L.Structure U]
    [L.IsOMinimal U] (hlt : (univ : Set U).Definable L {z : Fin 2 → U | z 0 < z 1})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L U L' M) (hlm : ¬ IsLocallyModular L' M) :
    ∃ (Γ : Type w) (_ : Group Γ) (D : L'.InterpGroup M Γ), D.IsStronglyMinimal := by
  sorry

end P0010
