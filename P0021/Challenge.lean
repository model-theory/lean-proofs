module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Zilber's trichotomy for structures interpretable in algebraically closed valued fields

A structure is *strongly minimal* if it is infinite and if, in every structure that is elementarily
equivalent to it, all definable sets of elements are finite or cofinite. In the 1980s B. Zilber
conjectured that every strongly minimal structure that is not locally modular interprets an infinite
field. E. Hrushovski refuted this, but it is true in several geometric settings. P. Kowalski and
S. Randriambololona, *Strongly minimal reducts of valued fields*, J. Symb. Log. 81 (2016),
arXiv:1408.3298v2, translate a question of Y. Peterzil on o-minimal structures to valued fields
(Conjecture 1.1):

*Let `M` be a strongly minimal structure which is not locally modular and interpretable in an
algebraically closed valued field. Then `M` interprets a field.*

The valuation is not trivial there, and the field in the conclusion has to be infinite, because
finite fields are interpretable in every infinite structure. The conjecture is of interest also for
fields without a valuation. Every uncountable algebraically closed field has a nontrivial valuation,
so the conjecture contains Zilber's trichotomy for the structures that are interpretable in such a
field.

The universe of `M` is the quotient of a definable set of tuples from the valued field `K` by a
definable equivalence relation. Examples of such quotients are the residue field, the value group,
the quotient `K/O` of the additive group of `K` by the valuation ring `O`, and the set of all balls
of a given radius. B. Castle, A. Hasson and J. Ye, *Zilber's trichotomy in Hausdorff geometric
structures*, arXiv:2405.02209v2, proved the conjecture if the universe is a definable set of tuples
itself (Theorem 11.5), and for all quotients if the residue field has characteristic zero or if
`K/O` is locally linear (Definition 12.21 and Theorem 12.27).

The answer is yes: the conjecture is true, for all characteristics of `K` and of its residue field.

* `P0021.interprets_infinite_field`: the conjecture.
* `P0021.exists_embedding_field_or_residueField`: the universe of `M` has a definable embedding in a
  power of `K` or in a power of the residue field.
* `P0021.interprets_field_or_residueField`: the infinite field in the conjecture can be chosen such
  that it is isomorphic to `K` or to the residue field by an isomorphism that is definable in the
  valued field, and such that `M` induces no other structure on it than that of a field.
* `P0021.interprets_field_or_residueField_of_not_isOneBased`: every structure that is interpretable
  in an algebraically closed valued field and is not 1-based interprets an infinite field that is
  isomorphic to `K` or to the residue field by an isomorphism that is definable in the valued field.

In the paper https://model-theory.github.io/papers/P0021/ these are the last statement, part (i) and
part (ii) of Theorem 1.2, and Corollary 1.3, which is stated there for structures of finite Morley
rank.

## Conventions

* A valued field is a field `K` with a valuation ring `O`, that is, a subring that contains `x` or
  `x⁻¹` for every `x` in `K`. In Mathlib this is `O : ValuationSubring K`. The condition `O ≠ ⊤`
  says that `O` is not the whole field, that is, that the valuation is not trivial. There is no
  condition on the characteristics.
* *Definable* always means definable with arbitrary parameters. `(univ : Set M).Definable L S` says
  that the set `S` of tuples is definable in this sense in the structure `M`, by a first-order
  formula of the language `L`.
* `Fin n` is the set `{0, …, n - 1}`, and a function `x : Fin n → M` is an `n`-tuple of elements of
  `M`. A function `z : Fin m ⊕ Fin n → M` is a pair of an `m`-tuple `z ∘ Sum.inl` and an `n`-tuple
  `z ∘ Sum.inr`, and `Sum.elim x y` is the pair of the tuples `x` and `y`. A function `z` on
  `(Fin n ⊕ Fin n) ⊕ Fin n` consists of three `n`-tuples, `z ∘ Sum.inl ∘ Sum.inl`,
  `z ∘ Sum.inl ∘ Sum.inr` and `z ∘ Sum.inr`. A function `z : Fin k × Fin n → M` is a `k`-tuple of
  `n`-tuples.
* `φ.Realize (Sum.elim u y)` says that `φ(u; y)` is true, for a formula `φ` whose free variables are
  divided into two tuples. The tuple `fun _ ↦ y` of length `1` has the entry `y`.
* `S.encard` is the number of elements of the set `S`, which may be infinite. `f '' S` is the image
  of `S` under the function `f`, and `SurjOn f S univ` says that `f` maps `S` onto the whole set.
* `IsLocalRing.ResidueField O` is the residue field of `K`, that is, the quotient of `O` by its
  maximal ideal, and `IsLocalRing.residue O` is the map from `O` onto it. If `h` is a proof that the
  element `y` of `K` belongs to `O`, then `⟨y, h⟩` is `y` as an element of `O`.
* `Nonempty (InterpRing L M F)` says that there is an interpretation of the ring `F` in `M`, as
  defined below.
* `F ≃+* K` is the set of all isomorphisms from the ring `F` onto the ring `K`. In the same way
  `M ↪ₑ[L] N` is the set of all elementary embeddings of the structure `M` in the structure `N`. So
  `Nonempty (M ↪ₑ[L] N)` says that `N` is, up to isomorphism, an elementary extension of `M`.
* The letters `u`, `u'`, `v'`, … in `Type u` and `Language.{u', v'}` are parameters of Lean for the
  size of the fields, of the languages and of the structures. They are arbitrary.
-/

@[expose] public section

open Set FirstOrder

universe u v u' v' w w' w₁ u₂ v₂ w₂

/-! ### Strongly minimal structures -/

/-- The structure `M` is **strongly minimal**: it is infinite, and for every formula `φ(x; y)` with
a single variable `y` there is a number `k` such that, for every tuple `u`, the set of all `y` with
`φ(u; y)` has at most `k` elements or its complement has at most `k` elements. By compactness this
says that in every structure that is elementarily equivalent to `M`, all definable sets of elements
are finite or cofinite. (Castle, Hasson and Ye, Section 1: "every definable subset of `M` is either
finite or co-finite (uniformly in definable families)".) -/
def FirstOrder.Language.IsStronglyMinimal (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Prop :=
  Infinite M ∧ ∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Fin 1)), ∃ k : ℕ,
    ∀ u : Fin n → M,
      {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k ∨
        {y : M | ¬ φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k

namespace P0021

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

/-! ### Valued fields as structures -/

/-- The relation symbol for the valuation ring. It has one argument. -/
inductive ValuationRingRel : ℕ → Type
  | mem : ValuationRingRel 1

/-- The **language of valued fields**: the language of rings with one more symbol, for the valuation
ring. In Lean this is the union (`sum`) of the language of rings with the language that has this
relation symbol and no function symbols. (Kowalski and Randriambololona, Section 1.) -/
abbrev valuedFieldLang : Language := Language.ring.sum ⟨fun _ => Empty, ValuationRingRel⟩

/-- The field `K` with the valuation ring `O` as a structure: the symbols `+`, `·`, `-`, `0`, `1` of
the language of rings have their usual meaning (`compatibleRingOfRing`), and the additional symbol
says that an element of `K` belongs to `O`. -/
@[instance_reducible]
def valuedField {K : Type u} [Field K] (O : ValuationSubring K) : valuedFieldLang.Structure K :=
  letI := Ring.compatibleRingOfRing K
  letI : Language.Structure ⟨fun _ => Empty, ValuationRingRel⟩ K :=
    { funMap := fun f => f.elim
      RelMap := fun | .mem, x => x 0 ∈ O }
  Language.sumStructure _ _ K

/-- The set `S` of tuples from `K` is **definable in the valued field** `K` with the valuation ring
`O`, with parameters from `K`. (`letI := valuedField O` names the structure on `K` that is
meant.) -/
def DefinableIn {K : Type u} [Field K] (O : ValuationSubring K) {α : Type*} (S : Set (α → K)) :
    Prop :=
  letI := valuedField O
  (univ : Set K).Definable valuedFieldLang S

/-! ### Interpretations -/

/-- The structure `M` for the language `L` is **interpreted** in the valued field `K` with the
valuation ring `O`: there is a map `proj` of a set `carrier` of tuples from `K` onto `M` such that
for every relation on `M` that is definable in `M`, the corresponding relation on `carrier` is
definable in the valued field. (Castle, Hasson and Ye, Section 1, call `M` a relic of the valued
field: "the universe `M`, and all `M`-definable subsets of powers of `M`, are interpretable sets".)

For the set `M` itself and for the diagonal of `M × M` this says that `carrier` and the relation
`proj a = proj b` on `carrier` are definable. So the universe of `M` is the quotient of a definable
set by a definable equivalence relation. It is enough to know the condition for the universe, the
equality and the functions and relations of the language `L`, because definable relations are given
by formulas. -/
structure InterpretedIn {K : Type u} [Field K] (O : ValuationSubring K) (L : Language.{u', v'})
    (M : Type w') [L.Structure M] where
  /-- The length of the tuples that represent the elements of `M`. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of `M`. -/
  carrier : Set (Fin n → K)
  /-- The element of `M` that a tuple represents. Outside of `carrier` the values do not matter. -/
  proj : (Fin n → K) → M
  /-- Every element of `M` is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  /-- The relations that are definable in `M` are definable in the valued field. -/
  definable : ∀ (k : ℕ) (S : Set (Fin k → M)), (univ : Set M).Definable L S →
    DefinableIn O {z : Fin k × Fin n → K |
      (∀ i, (fun j => z (i, j)) ∈ carrier) ∧ (fun i => proj fun j => z (i, j)) ∈ S}

/-- The ring `F` is **interpretable** in the structure `M`: there is a map `proj` of a definable set
`carrier` of tuples from `M` onto `F` such that the equality, the addition and the multiplication of
`F` are definable relations on `carrier`. -/
structure InterpRing (L : Language.{u, v}) (M : Type w) [L.Structure M] (F : Type w') [Ring F] where
  /-- The length of the tuples that represent the elements of the ring. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of the ring. -/
  carrier : Set (Fin n → M)
  /-- The element that a tuple represents. Outside of `carrier` the values do not matter. -/
  proj : (Fin n → M) → F
  /-- Every element of the ring is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  /-- The set of the representing tuples is definable. -/
  definable_carrier : (univ : Set M).Definable L carrier
  /-- That two tuples represent the same element is a definable relation. -/
  definable_eq : (univ : Set M).Definable L {z : Fin n ⊕ Fin n → M |
    (z ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧ proj (z ∘ Sum.inl) = proj (z ∘ Sum.inr)}
  /-- The addition is definable. -/
  definable_add : (univ : Set M).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → M |
    (z ∘ Sum.inl ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧
      proj (z ∘ Sum.inl ∘ Sum.inl) + proj (z ∘ Sum.inl ∘ Sum.inr) = proj (z ∘ Sum.inr)}
  /-- The multiplication is definable. -/
  definable_mul : (univ : Set M).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → M |
    (z ∘ Sum.inl ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧
      proj (z ∘ Sum.inl ∘ Sum.inl) * proj (z ∘ Sum.inl ∘ Sum.inr) = proj (z ∘ Sum.inr)}

/-! ### Definable maps to the field and to the residue field -/

section

variable {K : Type u} [Field K] {O : ValuationSubring K} {L : Language.{u', v'}} {M : Type w'}
  [L.Structure M] {F : Type w}

/-- The universe of `M` has a **definable embedding in a power of `K`**: for some `n` there is an
injective map `e` from the universe of `M` to `Kⁿ` that is definable in the valued field `K`. That
`e` is definable means that the set of all pairs `(a, b)` of a tuple `a` that represents an element
`x` of `M` and of the tuple `b = e(x)` is definable. -/
def InterpretedIn.EmbedsInField (I : InterpretedIn O L M) : Prop :=
  ∃ (n : ℕ) (e : M → Fin n → K), Function.Injective e ∧
    DefinableIn O {z : Fin I.n ⊕ Fin n → K |
      z ∘ Sum.inl ∈ I.carrier ∧ e (I.proj (z ∘ Sum.inl)) = z ∘ Sum.inr}

/-- The universe of `M` has a **definable embedding in a power of the residue field** `k`: for some
`n` there is an injective map `e` from the universe of `M` to `kⁿ` that is definable in the valued
field `K`. Here `b` is a tuple of elements of `O` whose residues are the entries of `e(x)`. -/
def InterpretedIn.EmbedsInResidueField (I : InterpretedIn O L M) : Prop :=
  ∃ (n : ℕ) (e : M → Fin n → IsLocalRing.ResidueField O), Function.Injective e ∧
    DefinableIn O {z : Fin I.n ⊕ Fin n → K |
      z ∘ Sum.inl ∈ I.carrier ∧ ∃ h : ∀ i, z (Sum.inr i) ∈ O,
        e (I.proj (z ∘ Sum.inl)) = fun i => IsLocalRing.residue O ⟨z (Sum.inr i), h i⟩}

/-- Let `M` be interpreted in the valued field `K`, and let the ring `F` be interpreted in `M`. An
element of `F` is represented by a tuple of elements of `M`, and each of these is represented by a
tuple from `K`. So the tuple `z` of tuples from `K` **represents** the element `x` of `F` if all
tuples in `z` represent elements of `M` and the tuple of these elements represents `x`. -/
def InterpretedIn.Represents [Ring F] (I : InterpretedIn O L M) (D : InterpRing L M F)
    (z : Fin D.n × Fin I.n → K) (x : F) : Prop :=
  (∀ i, (fun j => z (i, j)) ∈ I.carrier) ∧
    (fun i => I.proj fun j => z (i, j)) ∈ D.carrier ∧ D.proj (fun i => I.proj fun j => z (i, j)) = x

/-- The map `e` from the interpreted ring `F` to `K` is **definable in the valued field** `K`: the
set of all pairs of a tuple that represents an element `x` of `F` and of `e(x)` is definable. -/
def InterpretedIn.IsDefinableToField [Ring F] (I : InterpretedIn O L M) (D : InterpRing L M F)
    (e : F → K) : Prop :=
  DefinableIn O {z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K |
    ∃ x, I.Represents D (z ∘ Sum.inl) x ∧ e x = z (Sum.inr 0)}

/-- The map `e` from the interpreted ring `F` to the residue field is **definable in the valued
field** `K`: the set of all pairs of a tuple that represents an element `x` of `F` and of an element
of `O` whose residue is `e(x)` is definable. -/
def InterpretedIn.IsDefinableToResidueField [Ring F] (I : InterpretedIn O L M)
    (D : InterpRing L M F) (e : F → IsLocalRing.ResidueField O) : Prop :=
  DefinableIn O {z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K |
    ∃ x, I.Represents D (z ∘ Sum.inl) x ∧
      ∃ h : z (Sum.inr 0) ∈ O, e x = IsLocalRing.residue O ⟨z (Sum.inr 0), h⟩}

/-- Let the ring `F` be interpreted in `M`. The set `S` of tuples from `F` is **definable in `M`**
if the set of the tuples from `M` that represent the elements of `S` is definable in `M`. -/
def InterpRing.IsDefinable [Ring F] (D : InterpRing L M F) {m : ℕ} (S : Set (Fin m → F)) : Prop :=
  (univ : Set M).Definable L {z : Fin m × Fin D.n → M |
    (∀ i, (fun j => z (i, j)) ∈ D.carrier) ∧ (fun i => D.proj fun j => z (i, j)) ∈ S}

/-- The set `S` of tuples from the field `F` is **definable in the field** `F`, with parameters from
`F`, by a formula of the language of rings, whose symbols have their usual meaning. -/
def DefinableInField [Field F] {m : ℕ} (S : Set (Fin m → F)) : Prop :=
  letI := Ring.compatibleRingOfRing F
  (univ : Set F).Definable Language.ring S

end

/-! ### Structures that are not 1-based -/

/-- The structure `S` is a **definable set in the structure `N` with the induced structure**. The
set may be the quotient of a definable set of tuples by a definable equivalence relation. So there
is a map `proj` of a set `carrier` of tuples from `N` onto `S`, and a relation on `S` is definable
in the structure `S` if and only if the corresponding relation on `carrier` is definable in `N`. -/
structure InducedStructure (L : Language.{u, v}) (N : Type w) [L.Structure N]
    (L' : Language.{u', v'}) (S : Type w') [L'.Structure S] where
  /-- The length of the tuples that represent the elements of `S`. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of `S`. -/
  carrier : Set (Fin n → N)
  /-- The element of `S` that a tuple represents. Outside of `carrier` the values do not matter. -/
  proj : (Fin n → N) → S
  /-- Every element of `S` is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  /-- The relations on `S` that are definable in `S` are those that are definable in `N`. -/
  definable_iff : ∀ (k : ℕ) (X : Set (Fin k → S)), (univ : Set S).Definable L' X ↔
    (univ : Set N).Definable L {z : Fin k × Fin n → N |
      (∀ i, (fun j => z (i, j)) ∈ carrier) ∧ (fun i => proj fun j => z (i, j)) ∈ X}

/-- The structure `N` is **1-based**: in every elementary extension `N₁` of `N` every strongly
minimal set `S`, possibly a quotient, is locally modular with the induced structure. For structures
of finite Morley rank this is the usual notion (B. Castle, *Zilber's restricted trichotomy in
characteristic zero*, Fact 2.30 and Definition 2.31).

Here the set `S` counts as strongly minimal if the induced structure is strongly minimal. Every
strongly minimal set in the usual sense, that is, every infinite definable set such that in `N₁` and
in its elementary extensions all definable subsets are finite or cofinite, has this property. If the
Morley rank is finite, then the converse is true as well.

The sizes of `N₁`, `L'` and `S` are parameters of the definition, like `u`, `v` and `w`. The theorem
below is true for all sizes. -/
def IsOneBased (L : Language.{u, v}) (N : Type w) [L.Structure N] : Prop :=
  ∀ (N₁ : Type w₁) [L.Structure N₁], Nonempty (N ↪ₑ[L] N₁) →
    ∀ (L' : Language.{u₂, v₂}) (S : Type w₂) [L'.Structure S],
      Nonempty (InducedStructure L N₁ L' S) → L'.IsStronglyMinimal S → IsLocallyModular L' S

/-! ### The theorems -/

variable {K : Type u} [Field K] [IsAlgClosed K] (O : ValuationSubring K) {L : Language.{u', v'}}
  {M : Type w'} [L.Structure M]

/-- **The conjecture of Kowalski and Randriambololona is true.** Let `K` be an algebraically closed
field with a nontrivial valuation ring `O`, and let `M` be a strongly minimal structure that is
interpreted in the valued field `K`. If `M` is not locally modular, then an infinite field `F` is
interpretable in `M`. -/
theorem interprets_infinite_field (hO : O ≠ ⊤) (hM : L.IsStronglyMinimal M)
    (I : InterpretedIn O L M) (hlm : ¬ IsLocallyModular L M) :
    ∃ (F : Type w') (_ : Field F) (_ : Infinite F), Nonempty (InterpRing L M F) := by
  sorry

/-- **The embedding of the universe.** Let `K`, `O` and `M` be as in the first theorem. Then for
some `n` there is an injective map `e` from the universe of `M` to the power `Kⁿ` or to the power
`kⁿ` of the residue field `k` that is definable in the valued field `K`. (Castle, Hasson and Ye
proved this if `k` has characteristic zero or if `K/O` is locally linear, Theorem 12.26.)

In the first case, *definable* means that the set of all pairs `(a, b)` of a tuple `a` that
represents an element `x` of `M` and of the tuple `b = e(x)` is definable. In the second case, `b`
is a tuple of elements of `O` whose residues are the entries of `e(x)`. -/
theorem exists_embedding_field_or_residueField (hO : O ≠ ⊤) (hM : L.IsStronglyMinimal M)
    (I : InterpretedIn O L M) (hlm : ¬ IsLocallyModular L M) :
    ∃ n : ℕ,
      (∃ e : M → Fin n → K, Function.Injective e ∧
        DefinableIn O {z : Fin I.n ⊕ Fin n → K |
          z ∘ Sum.inl ∈ I.carrier ∧ e (I.proj (z ∘ Sum.inl)) = z ∘ Sum.inr}) ∨
      ∃ e : M → Fin n → IsLocalRing.ResidueField O, Function.Injective e ∧
        DefinableIn O {z : Fin I.n ⊕ Fin n → K |
          z ∘ Sum.inl ∈ I.carrier ∧ ∃ h : ∀ i, z (Sum.inr i) ∈ O,
            e (I.proj (z ∘ Sum.inl)) = fun i => IsLocalRing.residue O ⟨z (Sum.inr i), h i⟩} := by
  sorry

/-- **The interpreted field.** Let `K`, `O` and `M` be as in the first theorem, and let `k` be the
residue field. Then an infinite field `F` is interpretable in `M` that has the following properties.

* If the universe of `M` has a definable embedding in a power of `K`, then there is an isomorphism
  from `F` onto `K` that is definable in the valued field `K`.
* If the universe of `M` has a definable embedding in a power of `k`, then there is an isomorphism
  from `F` onto `k` that is definable in the valued field `K`.
* Every set of tuples from `F` that is definable in `M` is definable in the field `F`.

By the second theorem one of the first two cases occurs. (Castle, Hasson and Ye proved this for
structures whose universe is a definable set of tuples from `K`, Theorem 11.5, and for structures
that are interpretable in an algebraically closed field without a valuation, Corollary 11.6.) -/
theorem interprets_field_or_residueField (hO : O ≠ ⊤) (hM : L.IsStronglyMinimal M)
    (I : InterpretedIn O L M) (hlm : ¬ IsLocallyModular L M) :
    ∃ (F : Type w') (_ : Field F) (_ : Infinite F) (D : InterpRing L M F),
      (I.EmbedsInField → ∃ e : F ≃+* K, I.IsDefinableToField D e) ∧
      (I.EmbedsInResidueField →
        ∃ e : F ≃+* IsLocalRing.ResidueField O, I.IsDefinableToResidueField D e) ∧
      ∀ (m : ℕ) (S : Set (Fin m → F)), D.IsDefinable S → DefinableInField S := by
  sorry

/-- **Structures that are not 1-based.** Let `K` be an algebraically closed field with a nontrivial
valuation ring `O`, and let `M` be any structure that is interpreted in the valued field `K`. If `M`
is not 1-based, then an infinite field `F` is interpretable in `M`, and there is an isomorphism from
`F` onto `K` or onto the residue field that is definable in the valued field `K`. (The paper states
this for structures `M` of finite Morley rank. This hypothesis is not needed.) -/
theorem interprets_field_or_residueField_of_not_isOneBased (hO : O ≠ ⊤) (I : InterpretedIn O L M)
    (hM : ¬ IsOneBased L M) :
    ∃ (F : Type w') (_ : Field F) (_ : Infinite F) (D : InterpRing L M F),
      (∃ e : F ≃+* K, I.IsDefinableToField D e) ∨
        ∃ e : F ≃+* IsLocalRing.ResidueField O, I.IsDefinableToResidueField D e := by
  sorry

end P0021
