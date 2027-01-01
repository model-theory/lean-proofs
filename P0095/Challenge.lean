module

public import Mathlib.Computability.RE
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Definability

/-!
# Minimal fields are algebraically closed

An infinite structure is *minimal* if each of its subsets that is definable with parameters is
finite or has a finite complement. By quantifier elimination, every algebraically closed field is
minimal. K.-P. Podewski (*Minimale Ringe*, 1975) conjectured the converse. This is Conjecture 1 in
K. Krupiński, P. Tanović and F. O. Wagner, *Around Podewski's conjecture*, Fund. Math. 222 (2013),
arXiv:1201.5709v2:

*A minimal field is algebraically closed.*

In positive characteristic this was proved by F. O. Wagner, *Minimal fields*, J. Symb. Log. 65
(2000). Krupiński, Tanović and Wagner call the case of characteristic zero "one of the oldest
unsolved problems in algebraic model theory". There the conjecture was known for uncountable fields,
for large fields (J. Koenigsmann), for bounded fields (G. Conant, J. Freitag, C. Terry and J. Ye,
arXiv:2611.31356v2, Corollary 5.6), and for fields on which every definable partial order is
definable from equality (Krupiński, Tanović and Wagner, Theorem 1). The difficulty is that
minimality is a condition on a single structure. It need not hold in elementary extensions, so the
usual methods for strongly minimal structures do not apply.

The answer is yes: the conjecture is true in all characteristics, also for fields with additional
structure. The theorems of this file are those of the paper [P] = *Minimal fields are algebraically
closed*, anonymath:99YEVVTZ56GGv1 (Theorems 1.1, 1.2, 1.3 and 8.3, Corollaries 1.4, 1.5 and 3.1 and
Proposition 8.5). For characteristic zero A. Henriksson has also proved the conjecture, with a proof
in Lean (*A proof of Podewski's conjecture in characteristic zero*, hexagon:2612.12063v1).

* `P0095.isMinimal_iff_isAlgClosed`: a field is minimal if and only if it is algebraically closed.
* `P0095.isAlgClosed_of_isMinimal_expansion`: a minimal field with additional structure is
  algebraically closed.
* `P0095.partial_order_definable_from_equality`: every definable strict partial order on a minimal
  field is definable from equality alone. For characteristic zero this is Conjecture 2 of
  Krupiński, Tanović and Wagner.
* `P0095.isMinimal_ring_dichotomy`: in a minimal associative ring all products are zero, or it is an
  algebraically closed field.
* `P0095.not_isLocallyFinite_iff_cutting_out`: the main step of the proof in characteristic zero. It
  is a theorem on fractional linear transformations and finite subsets of a field, without
  definability.
* `P0095.arithmetic_of_cofinal_family`: how the main step is used. Let some finite subset of a field
  generate an infinite subfield, and let the field have a definable family of finite subsets that is
  large enough. Then arithmetic is definable in the field.
* `P0095.arithmetic_of_cofinal_family_of_part`: the same for a field that is only a part of a
  structure, for example one of several sorts. `P0095.undecidable_of_cofinal_family`: then the
  theory of the structure is undecidable, if its language is finite.
  `P0095.wild_of_cofinal_family`: the structure has the independence property, the strict order
  property and the tree property of the second kind, and its Grothendieck ring is zero.
  `P0095.finite_subsets_definable_of_cofinal_family`: one part of the theorem for all infinite
  fields.
* `P0095.isMinimal_of_finitely_many_classes`: a field is minimal if its definable subsets fall into
  only finitely many classes up to finite sets.

## Conventions

* A structure on a set `M` is given by a first-order language `L` and an interpretation of its
  symbols in `M`, which is written `L.Structure M` in Mathlib. `Language.ring` is the language of
  rings, with the symbols `+`, `*`, `-`, `0` and `1`, and `CompatibleRing K` says that the field `K`
  is a structure for this language in which the symbols have their usual meaning.
* `(univ : Set M).Definable L S` says that the set `S` of tuples is definable in the structure `M`
  by a first-order formula of `L` with arbitrary parameters from `M`. For a set `S` of elements this
  is `(univ : Set M).Definable₁ L S`. *Definable* always means definable with parameters.
* `Fin n → M` is the set of the `n`-tuples `v = (v 0, …, v (n - 1))` of elements of `M`, and
  `Matrix.vecCons x c` is the tuple `(x, c 0, …, c (n - 1))`.
* `ψ : L.Formula (Fin 1 ⊕ Fin N)` is a formula `ψ(x, z)` without parameters, where `x` is a single
  variable and `z` has `N` entries, and `ψ.Realize (Sum.elim (fun _ => a) b)` says that `ψ(a, b)` is
  true. `M ⊨ σ` says that the sentence `σ` is true in `M`.
* `Finset K` consists of the finite subsets of `K`. `Dᶜ` is the complement of the set `D`, and
  `range f` is the image of the function `f`.
* `Subfield.closure X` is the subfield that is generated by the set `X`, and `⊥ : Subfield K` is the
  smallest subfield of `K`, the prime field. `CharZero K` says that `K` has characteristic `0`.
* In Mathlib `x / 0 = 0`. This convention plays no role here, because the theorem on fractional
  linear transformations contains the statement that no denominator is `0`.
* The letters `u`, `v`, `w` and `w'` are parameters of Lean for the size of the languages and of the
  structures. They are arbitrary.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Set

universe u v w w'

/-! ### Minimal structures, and fields with additional structure -/

/-- A structure `M` is **minimal** if it is infinite and every subset of `M` that is definable with
parameters is finite or has a finite complement. (K. Krupiński, P. Tanović and F. O. Wagner,
page 1.) -/
def FirstOrder.Language.IsMinimal (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  Infinite M ∧ ∀ D : Set M, (Set.univ : Set M).Definable₁ L D → D.Finite ∨ Dᶜ.Finite

namespace P0095

/-- Let `R` be a field or a ring that is also a structure for a language `L`. This condition says
that the addition and the multiplication of `R` are definable in the structure. So `R` is a **field
with additional structure**, or a ring with additional structure. The language `L` need not contain
symbols for the operations. In a field, the subtraction, the division, `0` and `1` are then
definable, too. -/
class DefinesRing (L : Language.{u, v}) (R : Type w) [Add R] [Mul R] [L.Structure R] : Prop where
  /-- The graph of the addition is definable. -/
  definable_add : (univ : Set R).Definable L {v : Fin 3 → R | v 0 + v 1 = v 2}
  /-- The graph of the multiplication is definable. -/
  definable_mul : (univ : Set R).Definable L {v : Fin 3 → R | v 0 * v 1 = v 2}

/-! ### Podewski's conjecture and its consequences -/

/-- **Podewski's conjecture for fields without additional structure.** A field `K` is minimal if and
only if it is algebraically closed. The conjecture is the direction from left to right. The other
direction is well known. -/
theorem isMinimal_iff_isAlgClosed (K : Type u) [Field K] [CompatibleRing K] :
    Language.ring.IsMinimal K ↔ IsAlgClosed K := by
  sorry

/-- **Podewski's conjecture for fields with additional structure.** Let `K` be a field that is also
a structure for a language `L` in which the field operations are definable. If this structure is
minimal, then `K` is algebraically closed. -/
theorem isAlgClosed_of_isMinimal_expansion (K : Type w) [Field K] (L : Language.{u, v})
    [L.Structure K] [DefinesRing L K] (h : L.IsMinimal K) : IsAlgClosed K := by
  sorry

/-- **Partial orders on minimal fields.** Let `K` be a minimal field, possibly with additional
structure. Then every strict partial order `r` on `K` that is definable with parameters is definable
with parameters from equality alone.

*Definable from equality alone* means definable in the language without symbols, `Language.empty`.
Every set has exactly one structure for this language. -/
theorem partial_order_definable_from_equality {L : Language.{u, v}} {K : Type w} [Field K]
    [L.Structure K] [DefinesRing L K] [Language.empty.Structure K] (h : L.IsMinimal K)
    (r : K → K → Prop) [IsStrictOrder K r]
    (hr : (univ : Set K).Definable L {v : Fin 2 → K | r (v 0) (v 1)}) :
    (univ : Set K).Definable Language.empty {v : Fin 2 → K | r (v 0) (v 1)} := by
  sorry

/-- **Minimal rings.** Let `R` be an associative ring, possibly with additional structure. It need
not be commutative, and it need not have an identity. If `R` is minimal, then all products in `R`
are zero, or `R` is an algebraically closed field. The second case says that there is a field
structure `F` on the set `R` that has the given addition and multiplication, and that this field is
algebraically closed. -/
theorem isMinimal_ring_dichotomy (R : Type w) [inst : NonUnitalRing R] (L : Language.{u, v})
    [L.Structure R] [DefinesRing L R] (h : L.IsMinimal R) :
    (∀ x y : R, x * y = 0) ∨
      ∃ F : Field R, F.toRing.toNonUnitalRing = inst ∧ IsAlgClosed R := by
  sorry

/-! ### Cutting out finite sets, and arithmetic -/

/-- A field is **locally finite** if each of its finite subsets generates a finite subfield. The
infinite fields with this property are the infinite algebraic extensions of the finite fields. -/
def IsLocallyFinite (K : Type u) [Field K] : Prop :=
  ∀ X : Finset K, (Subfield.closure (X : Set K) : Set K).Finite

/-- **Cutting out finite sets.** For a field `K` the following are equivalent.

* The field `K` is not locally finite: some finite subset of `K` generates an infinite subfield.
* For every finite set `B ⊆ K` there is a finite set `Ω ⊆ K` with the following property. For every
  finite set `S ⊆ K` that contains `Ω` and for every `A ⊆ B` there is a fractional linear
  transformation `g(x) = (a x + b) / (c x + d)` that has no pole in `B`, such that `A` is the set of
  all `x` in `B` with `g(x) ∈ S`.

Nothing is assumed about the elements of `S` outside of `Ω`. For a finite field both conditions
fail. -/
theorem not_isLocallyFinite_iff_cutting_out (K : Type u) [Field K] :
    ¬ IsLocallyFinite K ↔
      ∀ B : Finset K, ∃ Ω : Finset K, ∀ S : Finset K, Ω ⊆ S → ∀ A ⊆ B, ∃ a b c d : K,
        a * d - b * c ≠ 0 ∧ (∀ x ∈ B, c * x + d ≠ 0) ∧
          ∀ x ∈ B, (x ∈ A ↔ (a * x + b) / (c * x + d) ∈ S) := by
  sorry

/-- A family `𝓕` of subsets of a structure `M` is **uniformly definable** if there are a definable
set `Y` of `n`-tuples and a definable set `Φ` of `(n + 1)`-tuples such that the members of `𝓕` are
the sets `{x | (x, c) ∈ Φ}` for the tuples `c` in `Y`. -/
def IsUniformlyDefinable (L : Language.{u, v}) {M : Type w} [L.Structure M] (𝓕 : Set (Set M)) :
    Prop :=
  ∃ (n : ℕ) (Y : Set (Fin n → M)) (Φ : Set (Fin (n + 1) → M)),
    (univ : Set M).Definable L Y ∧ (univ : Set M).Definable L Φ ∧
      ∀ S : Set M, S ∈ 𝓕 ↔ ∃ c ∈ Y, S = {x | Matrix.vecCons x c ∈ Φ}

/-- The structure `M` has a uniformly definable family of finite subsets of `M` that is **cofinal**:
every finite subset of `M` is contained in a member of the family. -/
def HasCofinalFamily (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ 𝓕 : Set (Set M), IsUniformlyDefinable L 𝓕 ∧ (∀ S ∈ 𝓕, S.Finite) ∧
    ∀ A : Set M, A.Finite → ∃ S ∈ 𝓕, A ⊆ S

/-- **Arithmetic is definable** in the structure `M`, or more exactly a structure that is isomorphic
to `(ℕ, +, ·)`: there is an injective map `e` from `ℕ` to `M` such that the image of `e` and the
graphs of the corresponding operations on this image are definable. -/
def DefinesNat (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ e : ℕ → M, Function.Injective e ∧ (univ : Set M).Definable₁ L (range e) ∧
    (univ : Set M).Definable L {v : Fin 3 → M | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (a + b)} ∧
    (univ : Set M).Definable L {v : Fin 3 → M | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (a * b)}

/-- **Cofinal families of finite sets, and arithmetic.** Let `K` be a field with additional
structure that is not locally finite. Suppose that some uniformly definable family of finite subsets
of `K` is cofinal. Then

1. the family of all finite subsets of `K` is uniformly definable;
2. if `K` has characteristic zero, then the set of the natural numbers is definable in `K`, and if
   `θ` is an element of `K` that is transcendental over the prime field, then the set of all powers
   `θ ^ n` is definable in `K`;
3. a structure that is isomorphic to `(ℕ, +, ·)` is definable in `K`.

The sets in the second part are infinite and have infinite complements. So a minimal field that is
not locally finite has no such family. -/
theorem arithmetic_of_cofinal_family {L : Language.{u, v}} {K : Type w} [Field K]
    [L.Structure K] [DefinesRing L K] (hK : ¬ IsLocallyFinite K) (h : HasCofinalFamily L K) :
    IsUniformlyDefinable L {S : Set K | S.Finite} ∧
      ((CharZero K → (univ : Set K).Definable₁ L (range (Nat.cast : ℕ → K))) ∧
        ∀ θ : K, Transcendental (⊥ : Subfield K) θ →
          (univ : Set K).Definable₁ L (range fun n : ℕ => θ ^ n)) ∧
      DefinesNat L K := by
  sorry

/-! ### Fields that are a part of a structure -/

/-- The injective map `e` identifies the field or ring `K` with a definable subset of the structure
`M`, and the operations of `K` are definable in `M`. Here an operation is definable if the image of
its graph is a definable set of triples of elements of `M`.

In [P] a structure `M` *contains* the field `K` if `K` is one of the sorts of `M` and the operations
of `K` are definable in `M`. In Mathlib a structure has only one sort. As usual, a structure with
several sorts is coded by a structure with one sort: its elements are those of the disjoint union of
the sorts, and there is a predicate for each sort. Then the inclusion `e` of the sort `K` has the
properties below. -/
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

/-- **Cofinal families of finite sets, and arithmetic, for a part of a structure** (Theorem 1.3 of
[P], (i) to (iii)). Let the field `K` be a definable subset of the structure `M` with definable
operations, and let `K` be not locally finite. Suppose that some uniformly definable family of
finite subsets of `K` is cofinal. Then

1. the family of all finite subsets of `K` is uniformly definable in `M`;
2. if `K` has characteristic zero, then the set of the natural numbers in `K` is definable in `M`,
   and if `θ` is an element of `K` that is transcendental over the prime field, then the set of all
   powers `θ ^ n` is definable in `M`;
3. a structure that is isomorphic to `(ℕ, +, ·)` is definable in `M`. -/
theorem arithmetic_of_cofinal_family_of_part {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {K : Type w'} [Field K] {e : K → M}
    (he : IsDefinableRing L e) (hK : ¬ IsLocallyFinite K) (h : HasCofinalFamilyOn L (range e)) :
    IsUniformlyDefinable L {S : Set M | S.Finite ∧ S ⊆ range e} ∧
      ((CharZero K → (univ : Set M).Definable₁ L (range fun n : ℕ => e n)) ∧
        ∀ θ : K, Transcendental (⊥ : Subfield K) θ →
          (univ : Set M).Definable₁ L (range fun n : ℕ => e (θ ^ n))) ∧
      DefinesNat L M := by
  sorry

/-- **All infinite fields** (Theorem 8.3 of [P]). The first part of the theorem before is true for
all infinite fields, also for the locally finite ones. -/
theorem finite_subsets_definable_of_cofinal_family {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {K : Type w'} [Field K] [Infinite K] {e : K → M}
    (he : IsDefinableRing L e) (h : HasCofinalFamilyOn L (range e)) :
    IsUniformlyDefinable L {S : Set M | S.Finite ∧ S ⊆ range e} := by
  sorry

/-- The **code** of a term. The symbols of the language have numbers, given by `cF`, and the
variables are numbered by `Encodable.encode`. The code of a variable `a` is the code of the pair
`(0, a)`, and the code of `f(t₁, …, tₙ)` is the code of `(1, n, f, (t₁, …, tₙ))`. Here `Nat.pair` is
a computable bijection between pairs of natural numbers and natural numbers, and a list of natural
numbers is coded by `Encodable.encode`, too. -/
def termCode {L : Language.{0, 0}} (cF : ∀ n, L.Functions n → ℕ) {α : Type} [Encodable α] :
    L.Term α → ℕ
  | .var a => Nat.pair 0 (Encodable.encode a)
  | .func (l := n) f ts => Nat.pair 1 (Nat.pair n (Nat.pair (cF n f)
      (Encodable.encode (List.ofFn fun i => termCode cF (ts i)))))

/-- The **code** of a formula. The symbols of the language have numbers, given by `cF` and `cR`. The
formulas `⊥`, `s = t`, `R(t₁, …, tₙ)`, `φ → ψ` and `∀ x φ` have codes that begin with `0`, `1`, `2`,
`3` and `4`. -/
def formulaCode {L : Language.{0, 0}} (cF : ∀ n, L.Functions n → ℕ)
    (cR : ∀ n, L.Relations n → ℕ) {α : Type} [Encodable α] : ∀ {k : ℕ}, L.BoundedFormula α k → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal s t => Nat.pair 1 (Nat.pair (termCode cF s) (termCode cF t))
  | _, .rel (l := n) R ts => Nat.pair 2 (Nat.pair n (Nat.pair (cR n R)
      (Encodable.encode (List.ofFn fun i => termCode cF (ts i)))))
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (formulaCode cF cR φ) (formulaCode cF cR ψ))
  | _, .all φ => Nat.pair 4 (formulaCode cF cR φ)

/-- The theory of the structure `M` is **undecidable**: if different symbols of the language have
different numbers, then no algorithm decides whether a natural number is the code of a sentence that
is true in `M`. The language is meant to be finite. Then any two numberings can be translated into
each other by an algorithm, and it does not matter which one is used. -/
def HasUndecidableTheory (L : Language.{0, 0}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (cF : ∀ n, L.Functions n → ℕ) (cR : ∀ n, L.Relations n → ℕ),
    (∀ n, Function.Injective (cF n)) → (∀ n, Function.Injective (cR n)) →
      ¬ ComputablePred fun k : ℕ => ∃ σ : L.Sentence, M ⊨ σ ∧ formulaCode cF cR σ = k

/-- **The theory is undecidable** (Theorem 1.3 (iv) of [P]). Let `L` be a finite language, let `M`
be a structure for `L`, and let `K` be as in `arithmetic_of_cofinal_family_of_part`. Then the theory
of `M` is undecidable. If `M` is a structure for a larger language, then the theorem can be applied
to every finite part `L` of this language in which the field and the given family are definable. -/
theorem undecidable_of_cofinal_family {L : Language.{0, 0}} [Finite L.Symbols] {M : Type w}
    [L.Structure M] {K : Type w'} [Field K] {e : K → M} (he : IsDefinableRing L e)
    (hK : ¬ IsLocallyFinite K) (h : HasCofinalFamilyOn L (range e)) : HasUndecidableTheory L M := by
  sorry

/-- The formula `ψ(x, z)`, where `x` is a variable for elements of the set `P`, has the
**independence property**: for every `n` there are tuples `b₁, …, bₙ` such that for every set `S` of
indices some element `a` of `P` satisfies exactly the formulas `ψ(x, bᵢ)` with `i ∈ S`. -/
def HasIndependencePropertyOn {L : Language.{u, v}} {M : Type w} [L.Structure M] {N : ℕ}
    (P : Set M) (ψ : L.Formula (Fin 1 ⊕ Fin N)) : Prop :=
  ∀ n : ℕ, ∃ b : Fin n → Fin N → M, ∀ S : Set (Fin n), ∃ a ∈ P, ∀ i,
    ψ.Realize (Sum.elim (fun _ => a) (b i)) ↔ i ∈ S

/-- The formula `ψ(x, z)`, where `x` is a variable for elements of the set `P`, has the **strict
order property**: for every `n` there are tuples `b₁, …, bₙ` such that the subsets of `P` that are
defined by `ψ(x, b₁), …, ψ(x, bₙ)` form a strictly increasing sequence. -/
def HasStrictOrderPropertyOn {L : Language.{u, v}} {M : Type w} [L.Structure M] {N : ℕ}
    (P : Set M) (ψ : L.Formula (Fin 1 ⊕ Fin N)) : Prop :=
  ∀ n : ℕ, ∃ b : Fin n → Fin N → M, ∀ i j, i < j →
    {a ∈ P | ψ.Realize (Sum.elim (fun _ => a) (b i))} ⊂
      {a ∈ P | ψ.Realize (Sum.elim (fun _ => a) (b j))}

/-- The formula `ψ(x, z)`, where `x` is a variable for elements of the set `P`, has the **tree
property of the second kind**: for every `n` there are tuples `bᵢⱼ`, for `1 ≤ i, j ≤ n`, such that
no element of `P` satisfies two of the formulas `ψ(x, bᵢ₁), …, ψ(x, bᵢₙ)` of one row, but for every
function `f` some element of `P` satisfies all formulas `ψ(x, b₁f₍₁₎), …, ψ(x, bₙf₍ₙ₎)`. -/
def HasTreePropertyTwoOn {L : Language.{u, v}} {M : Type w} [L.Structure M] {N : ℕ}
    (P : Set M) (ψ : L.Formula (Fin 1 ⊕ Fin N)) : Prop :=
  ∀ n : ℕ, ∃ b : Fin n → Fin n → Fin N → M,
    (∀ i j j', j ≠ j' → ¬ ∃ a ∈ P, ψ.Realize (Sum.elim (fun _ => a) (b i j)) ∧
      ψ.Realize (Sum.elim (fun _ => a) (b i j'))) ∧
    ∀ f : Fin n → Fin n, ∃ a ∈ P, ∀ i, ψ.Realize (Sum.elim (fun _ => a) (b i (f i)))

/-- The set `X` of `m`-tuples and the set `Y` of `n`-tuples of elements of `M` are in **definable
bijection**: there is a definable set `G` of pairs such that the pairs in `X × Y` that belong to `G`
form the graph of a bijection between them. If `X` and `Y` are definable, then so is this graph. -/
def InDefinableBijection (L : Language.{u, v}) {M : Type w} [L.Structure M] {m n : ℕ}
    (X : Set (Fin m → M)) (Y : Set (Fin n → M)) : Prop :=
  ∃ G : Set (Fin m ⊕ Fin n → M), (univ : Set M).Definable L G ∧
    (∀ x ∈ X, ∃! y, y ∈ Y ∧ Sum.elim x y ∈ G) ∧ ∀ y ∈ Y, ∃! x, x ∈ X ∧ Sum.elim x y ∈ G

/-- The **definable sets** of a structure `M`: the pairs of a number `n` and a definable set of
`n`-tuples of elements of `M`. -/
def DefinableSets (L : Language.{u, v}) (M : Type w) [L.Structure M] : Type w :=
  {X : Σ n : ℕ, Set (Fin n → M) // (univ : Set M).Definable L X.2}

/-- The relations of the **Grothendieck ring** of `M`. The additive group of this ring is generated
by symbols `[X]` for the definable sets `X` of `M`, with the relations `[X] = [Y]` if `X` and `Y`
are in definable bijection, and `[X ∪ Y] = [X] + [Y]` if `X` and `Y` are disjoint sets of
`n`-tuples. So it is the free abelian group over the definable sets, divided by the subgroup that is
defined here. The multiplication is given by `[X] [Y] = [X × Y]`. -/
def grothendieckRelations (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    AddSubgroup (FreeAddCommGroup (DefinableSets L M)) :=
  AddSubgroup.closure
    ({z | ∃ X Y : DefinableSets L M, InDefinableBijection L X.1.2 Y.1.2 ∧
        z = FreeAddCommGroup.of X - FreeAddCommGroup.of Y} ∪
      {z | ∃ (n : ℕ) (X Y : Set (Fin n → M)) (hX : (univ : Set M).Definable L X)
        (hY : (univ : Set M).Definable L Y), Disjoint X Y ∧
          z = FreeAddCommGroup.of ⟨⟨n, X ∪ Y⟩, hX.union hY⟩ -
            (FreeAddCommGroup.of ⟨⟨n, X⟩, hX⟩ + FreeAddCommGroup.of ⟨⟨n, Y⟩, hY⟩)})

/-- **Consequences** (Corollary 3.1 of [P]). Let `K` and `M` be as in
`arithmetic_of_cofinal_family_of_part`. Then

1. some definable subset of `K` is infinite and has an infinite complement in `K`;
2. there is a formula `ψ(x, z)`, where `x` is a single variable for elements of `K`, that has the
   independence property, the strict order property and the tree property of the second kind;
3. the relations of the Grothendieck ring of `M` generate the whole free abelian group. So this ring
   is the zero ring. -/
theorem wild_of_cofinal_family {L : Language.{u, v}} {M : Type w} [L.Structure M] {K : Type w'}
    [Field K] {e : K → M} (he : IsDefinableRing L e) (hK : ¬ IsLocallyFinite K)
    (h : HasCofinalFamilyOn L (range e)) :
    (∃ D ⊆ range e, (univ : Set M).Definable₁ L D ∧ D.Infinite ∧ (range e \ D).Infinite) ∧
    (∃ (N : ℕ) (ψ : L.Formula (Fin 1 ⊕ Fin N)), HasIndependencePropertyOn (range e) ψ ∧
      HasStrictOrderPropertyOn (range e) ψ ∧ HasTreePropertyTwoOn (range e) ψ) ∧
    grothendieckRelations L M = ⊤ := by
  sorry

/-! ### Fields with few definable sets -/

/-- **Fields with few definable sets** (Proposition 8.5 of [P]). Two subsets of `K` are *almost
equal* if their symmetric difference is finite. Let `K` be an infinite field, possibly with
additional structure. Suppose that the definable subsets of `K` fall into only finitely many classes
with respect to almost equality: every definable set is almost equal to one of finitely many sets.
Then `K` is minimal, and so it is algebraically closed. -/
theorem isMinimal_of_finitely_many_classes {L : Language.{u, v}} {K : Type w} [Field K] [Infinite K]
    [L.Structure K] [DefinesRing L K]
    (h : ∃ 𝒞 : Set (Set K), 𝒞.Finite ∧ ∀ D : Set K, (univ : Set K).Definable₁ L D →
      ∃ C ∈ 𝒞, (symmDiff D C).Finite) : L.IsMinimal K ∧ IsAlgClosed K := by
  sorry

end P0095
