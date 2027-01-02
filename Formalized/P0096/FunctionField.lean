module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# P0096: function fields of general type, and four theorems of algebraic geometry

This file contains the definitions that are needed for the statement of the main theorem, in the
terms of Mathlib. In `P0096.Bridge` they are compared with the definitions that are used in the
proofs, which speak of subfields of one large field.

A variety of general type over a field `F` of characteristic zero is described by its function field
`E`. By the theorem of H. Hironaka, `E` is the function field of a smooth projective variety `X`
over `F`. The prime divisors on all such varieties `X` correspond to certain valuation rings of `E`,
and so the regular pluricanonical forms can be defined without a choice of `X`.

## Main definitions

* `P0096.Coordinates`, `P0096.Coordinates.jacobian`, `P0096.IsPrimeDivisor`,
  `P0096.Coordinates.IsRegular`, `P0096.Coordinates.formField`, `P0096.GeneralType`.
* `P0096.Additivity`, `P0096.GeometricLang`, `P0096.UniformPluricanonicalMaps`,
  `P0096.FiberedPowers`: the four theorems of algebraic geometry, as propositions.
-/

@[expose] public section

namespace P0096

open MvPolynomial

/-! ### General type -/

section GeneralType

variable (F E : Type) [Field F] [Field E] [Algebra F E]

/-- **Coordinates** for the extension `E` of `F`: a transcendence basis `x` with `d` elements,
together with the partial derivatives with respect to `x`, which are derivations of `E` over `F`.
For a finitely generated extension of a field of characteristic zero, every transcendence basis is
a part of exactly one system of coordinates. -/
structure Coordinates (d : ℕ) where
  /-- The coordinates. -/
  x : Fin d → E
  isTranscendenceBasis : IsTranscendenceBasis F x
  /-- The partial derivatives. -/
  partialDeriv : Fin d → Derivation F E E
  partialDeriv_apply : ∀ i j, partialDeriv i (x j) = if i = j then 1 else 0

variable {E} in
/-- The valuation ring `V` of `E` is the local ring of a **prime divisor** of `E` over `F`, where
`d` is the transcendence degree of `E` over `F`. This means: `V` contains `F` and is different from
`E`, and there are `d - 1` elements `w` of `V` whose residues are algebraically independent over
`F`. The last condition says that for all nonzero polynomials `p` over `F` the element `p(w)` is a
unit of `V`. These valuation rings are the local rings of the prime divisors on the smooth
projective varieties over `F` with the function field `E`. -/
structure IsPrimeDivisor (d : ℕ) (V : ValuationSubring E) : Prop where
  algebraMap_mem : ∀ a : F, algebraMap F E a ∈ V
  ne_top : V ≠ ⊤
  exists_residues : ∃ (n : ℕ) (w : Fin n → E), n + 1 = d ∧
    ∀ p : MvPolynomial (Fin n) F, p ≠ 0 → V.valuation (aeval w p) = 1

variable {F E} {d : ℕ}

/-- The **Jacobian determinant** of the functions `u` with respect to the coordinates `x`. In terms
of differential forms, `du₀ ∧ … ∧ du_{d-1}` is its product with `dx₀ ∧ … ∧ dx_{d-1}`. -/
def Coordinates.jacobian (c : Coordinates F E d) (u : Fin d → E) : E :=
  (Matrix.of fun i j ↦ c.partialDeriv i (u j)).det

/-- Let `g` be an element of `E`. The rational `m`-canonical form `g (dx₀ ∧ … ∧ dx_{d-1})^m` is
**regular**, that is, it has no poles along any prime divisor: for every `V` it can be written as
`h (du₀ ∧ … ∧ du_{d-1})^m` with elements `h` and `u` of `V`. The regular forms are the global
sections of the `m`-th power of the canonical line bundle of a smooth projective variety with the
function field `E`. -/
def Coordinates.IsRegular (c : Coordinates F E d) (m : ℕ) (g : E) : Prop :=
  ∀ V : ValuationSubring E, IsPrimeDivisor F d V →
    ∃ h ∈ V, ∃ u : Fin d → E, (∀ j, u j ∈ V) ∧ g = h * c.jacobian u ^ m

/-- The field that is generated over `F` by the quotients of regular `m`-canonical forms. It is the
function field of the image of the `m`-canonical map. -/
def Coordinates.formField (c : Coordinates F E d) (m : ℕ) : IntermediateField F E :=
  IntermediateField.adjoin F {f | ∃ g g', c.IsRegular m g ∧ c.IsRegular m g' ∧ g' ≠ 0 ∧ f = g / g'}

variable (F E) in
/-- The extension `E` of `F` is the function field of a variety of **general type** over `F`: it is
finitely generated, and for some `m ≥ 1` it is generated over `F` by the quotients of regular
`m`-canonical forms. The last condition says that the `m`-canonical map is birational onto its
image. It does not depend on the coordinates. By `P0096.generalType_iff_algebraic` it is enough that
the `m`-canonical map is generically finite onto its image for some `m ≥ 1`. If `F` is not
algebraically closed, this means that the components of the variety over the algebraic closure of `F` are of
general type. Finite extensions are of general type; they belong to points. -/
def GeneralType : Prop :=
  (⊤ : IntermediateField F E).FG ∧ ∃ (d : ℕ) (c : Coordinates F E d) (m : ℕ),
    0 < m ∧ c.formField m = ⊤

end GeneralType

/-! ### Four theorems of algebraic geometry -/

/-- **Additivity of the Kodaira dimension** over a base of general type. Let `f` be a dominant
rational map to a variety of general type whose generic fibre is of general type. Then the source of
`f` is of general type. Here `E` is the function field of the base and `E'` that of the source, so
that the generic fibre has the function field `E'` over `E`. (E. Viehweg, *Die Additivität der
Kodaira Dimension für projektive Faserräume über Varietäten des allgemeinen Typs*, J. Reine Angew.
Math. 330 (1982), 132–142, Satz III.) -/
def Additivity : Prop :=
  ∀ (k E E' : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Field E'] [Algebra k E]
    [Algebra E E'] [Algebra k E'] [IsScalarTower k E E'],
    GeneralType k E → GeneralType E E' → GeneralType k E'

/-- The **geometric Lang conjecture**. Let `X` be a variety of general type over an algebraically
closed field `k` of characteristic zero. Then `X` has a nonempty open subset `U` such that all
closed subvarieties of `X` that meet `U` are of general type. Here `X` is a closed subvariety of an
affine space. It is given by its generic point `a`, and `U` is given by the inequality `q ≠ 0`. A
closed subvariety of `X` that meets `U` is given by its generic point `a'`: this is a tuple in some
extension field that satisfies all polynomial equations over `k` that are true of `a`, and
`q(a') ≠ 0`. The function fields are `k(a)` and `k(a')`. -/
def GeometricLang : Prop :=
  ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] (m : ℕ)
    (a : Fin m → E), GeneralType k (IntermediateField.adjoin k (Set.range a)) →
    ∃ q : MvPolynomial (Fin m) k, aeval a q ≠ 0 ∧
      ∀ (E' : Type) [Field E'] [Algebra k E'] (a' : Fin m → E'),
        (∀ p : MvPolynomial (Fin m) k, aeval a p = 0 → aeval a' p = 0) → aeval a' q ≠ 0 →
          GeneralType k (IntermediateField.adjoin k (Set.range a'))

/-- A **uniform bound for pluricanonical maps**: for every `d` there is an `m ≥ 1` such that for all
varieties of general type of dimension `d` over algebraically closed fields of characteristic zero
the `m`-canonical map is generically finite onto its image. In fact the `m`-canonical maps are
birational onto their images for all sufficiently large `m`, with a bound that depends only on `d`.
(C. D. Hacon and J. McKernan, *Boundedness of pluricanonical maps of varieties of general type*,
Invent. Math. 166 (2006), 1–25, Theorem 1.1; S. Takayama, *Pluricanonical systems on algebraic
varieties of general type*, Invent. Math. 165 (2006), 551–587; H. Tsuji, *Pluricanonical systems of
projective varieties of general type II*, Osaka J. Math. 44 (2007), 723–764.) -/
def UniformPluricanonicalMaps : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E]
    [Algebra k E] (c : Coordinates k E d), GeneralType k E → Algebra.IsAlgebraic (c.formField m) E

/-- The **fibered power theorem** of D. Abramovich. Let `X → B` be a family of varieties of general
type over an algebraically closed field `k` of characteristic zero. Then for some `m ≥ 2` there is a
dominant rational map from the `m`-th fibered power of `X` over `B` to a variety `W` of general type
over `k` such that on a general fibre a point `(p₀, …, p_{m-1})` is determined by its image in `W`
together with any one of its coordinates.

Here `F` is the function field of `B`, and `E` is the function field of the generic fibre of `X`
over `F`. The function field `L` of the fibered power is generated by the images of `m` embeddings
`σ i` of `E` over `F`, one for each coordinate, and these images are linearly disjoint over `F`, one
after the other. If the generic fibre is not geometrically irreducible, then there are no such
embeddings for `m ≥ 2`, and nothing is claimed. The variety `W` is given by its function field,
which is a subfield of `L`.

(D. Abramovich, *A high fibered power of a family of varieties of general type dominates a variety
of general type*, Invent. Math. 128 (1997), 481–494, Theorems 0.1 and 3.1: there `W` is the image of
the pointed birational moduli map, and two points of a general fibre with the same image are
conjugate under a birational automorphism of the variety that belongs to the fibre. Such an
automorphism fixes a general point only if it is the identity, because the group of all birational
automorphisms is finite. In the form that is used here this is Lemma 5.9 of [CFT], that is,
G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye, *A new stable field*,
arXiv:2612.31953v1.) -/
def FiberedPowers : Prop :=
  ∀ (k F E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field E] [Algebra k F]
    [Algebra F E], (⊤ : IntermediateField k F).FG → GeneralType F E →
    ∃ m : ℕ, 2 ≤ m ∧ ∀ (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
      (σ : Fin m → E →ₐ[F] L), ⨆ i, (σ i).fieldRange = ⊤ →
      (∀ i, (σ i).fieldRange.LinearDisjoint ↥(⨆ l : Fin m, ⨆ _ : l < i, (σ l).fieldRange)) →
      ∃ W : IntermediateField k L, GeneralType k W ∧ ∀ i l, ((σ i).fieldRange : Set L) ⊆
        IntermediateField.adjoin F ((W : Set L) ∪ (σ l).fieldRange)

end P0096
