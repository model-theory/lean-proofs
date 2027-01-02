module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# A stable field that is not separably closed

Let `T` be a complete theory. A formula `φ(x; y)`, where `x` and `y` are tuples of variables, has
the *order property* in `T` if in some model of `T` there are tuples `a₀, a₁, a₂, …` and `b₀, b₁,
b₂, …` such that `φ(aᵢ; bⱼ)` is true if and only if `i < j`. The theory is *stable* if no formula
has this property. A field is called stable if its theory in the language of rings is.

**The question.** Is every infinite stable field separably closed? This is the stable fields
conjecture. It is recorded in J.-L. Duret, *Les corps faiblement algébriquement clos non
séparablement clos ont la propriété d'indépendance*, Lecture Notes in Math. 834 (1980), and it is
Conjecture 1.1(2) of Y. Halevi, A. Hasson and F. Jahnke, *A conjectural classification of strongly
dependent fields*, Bull. Symb. Log. 25 (2019), in the version arXiv:1805.03814v2. In characteristic
zero, separably closed means algebraically closed. In positive characteristic the conjecture is
true, by Theorem 1.1 of G. Conant, J. Freitag, C. Terry and J. Ye, *Progress on the stable fields
conjecture*, arXiv:2611.31356v2.

**The answer** is no: there is a stable field of characteristic zero with infinitely many quadratic
extensions. See G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye, *A new stable
field*, arXiv:2612.31953v1 (2026), Theorems 1.1 and 2.7, Corollary 4.8 and Remark 4.9.

The proof uses the four geometric results proved in Lean in P0096. See `README.md` for the
construction of the field.

The last three theorems test the definition of general type.

## Conventions

* `Language.ring` is the language of rings, `Ring.compatibleRingOfRing K` gives its symbols their
  usual meaning in the field `K`, and `Language.ring.completeTheory K` is the theory of `K`, that
  is, the set of all sentences that are true in `K`. `M ⊨ T` says that `M` is a model of `T`.
* `L.Formula (α ⊕ β)` consists of the formulas `φ(x; y)` of the language `L` whose variables are
  those of the tuple `x`, with the indices `α`, and those of the tuple `y`, with the indices `β`.
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true. `Fin n` is the set `{0, …, n - 1}`.
* `∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K), …` says that there is a countable
  field `K` of characteristic zero such that ….
* `IsSepClosed K` says that the field `K` is separably closed. `AlgebraicClosure K` is the algebraic
  closure of `K`, `IntermediateField K (AlgebraicClosure K)` is the set of the fields between `K`
  and its algebraic closure, `Module.finrank K E` is the degree of `E` over `K`, and `S.Infinite`
  says that the set `S` is infinite. `RatFunc F` is the field of the rational functions in one
  variable over `F`.
* `[Algebra F E]` says that the field `E` is an extension of the field `F`; the inclusion is called
  `algebraMap F E`. If there are three fields, then `[IsScalarTower k E E']` says that the three
  inclusions fit together. An `IntermediateField F E` is a field between `F` and `E`; the largest
  one, `E` itself, is written `⊤`. `K.FG` says that `K` is finitely generated as an extension field
  of `F`, `IntermediateField.adjoin F S` is the field `F(S)`, and `Algebra.IsAlgebraic K E` says
  that `E` is algebraic over `K`. `Set.range a` is the set of the entries of a tuple `a`.
* `Derivation F E E` consists of the derivations of `E` that are zero on `F`. `MvPolynomial (Fin n)
  F` consists of the polynomials in `n` variables over `F`, and `aeval w p` is the value of the
  polynomial `p` at the tuple `w`. `Matrix.of f` is the matrix with the entries `f i j`, and `det`
  is the determinant.
* `ValuationSubring E` consists of the valuation rings of `E`: a subring `V` belongs to it if it
  contains `x` or `x⁻¹` for every `x ≠ 0` in `E`. `V.valuation x = 1` says that `x` is a unit of
  `V`.
* All fields belong to the universe `Type` of Lean, which contains `ℂ`. The letters `u`, `v` and so
  on in the first part are parameters of Lean for the size of sets.
-/

@[expose] public section

/-! ### Stable theories -/

universe u v u₁ u₂ w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; y)` has the **order property** in `M`: there are tuples `a₀, a₁, a₂, …` and
`b₀, b₁, b₂, …` such that `φ(aᵢ; bⱼ)` is true if and only if `i < j`. (E. Casanovas, *Stable and
simple theories*, lecture notes, 2007, Definition 2.7.) -/
def Formula.HasOrderPropertyIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (a : ℕ → α → M) (b : ℕ → β → M), ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

namespace Theory

/-- The formula `φ(x; y)` has the order property in some model of `T`. -/
def HasOrderProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasOrderPropertyIn M

/-- The formula `φ(x; y)` is stable in `T`: it does not have the order property. (E. Casanovas,
Proposition 2.10. The definition there, 2.4, is by the number of types.) -/
def IsStableFormula (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop := ¬ T.HasOrderProperty φ

/-- The theory `T` is **stable**: all formulas `φ(x; y)` in finitely many variables are stable in
`T`. (E. Casanovas, Definition 2.21.) -/
def IsStable (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsStableFormula φ

end Theory

end FirstOrder.Language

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
image. It does not depend on the coordinates. It is enough that the `m`-canonical map is generically
finite onto its image for some `m ≥ 1`; this is `P0093.generalType_iff_isAlgebraic`. If `F` is not
algebraically closed, the condition means that the components of the variety over the algebraic
closure of `F` are of general type. Finite extensions are of general type; they belong to points. -/
def GeneralType : Prop :=
  (⊤ : IntermediateField F E).FG ∧ ∃ (d : ℕ) (c : Coordinates F E d) (m : ℕ),
    0 < m ∧ c.formField m = ⊤

end GeneralType

end P0096

/-! ### The theorems -/

namespace P0093

open FirstOrder P0096

/-- A countable stable field `K` of characteristic zero with infinitely many quadratic extensions
inside its algebraic closure. In particular, `K` is not separably closed. -/
theorem exists_stable_not_isSepClosed :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsStable ∧ ¬ IsSepClosed K ∧
        {E : IntermediateField K (AlgebraicClosure K) | Module.finrank K E = 2}.Infinite := by
  sorry

/-- **The answer to the question is no.** It is not true that every
infinite field whose theory in the language of rings is stable is separably closed. -/
theorem not_forall_stable_isSepClosed :
    ¬ ∀ (K : Type) [Field K] [Infinite K],
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsStable → IsSepClosed K := by
  sorry

/-- A test of the definition of general type. In this definition the `m`-canonical map is birational
onto its image for some `m ≥ 1`. It is enough that it is generically finite onto its image for some
`m ≥ 1`, that is, that the function field is algebraic over the field that is generated by the
quotients of regular `m`-canonical forms. -/
theorem generalType_iff_isAlgebraic {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] :
    GeneralType F E ↔ (⊤ : IntermediateField F E).FG ∧
      ∃ (d : ℕ) (c : Coordinates F E d) (m : ℕ), 0 < m ∧ Algebra.IsAlgebraic (c.formField m) E := by
  sorry

/-- A field generated by a point of `y² = x⁵ - 1` is of general type. This includes the case
of a closed point. -/
theorem generalType_of_sq_eq {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] {x y : E}
    (hxy : y ^ 2 = x ^ 5 - 1) (hE : IntermediateField.adjoin F {x, y} = ⊤) : GeneralType F E := by
  sorry

/-- A test of the definition of general type: the line is not of general type over any field of
characteristic zero. Its function field is the field of the rational functions in one variable. -/
theorem not_generalType_ratFunc (F : Type) [Field F] [CharZero F] :
    ¬ GeneralType F (RatFunc F) := by
  sorry

end P0093
