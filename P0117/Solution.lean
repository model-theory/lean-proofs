module

public import Formalized.P0117
public import Formalized.P0117.ZeroCurve.Statement
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Topology.KrullDimension
import Formalized.P0117.Example
import Formalized.P0117.Scheme
import Formalized.P0117.ZeroCurve.Existence
import Formalized.P0117.ZeroCurve.FirstIntegral
import Formalized.P0117.ZeroCurve.GenericType
import Formalized.P0117.ZeroCurve.Language
import Formalized.P0117.ZeroCurve.Necessary
import Formalized.P0117.ZeroCurve.Scheme
import Formalized.P0117.ZeroCurve.StronglyMinimal
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Foliations on surfaces and strongly minimal vector fields

The theorems of `P0117.Challenge` with their proofs.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory FirstOrder

universe u v

namespace P0117

/-! ### Differentially closed fields -/

/-- Let `𝕌` be a field with a derivation `δ`. It is a **differentially closed field** of
characteristic zero if it satisfies the axioms of L. Blum: Let `p` be a differential polynomial of
order `n`, that is, a polynomial in `x, δ x, …, δⁿ x` in which the last variable occurs, and let
`q ≠ 0` be a differential polynomial of order less than `n`. Then some `b` in `𝕌` satisfies
`p(b) = 0` and `q(b) ≠ 0`. For `n = 0`, `q` is a nonzero element of `𝕌`, and the condition says that
`𝕌` is algebraically closed. (D. Marker, *Model theory of differential fields*, Section 1.) -/
def IsDifferentiallyClosedField {𝕌 : Type*} [Field 𝕌] (δ : 𝕌 → 𝕌) : Prop :=
  CharZero 𝕌 ∧ ∀ (n : ℕ) (p : MvPolynomial (Fin (n + 1)) 𝕌) (q : MvPolynomial (Fin n) 𝕌),
    0 < p.degreeOf (Fin.last n) → q ≠ 0 →
      ∃ b : 𝕌, p.eval (fun i : Fin (n + 1) => δ^[i] b) = 0 ∧ q.eval (fun i : Fin n => δ^[i] b) ≠ 0

/-- The symbols `0`, `1`, `+`, `-`, `·` and `δ` of the language of differential rings, with 0, 0, 2,
1, 2 and 1 arguments. -/
inductive DiffRingFunc : ℕ → Type
  | zero : DiffRingFunc 0
  | one : DiffRingFunc 0
  | add : DiffRingFunc 2
  | neg : DiffRingFunc 1
  | mul : DiffRingFunc 2
  | deriv : DiffRingFunc 1

/-- The first-order **language of differential rings**. It has no relation symbols. (D. Marker,
Section 1.) -/
abbrev diffRing : Language := ⟨DiffRingFunc, fun _ => Empty⟩

/-- A field `𝕌` with a function `δ` is a structure for this language, in which the symbols have
their usual meaning. In Lean `funMap` gives the meaning of the symbols, and `x 0` and `x 1` are the
entries of a tuple `x` of arguments. -/
@[instance_reducible]
def diffRingStructure {𝕌 : Type*} [Field 𝕌] (δ : 𝕌 → 𝕌) : diffRing.Structure 𝕌 where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .neg, x => -x 0
    | .mul, x => x 0 * x 1
    | .deriv, x => δ (x 0)

/-- The set `Y` of `n`-tuples is **definable** in the field `𝕌` with the derivation `δ`: it is
defined by a first-order formula of the language of differential rings with parameters from `𝕌`. -/
def IsDefinableSet {𝕌 : Type*} [Field 𝕌] (δ : 𝕌 → 𝕌) {n : ℕ} (Y : Set (Fin n → 𝕌)) : Prop :=
  letI := diffRingStructure δ
  (Set.univ : Set 𝕌).Definable diffRing Y

/-! ### Strongly minimal vector fields -/

/-- Let `A` be the ring of the functions on an affine variety `U` over `k`, let the derivation `D`
of `A` be a vector field on `U`, and let `𝕌` be a field with a derivation `δ` that is zero on `k`. A
point of `U` with coordinates in `𝕌` is a homomorphism `a : A → 𝕌`, which takes a function `f` to
its value `a f` at the point. The point is a **solution** of the differential equation `x' = D(x)`
if `δ (a f) = a (D f)` for all functions `f`. Here a point is written as the tuple of the values of
given functions `g`. If they generate `A`, they are the coordinates for an embedding of `U` in an
affine space. ([J], Section 2.1.) -/
def solutions {k A 𝕌 : Type*} [Field k] [CommRing A] [Algebra k A] [Field 𝕌] [Algebra k 𝕌]
    (D : Derivation k A A) (δ : Derivation k 𝕌 𝕌) {n : ℕ} (g : Fin n → A) : Set (Fin n → 𝕌) :=
  {p | ∃ a : A →ₐ[k] 𝕌, (∀ f, δ (a f) = a (D f)) ∧ p = a ∘ g}

/-- The vector field `D` on the affine variety with the ring of functions `A` is **strongly
minimal**: in every differentially closed field `𝕌` whose field of constants contains `k`, the set
of the solutions of `x' = D(x)` is infinite, and each of its definable subsets is finite or has a
finite complement in it. That the constants of `𝕌` contain `k` is expressed by the fact that `δ` is
a derivation of the algebra `𝕌` over `k`. In [J], Section 2.1, `𝕌` is one saturated differentially
closed field. Here `𝕌` is any differentially closed field with these constants, saturated or not;
every elementary extension of `𝕌` is again such a field. (`A` has to be finitely generated, as the
ring of functions on an affine variety is. Otherwise there are no coordinates `g`.) -/
def IsStronglyMinimalVectorField.{u₁, u₂, u₃} {k : Type u₂} {A : Type u₃} [Field k] [CommRing A]
    [Algebra k A] (D : Derivation k A A) : Prop :=
  ∀ (𝕌 : Type u₁) [Field 𝕌] [Algebra k 𝕌] (δ : Derivation k 𝕌 𝕌), IsDifferentiallyClosedField δ →
    ∀ (n : ℕ) (g : Fin n → A), Algebra.adjoin k (Set.range g) = ⊤ →
      (solutions D δ g).Infinite ∧
        ∀ Y ⊆ solutions D δ g, IsDefinableSet δ Y → Y.Finite ∨ (solutions D δ g \ Y).Finite

/-! ### Minimal types

The numbers of the definitions are those of E. Casanovas, *Stable and simple theories*, lecture
notes, version of 5 September 2007. -/

section Types

variable {L : Language.{0, 0}} {M : Type u} [L.Structure M] {n r : ℕ}

variable (L) in
/-- The tuples `a` and `b` have the **same type** over the set `C`: they satisfy the same formulas
with parameters from `C`. -/
def SameTypeOver (C : Set M) (a b : Fin n → M) : Prop :=
  ∀ φ : L.Formula (Fin n ⊕ C),
    φ.Realize (Sum.elim a fun c => (c : M)) ↔ φ.Realize (Sum.elim b fun c => (c : M))

/-- The formula `φ(x; b)` **divides** over the set `C`: for some number `m` there is, in an
elementary extension of `M`, an infinite sequence `c₀, c₁, …` of tuples with the same type as `b`
over `C` such that no tuple satisfies `m` of the formulas `φ(x; cᵢ)`. (Definition 3.6.) -/
def Divides (φ : L.Formula (Fin n ⊕ Fin r)) (b : Fin r → M) (C : Set M) : Prop :=
  ∃ (N : Type u) (_ : L.Structure N) (e : M ↪ₑ[L] N) (m : ℕ) (c : ℕ → Fin r → N),
    (∀ i, SameTypeOver L (e '' C) (c i) (e ∘ b)) ∧
      ∀ s : Finset ℕ, s.card = m → ¬ ∃ a : Fin n → N, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: in an elementary extension of `M` it implies a
disjunction of finitely many formulas `ψ₁(x; d₁), …, ψₘ(x; dₘ)` each of which divides over `C`.
(Definition 4.3.) -/
def Forks (φ : L.Formula (Fin n ⊕ Fin r)) (b : Fin r → M) (C : Set M) : Prop :=
  ∃ (N : Type u) (_ : L.Structure N) (e : M ↪ₑ[L] N) (m : ℕ) (r' : Fin m → ℕ)
    (ψ : ∀ l, L.Formula (Fin n ⊕ Fin (r' l))) (d : ∀ l, Fin (r' l) → N),
    (∀ l, Divides (ψ l) (d l) (e '' C)) ∧
      ∀ a : Fin n → N, φ.Realize (Sum.elim a (e ∘ b)) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L) in
/-- The type of the tuple `a` over the set `B` **forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that forks over `C`. (Definition 4.3 and
Remark 4.4 (3).) -/
def TypeForks (a : Fin n → M) (B C : Set M) : Prop :=
  ∃ (r : ℕ) (φ : L.Formula (Fin n ⊕ Fin r)) (b : Fin r → M),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ Forks φ b C

variable (L) in
/-- The type of the tuple `a` over the set `B` is **algebraic**: `a` belongs to a finite set that is
definable with parameters from `B`. -/
def TypeIsAlgebraic (a : Fin n → M) (B : Set M) : Prop :=
  ∃ S : Set (Fin n → M), B.Definable L S ∧ S.Finite ∧ a ∈ S

end Types

/-- Let `F` be the field of the rational functions on a variety over `k`, and let the derivation `D`
of `F` be a rational vector field. A **generic solution** of `x' = D(x)` in a field `𝕌` with a
derivation `δ` that is zero on `k` is a solution that does not lie on any proper closed subvariety
over `k`. In other words, it is a homomorphism `a : F → 𝕌`, which takes a rational function `f` to
its value `a f` at the point, with `δ (a f) = a (D f)` for all `f`. If rational functions `g`
generate the field `F`, then they are coordinates on a nonempty open set, and the point is written
as the tuple of their values. The type of this tuple over `k` is the **generic type** of `D`. All
generic solutions have the same type over `k`. ([J], Section 2.1.)

The generic type of `D` is **minimal**: it is not algebraic, but all its forking extensions are. In
other words, for every generic solution in a differentially closed field `𝕌` whose field of
constants contains `k` the following holds. Its type over `k` is not algebraic, and if its type over
a set `B` that contains `k` forks over `k`, then it is algebraic. -/
def GenericTypeIsMinimal.{u₁, u₂, u₃} {k : Type u₂} {F : Type u₃} [Field k] [Field F] [Algebra k F]
    (D : Derivation k F F) : Prop :=
  ∀ (𝕌 : Type u₁) [Field 𝕌] [Algebra k 𝕌] (δ : Derivation k 𝕌 𝕌), IsDifferentiallyClosedField δ →
    ∀ (n : ℕ) (g : Fin n → F), IntermediateField.adjoin k (Set.range g) = ⊤ →
      ∀ a : F →ₐ[k] 𝕌, (∀ f, δ (a f) = a (D f)) →
        letI := diffRingStructure δ
        ¬ TypeIsAlgebraic diffRing (a ∘ g) (Set.range (algebraMap k 𝕌)) ∧
          ∀ B : Set 𝕌, Set.range (algebraMap k 𝕌) ⊆ B →
            TypeForks diffRing (a ∘ g) B (Set.range (algebraMap k 𝕌)) →
              TypeIsAlgebraic diffRing (a ∘ g) B

/-! ### Foliations -/

section Foliations

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- Let `X` be a scheme over the field `k`. The ring of the functions on an open set `U` is an
algebra over `k`: the morphism from `X` to the spectrum of `k` takes the elements of `k`, which are
the functions on the spectrum, to functions on `U`, the constant functions. -/
noncomputable instance functionsAlgebra (U : X.Opens) : Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.toAlgebra

/-- The field of the rational functions on `X` is an algebra over `k` in the same way: an element of
`k` gives a constant function on `X`, and this is regarded as a rational function. -/
noncomputable instance rationalFunctionsAlgebra [IsIntegral X] : Algebra k X.functionField :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop ≫
    X.presheaf.germ ⊤ (genericPoint X) trivial).hom.toAlgebra

/-- The residue field at a point `γ` of `X` is an algebra over `k` in the same way: an element of
`k` gives a constant function on `X`, and this has a value at `γ`. If `γ` is the generic point of a
curve, the elements of `k` become the constant functions on the curve. -/
noncomputable instance residueFieldAlgebra (γ : X) : Algebra k (X.residueField γ) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop ≫
    X.evaluation ⊤ γ trivial).hom.toAlgebra

/-- A **one-dimensional foliation**, or foliation by curves, on the integral scheme `X` over `k`. It
is given by the rational vector fields that are tangent to it, which form a subspace of dimension
one of the space of all rational vector fields. In other words, it is given by a rational vector
field `v ≠ 0`, and for every rational function `f ≠ 0` the vector fields `v` and `f v` define the
same foliation.

On a smooth variety a foliation of rank one is usually defined as a saturated coherent subsheaf of
rank one of the tangent sheaf ([J], Definition 2.5.1; the condition on the Lie bracket there is
always satisfied in rank one). Such a sheaf is determined by its restriction to any nonempty open
set ([J], Fact 2.5.3), and therefore by a subspace as here. Every subspace of dimension one belongs
to a foliation, whose sections on `U` are the vector fields in `IsTangent`. -/
structure FoliationByCurves [IsIntegral X] where
  /-- The rational vector fields that are tangent to the foliation. -/
  rational : Submodule X.functionField (Derivation k X.functionField X.functionField)
  /-- They form a space of dimension one over the field of rational functions. -/
  finrank_rational : Module.finrank X.functionField rational = 1

end Foliations

namespace FoliationByCurves

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  (ℱ : FoliationByCurves k X)

/-- The foliation is **algebraically integrable**: it has a rational first integral that is not
constant, that is, a rational function `f`, not in `k`, with `D f = 0` for all rational vector
fields `D` that are tangent to the foliation. -/
def IsAlgebraicallyIntegrable : Prop :=
  ∃ f : X.functionField, (∀ D ∈ ℱ.rational, D f = 0) ∧ f ∉ Set.range (algebraMap k X.functionField)

/-- The vector field `D` on the nonempty affine open set `U` is **tangent** to the foliation: its
extension to a rational vector field on `X` is. -/
def IsTangent (U : X.Opens) [Nonempty U] (D : Derivation k Γ(X, U) Γ(X, U)) : Prop :=
  ∃ D' ∈ ℱ.rational, ∀ f : Γ(X, U),
    D' (X.germToFunctionField U f) = X.germToFunctionField U (D f)

/-- The foliation is **generated** on the nonempty affine open set `U` by the vector field `D`: the
vector fields on `U` that are tangent to the foliation are exactly the multiples `h D` of `D` by
regular functions `h` on `U`. In this case one says that the foliation *supports* the vector field
`D`. -/
def IsGeneratedBy (U : X.Opens) [Nonempty U] (D : Derivation k Γ(X, U) Γ(X, U)) : Prop :=
  ∀ E : Derivation k Γ(X, U) Γ(X, U), ℱ.IsTangent U E ↔ ∃ h : Γ(X, U), E = h • D

end FoliationByCurves

/-! ### Zeros along a curve -/

section Zeros

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]

/-- The rational vector field `D` **vanishes along the curve** with the generic point `γ`: it maps
the local ring of the curve into the maximal ideal of this ring. -/
def VanishesAlongCurve (D : Derivation k X.functionField X.functionField) (γ : X) : Prop :=
  ∀ f : X.presheaf.stalk γ, ∃ h ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk γ),
    D (algebraMap _ X.functionField f) = algebraMap _ X.functionField h

/-- Let `D` vanish along the curve with the generic point `γ`. The rational function `l` on this
curve is the **transversal eigenvalue** of `D` along the curve: `l` is the restriction of the
function `u = D(t) / t` to the curve, where `t ≠ 0` generates the maximal ideal of the local ring of
the curve. If `X` is smooth, there is such a function `t` for every curve, and `l` does not depend
on it. Conversely, if there is such a `t` for a point `γ` of a surface, then `γ` is the generic
point of a curve. The name comes from the linear part of `D` at a general point of the curve. This
is an endomorphism of the tangent space that is zero on the tangent line of the curve and acts on
the quotient as the multiplication by the value of `l`. -/
def IsTransversalEigenvalueAlong (D : Derivation k X.functionField X.functionField) (γ : X)
    (l : X.residueField γ) : Prop :=
  ∃ t u : X.presheaf.stalk γ, t ≠ 0 ∧
    IsLocalRing.maximalIdeal (X.presheaf.stalk γ) = Ideal.span {t} ∧
      D (algebraMap _ X.functionField t) = algebraMap _ X.functionField (t * u) ∧
        l = X.residue γ u

end Zeros

/-! ### The language of the library

The library has another language of differential rings, which contains the language of rings of
Mathlib. The two languages have the same symbols. -/

/-- The symbols of `diffRing` as symbols of the language of the library. -/
def toLibrary : diffRing →ᴸ Language.diffLang where
  onFunction
    | _, .zero => .inl .zero
    | _, .one => .inl .one
    | _, .add => .inl .add
    | _, .neg => .inl .neg
    | _, .mul => .inl .mul
    | _, .deriv => .inr .deriv
  onRelation _ r := r.elim

/-- The symbols of the language of the library as symbols of `diffRing`. -/
def ofLibrary : Language.diffLang →ᴸ diffRing where
  onFunction
    | _, .inl .zero => .zero
    | _, .inl .one => .one
    | _, .inl .add => .add
    | _, .inl .neg => .neg
    | _, .inl .mul => .mul
    | _, .inr .deriv => .deriv
  onRelation
    | _, .inl r => r.elim
    | _, .inr r => r.elim

theorem ofLibrary_toLibrary {n : ℕ} (f : diffRing.Functions n) :
    ofLibrary.onFunction (toLibrary.onFunction f) = f := by
  cases f <;> rfl

theorem toLibrary_ofLibrary {n : ℕ} (f : Language.diffLang.Functions n) :
    toLibrary.onFunction (ofLibrary.onFunction f) = f := by
  rcases f with f | f <;> cases f <;> rfl

section Field

variable {𝕌 : Type*} [Field 𝕌] (δ : Derivation ℤ 𝕌 𝕌)

theorem isExpansionOn_toLibrary :
    letI := diffRingStructure δ
    letI := Language.diffStructure δ
    toLibrary.IsExpansionOn 𝕌 := by
  let _ := diffRingStructure δ
  let _ := Language.diffStructure δ
  exact
    { map_onFunction := fun f x => by cases f <;> rfl
      map_onRelation := fun r => r.elim }

theorem isExpansionOn_ofLibrary :
    letI := diffRingStructure δ
    letI := Language.diffStructure δ
    ofLibrary.IsExpansionOn 𝕌 := by
  let _ := diffRingStructure δ
  let _ := Language.diffStructure δ
  exact
    { map_onFunction := fun f x => by rcases f with f | f <;> cases f <;> rfl
      map_onRelation := fun r => by rcases r with r | r <;> exact r.elim }

/-- Definable sets in the two languages are the same. -/
theorem definable_iff {n : ℕ} (B : Set 𝕌) (Y : Set (Fin n → 𝕌)) :
    (letI := diffRingStructure δ; B.Definable diffRing Y) ↔
      (letI := Language.diffStructure δ; B.Definable Language.diffLang Y) := by
  let _ := diffRingStructure δ
  let _ := Language.diffStructure δ
  have _ := isExpansionOn_toLibrary δ
  have _ := isExpansionOn_ofLibrary δ
  exact ⟨fun h => h.map_expansion toLibrary, fun h => h.map_expansion ofLibrary⟩

/-- Algebraic types in the two languages are the same. -/
theorem typeIsAlgebraic_iff {n : ℕ} (a : Fin n → 𝕌) (B : Set 𝕌) :
    (letI := diffRingStructure δ; TypeIsAlgebraic diffRing a B) ↔
      (letI := Language.diffStructure δ; IsAlgebraicOver Language.diffLang B a) :=
  exists_congr fun S => and_congr (definable_iff δ B S) Iff.rfl

/-- Forking in the two languages is the same. -/
theorem typeForks_iff {𝕌 : Type u} [Field 𝕌] (δ : Derivation ℤ 𝕌 𝕌) {n : ℕ} (a : Fin n → 𝕌)
    (B C : Set 𝕌) :
    (letI := diffRingStructure δ; TypeForks diffRing a B C) ↔
      (letI := Language.diffStructure δ; Language.diffLang.TypeForks a B C) := by
  let _ := diffRingStructure δ
  let _ := Language.diffStructure δ
  have _ := isExpansionOn_toLibrary δ
  have _ := isExpansionOn_ofLibrary δ
  have h : TypeForks diffRing a B C ↔ diffRing.TypeForks a B C := Iff.rfl
  rw [h]
  exact ⟨typeForks_of_lhom toLibrary ofLibrary ofLibrary_toLibrary fun r => r.elim,
    typeForks_of_lhom ofLibrary toLibrary toLibrary_ofLibrary
      fun r => by rcases r with r | r <;> exact r.elim⟩

end Field

/-! ### The notions of the library -/

theorem isDifferentiallyClosedField_iff {k 𝕌 : Type*} [CommRing k] [Field 𝕌] [Algebra k 𝕌]
    (δ : Derivation k 𝕌 𝕌) :
    IsDifferentiallyClosedField δ ↔ IsDifferentiallyClosed (δ.restrictScalars ℤ) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.charZero, h.exists_root⟩⟩

/-- The notion of a strongly minimal vector field in the library is the same. -/
theorem isStronglyMinimalVectorField_iff.{u₁, u₂, u₃} {k : Type u₂} {A : Type u₃} [Field k]
    [CommRing A] [Algebra k A] {D : Derivation k A A} :
    IsStronglyMinimalVectorField.{u₁} D ↔ IsStronglyMinimal.{u₁} D := by
  refine forall_congr' fun 𝕌 => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun δ =>
    imp_congr (isDifferentiallyClosedField_iff δ) ?_
  refine forall_congr' fun n => forall_congr' fun g => forall_congr' fun _ =>
    and_congr Iff.rfl (forall_congr' fun Y => forall_congr' fun _ => ?_)
  exact imp_congr (definable_iff (δ.restrictScalars ℤ) _ Y) Iff.rfl

/-- The notion of a minimal generic type in the library is the same. -/
theorem genericTypeIsMinimal_iff.{u₁, u₂, u₃} {k : Type u₂} {F : Type u₃} [Field k] [Field F]
    [Algebra k F] {D : Derivation k F F} :
    GenericTypeIsMinimal.{u₁} D ↔ HasMinimalGenericType.{u₁} D := by
  refine forall_congr' fun 𝕌 => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun δ =>
    imp_congr (isDifferentiallyClosedField_iff δ) ?_
  refine forall_congr' fun n => forall_congr' fun g => forall_congr' fun _ =>
    forall_congr' fun a => forall_congr' fun _ => ?_
  refine and_congr (typeIsAlgebraic_iff (δ.restrictScalars ℤ) _ _).not
    (forall_congr' fun B => forall_congr' fun _ => ?_)
  exact imp_congr (typeForks_iff (δ.restrictScalars ℤ) _ _ _)
    (typeIsAlgebraic_iff (δ.restrictScalars ℤ) _ _)

/-! ### The algebra structures in the library -/

section Algebras

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

theorem functionsAlgebra_eq (U : X.Opens) : functionsAlgebra k X U = Scheme.algebraOfOver X k U :=
  congrArg (fun φ : CommRingCat.of k ⟶ Γ(X, U) => φ.hom.toAlgebra)
    (Scheme.baseRingToStructurePresheaf_app_eq_appLE k X U).symm

theorem rationalFunctionsAlgebra_eq [IsIntegral X] :
    rationalFunctionsAlgebra k X = Scheme.functionFieldBaseAlgebra k X := by
  refine Algebra.algebra_ext _ _ fun c => ?_
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_apply, Scheme.Modules.baseRingToGlobalSections_apply]
  rfl

theorem residueFieldAlgebra_eq (γ : X) :
    residueFieldAlgebra k X γ = Scheme.residueFieldBaseAlgebra k X γ := by
  rw [Scheme.residueFieldBaseAlgebra_eq_compHom]
  refine Algebra.algebra_ext _ _ fun c => ?_
  rw [Algebra.compHom_algebraMap_apply]
  rfl

end Algebras

/-! ### The theorems

Each theorem is first stated for arbitrary structures of algebras over `k` on the rings and fields
of functions. Then it is applied to the structures in the library and in the statement file. -/

section Statements

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]

/-- The one-dimensional space `W` of rational vector fields has a first integral that is not
constant. -/
def HasFirstIntegral (_ : Algebra k X.functionField)
    (W : Submodule X.functionField (Derivation k X.functionField X.functionField)) : Prop :=
  ∃ f : X.functionField, (∀ D ∈ W, D f = 0) ∧ f ∉ Set.range (algebraMap k X.functionField)

/-- The conclusion of the first theorems, for a one-dimensional space `W` of rational vector fields.
-/
def Conclusion (I : Algebra k X.functionField) (J : ∀ U : X.Opens, Algebra k Γ(X, U)) : Prop :=
  ∀ W : Submodule X.functionField (Derivation k X.functionField X.functionField),
    Module.finrank X.functionField W = 1 → ¬ HasFirstIntegral I W →
    ∃ (U : X.Opens) (_ : Nonempty U) (D : Derivation k Γ(X, U) Γ(X, U)),
      IsAffineOpen U ∧ Algebra.Smooth k Γ(X, U) ∧
        (∀ E : Derivation k Γ(X, U) Γ(X, U), (∃ D' ∈ W, ∀ f : Γ(X, U),
          D' (X.germToFunctionField U f) = X.germToFunctionField U (E f)) ↔
            ∃ h : Γ(X, U), E = h • D) ∧
        (∃ f, IsUnit (D f)) ∧ IsStronglyMinimalVectorField.{v} D

/-- The conclusion of the converse. -/
def ConverseConclusion (I : Algebra k X.functionField) (J : ∀ U : X.Opens, Algebra k Γ(X, U)) :
    Prop :=
  ∀ W : Submodule X.functionField (Derivation k X.functionField X.functionField),
    Module.finrank X.functionField W = 1 → HasFirstIntegral I W →
    ∀ (U : X.Opens) [Nonempty U], IsAffineOpen U → ∀ D : Derivation k Γ(X, U) Γ(X, U),
      (∃ D' ∈ W, ∀ f : Γ(X, U),
        D' (X.germToFunctionField U f) = X.germToFunctionField U (D f)) →
      ¬ IsStronglyMinimalVectorField.{max u v} D

/-- The conclusion of the criterion for the minimality of the generic type. -/
def CriterionConclusion (I : Algebra k X.functionField)
    (R : ∀ γ : X, Algebra k (X.residueField γ)) : Prop :=
  ∀ D : Derivation k X.functionField X.functionField,
    (∀ f, D f = 0 → f ∈ Set.range (algebraMap k X.functionField)) → ∀ γ : X,
    (∀ f : X.presheaf.stalk γ, ∃ h ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk γ),
      D (algebraMap _ X.functionField f) = algebraMap _ X.functionField h) →
    ∀ l : X.residueField γ,
    (∃ t u : X.presheaf.stalk γ, t ≠ 0 ∧
      IsLocalRing.maximalIdeal (X.presheaf.stalk γ) = Ideal.span {t} ∧
        D (algebraMap _ X.functionField t) = algebraMap _ X.functionField (t * u) ∧
          l = X.residue γ u) →
    l ∉ Set.range (algebraMap k (X.residueField γ)) → GenericTypeIsMinimal.{u} D

/-- The conclusion of the theorem that the criterion applies to every foliation without first
integrals. -/
def ZerosConclusion (I : Algebra k X.functionField)
    (R : ∀ γ : X, Algebra k (X.residueField γ)) : Prop :=
  ∀ W : Submodule X.functionField (Derivation k X.functionField X.functionField),
    Module.finrank X.functionField W = 1 → ¬ HasFirstIntegral I W →
    ∃ D ∈ W, ∃ (γ : X) (l : X.residueField γ),
      (∀ f : X.presheaf.stalk γ, ∃ h ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk γ),
        D (algebraMap _ X.functionField f) = algebraMap _ X.functionField h) ∧
      (∃ t u : X.presheaf.stalk γ, t ≠ 0 ∧
        IsLocalRing.maximalIdeal (X.presheaf.stalk γ) = Ideal.span {t} ∧
          D (algebraMap _ X.functionField t) = algebraMap _ X.functionField (t * u) ∧
            l = X.residue γ u) ∧
      l ∉ Set.range (algebraMap k (X.residueField γ))

/-- The conclusion of the theorem on foliations and minimal generic types. -/
def MinimalTypeConclusion (I : Algebra k X.functionField) : Prop :=
  ∀ W : Submodule X.functionField (Derivation k X.functionField X.functionField),
    Module.finrank X.functionField W = 1 →
      ((∃ D ∈ W, D ≠ 0 ∧ GenericTypeIsMinimal.{u} D) ↔ ¬ HasFirstIntegral I W)

end Statements

section Library

attribute [-instance] functionsAlgebra rationalFunctionsAlgebra residueFieldAlgebra
attribute [local instance] Scheme.algebraOfOver

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
  [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  (hX : topologicalKrullDim X = 2)
include hX

theorem conclusion_library :
    Conclusion.{u, v} (Scheme.functionFieldBaseAlgebra k X) (Scheme.algebraOfOver X k) := by
  intro W hW hint
  obtain ⟨U, hU, D, h1, h2, h3, h4, h5⟩ := exists_isGeneratedBy_isStronglyMinimal.{u, v} X hX
    { rational := W, finrank_rational := hW } hint
  refine ⟨U, hU, D, h1, h4, fun E => ?_, h5, isStronglyMinimalVectorField_iff.2 h3⟩
  refine (iff_of_eq (congrArg (E ∈ ·) h2)).trans (Submodule.mem_span_singleton.trans ?_)
  exact exists_congr fun h => eq_comm

theorem converseConclusion_library :
    ConverseConclusion.{u, v} (Scheme.functionFieldBaseAlgebra k X) (Scheme.algebraOfOver X k) := by
  intro W hW hint U _ hU D hD hmin
  exact Foliation.IsAlgebraicallyIntegrable.not_isStronglyMinimal.{u, v}
    (ℱ := { rational := W, finrank_rational := hW }) hX hint hU hD
      (isStronglyMinimalVectorField_iff.1 hmin)

theorem criterionConclusion_library :
    CriterionConclusion (Scheme.functionFieldBaseAlgebra k X)
      (Scheme.residueFieldBaseAlgebra k X) :=
  fun D hD γ hγ _ hl hlk => genericTypeIsMinimal_iff.2
    (hasMinimalGenericType_of_vanishesAlong X hX D hD γ hγ hl hlk)

theorem zerosConclusion_library :
    ZerosConclusion (Scheme.functionFieldBaseAlgebra k X) (Scheme.residueFieldBaseAlgebra k X) := by
  intro W hW hint
  obtain ⟨v, hv, -, hspan⟩ := exists_forall_eq_smul_of_finrank_eq_one hW
  obtain ⟨f, γ, l, -, -, h1, h2, h3⟩ := exists_isTransversalEigenvalue_notMem X hX v fun z hz => by
    by_contra hzk
    refine hint ⟨z, fun D hD => ?_, hzk⟩
    obtain ⟨c, rfl⟩ := hspan D hD
    exact mul_eq_zero_of_right c hz
  exact ⟨f • v, W.smul_mem f hv, γ, l, h1, h2, h3⟩

theorem minimalTypeConclusion_library :
    MinimalTypeConclusion (Scheme.functionFieldBaseAlgebra k X) := by
  intro W hW
  obtain ⟨v, hv, hv0, hspan⟩ := exists_forall_eq_smul_of_finrank_eq_one hW
  have key := exists_smul_hasMinimalGenericType_iff X hX v
  constructor
  · rintro ⟨D, hD, hD0, hmin⟩ ⟨f, hf, hfk⟩
    obtain ⟨c, rfl⟩ := hspan D hD
    exact hfk (key.1 ⟨c, fun hc => hD0 (by rw [hc, zero_smul]), genericTypeIsMinimal_iff.1 hmin⟩ f
      (hf v hv))
  · intro hint
    obtain ⟨f, hf, hmin⟩ := key.2 fun z hz => by
      by_contra hzk
      refine hint ⟨z, fun D hD => ?_, hzk⟩
      obtain ⟨c, rfl⟩ := hspan D hD
      exact mul_eq_zero_of_right c hz
    exact ⟨f • v, W.smul_mem f hv, smul_ne_zero hf hv0, genericTypeIsMinimal_iff.2 hmin⟩

end Library

/-- **The theorems for the structures of algebras in the statement file.** -/
theorem conclusion {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X = 2) :
    Conclusion.{u, v} (rationalFunctionsAlgebra k X) (functionsAlgebra k X) ∧
      ConverseConclusion.{u, v} (rationalFunctionsAlgebra k X) (functionsAlgebra k X) ∧
        CriterionConclusion (rationalFunctionsAlgebra k X) (residueFieldAlgebra k X) ∧
          ZerosConclusion (rationalFunctionsAlgebra k X) (residueFieldAlgebra k X) ∧
            MinimalTypeConclusion (rationalFunctionsAlgebra k X) := by
  rw [rationalFunctionsAlgebra_eq, funext (functionsAlgebra_eq k X),
    funext (residueFieldAlgebra_eq k X)]
  exact ⟨conclusion_library X hX, converseConclusion_library X hX, criterionConclusion_library X hX,
    zerosConclusion_library X hX, minimalTypeConclusion_library X hX⟩

/-- **The same for other fields.** In the first theorem, every algebraically closed field `k` of
characteristic zero can take the place of `ℂ`. -/
theorem exists_isGeneratedBy {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (ℱ : FoliationByCurves k X) (hℱ : ¬ ℱ.IsAlgebraicallyIntegrable) :
    ∃ (U : X.Opens) (_ : Nonempty U) (D : Derivation k Γ(X, U) Γ(X, U)),
      IsAffineOpen U ∧ Algebra.Smooth k Γ(X, U) ∧ ℱ.IsGeneratedBy U D ∧ (∃ f, IsUnit (D f)) ∧
        IsStronglyMinimalVectorField.{v} D :=
  (conclusion.{u, v} X hX).1 ℱ.rational ℱ.finrank_rational hℱ

/-- **The answer to Jaoui's question is yes.** Let `X` be an irreducible complex algebraic surface,
for example a projective one, and let `ℱ` be a one-dimensional foliation on `X` that is not
algebraically integrable. Then there are a nonempty Zariski-open set `U`, which is affine and
smooth, and a strongly minimal vector field `D` on `U` that generates `ℱ` on `U`. Moreover, `D` has
no zeros on `U`, because some function `D f` has no zeros. -/
theorem exists_isGeneratedBy_complex (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] (hX : topologicalKrullDim X = 2)
    (ℱ : FoliationByCurves ℂ X) (hℱ : ¬ ℱ.IsAlgebraicallyIntegrable) :
    ∃ (U : X.Opens) (_ : Nonempty U) (D : Derivation ℂ Γ(X, U) Γ(X, U)),
      IsAffineOpen U ∧ Algebra.Smooth ℂ Γ(X, U) ∧ ℱ.IsGeneratedBy U D ∧ (∃ f, IsUnit (D f)) ∧
        IsStronglyMinimalVectorField.{v} D :=
  exists_isGeneratedBy X hX ℱ hℱ

/-- **The converse.** Let `ℱ` be a one-dimensional foliation on a surface over `k` that is
algebraically integrable. Then no vector field on a nonempty affine open set that is tangent to `ℱ`
is strongly minimal. In particular, `ℱ` does not support a strongly minimal vector field. -/
theorem not_isStronglyMinimalVectorField {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (ℱ : FoliationByCurves k X) (hℱ : ℱ.IsAlgebraicallyIntegrable) (U : X.Opens) [Nonempty U]
    (hU : IsAffineOpen U) (D : Derivation k Γ(X, U) Γ(X, U)) (hD : ℱ.IsTangent U D) :
    ¬ IsStronglyMinimalVectorField.{max u v} D :=
  (conclusion.{u, v} X hX).2.1 ℱ.rational ℱ.finrank_rational hℱ U hU D hD

/-- **A criterion for the minimality of the generic type.** Let `X` be a surface over `k`, and let
`D` be a rational vector field on `X` without nonconstant rational first integrals. Suppose that `D`
vanishes along a curve, and that its transversal eigenvalue `l` along this curve is not constant.
Then the generic type of `D` is minimal. -/
theorem genericTypeIsMinimal_of_vanishesAlongCurve {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (D : Derivation k X.functionField X.functionField)
    (hD : ∀ f, D f = 0 → f ∈ Set.range (algebraMap k X.functionField)) (γ : X)
    (hγ : VanishesAlongCurve D γ) (l : X.residueField γ) (hl : IsTransversalEigenvalueAlong D γ l)
    (hlk : l ∉ Set.range (algebraMap k (X.residueField γ))) : GenericTypeIsMinimal.{u} D :=
  (conclusion.{u, u} X hX).2.2.1 D hD γ hγ l hl hlk

/-- **The criterion applies to every foliation without first integrals.** Every one-dimensional
foliation on a surface over `k` that is not algebraically integrable is defined by a rational vector
field `D` as in the criterion: `D` vanishes along a curve, and its transversal eigenvalue along this
curve is not constant. -/
theorem exists_vanishesAlongCurve {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (ℱ : FoliationByCurves k X) (hℱ : ¬ ℱ.IsAlgebraicallyIntegrable) :
    ∃ D ∈ ℱ.rational, ∃ (γ : X) (l : X.residueField γ), VanishesAlongCurve D γ ∧
      IsTransversalEigenvalueAlong D γ l ∧ l ∉ Set.range (algebraMap k (X.residueField γ)) :=
  (conclusion.{u, u} X hX).2.2.2.1 ℱ.rational ℱ.finrank_rational hℱ

/-- **Which foliations are defined by vector fields with a minimal generic type.** A one-dimensional
foliation on a surface over `k` is defined by a rational vector field `D ≠ 0` with a minimal generic
type if and only if it is not algebraically integrable. -/
theorem exists_genericTypeIsMinimal_iff {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (ℱ : FoliationByCurves k X) :
    (∃ D ∈ ℱ.rational, D ≠ 0 ∧ GenericTypeIsMinimal.{u} D) ↔ ¬ ℱ.IsAlgebraicallyIntegrable :=
  (conclusion.{u, u} X hX).2.2.2.2 ℱ.rational ℱ.finrank_rational

/-- There is a one-dimensional space of rational vector fields on `X` without a common nonconstant
first integral, for an arbitrary structure of an algebra on the field of rational functions. -/
def HasExample {X : Scheme.{0}} [IsIntegral X] (I : Algebra ℂ X.functionField) : Prop :=
  ∃ W : Submodule X.functionField (Derivation ℂ X.functionField X.functionField),
    Module.finrank X.functionField W = 1 ∧ ¬ HasFirstIntegral I W

/-- **The hypotheses can be satisfied.** There is a one-dimensional foliation on a complex algebraic
surface that is not algebraically integrable. In the proof the surface is the affine plane, and the
foliation is given by the vector field `x ∂/∂x + √2 y ∂/∂y`. -/
theorem exists_not_isAlgebraicallyIntegrable :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of ℂ))) (_ : IsIntegral X),
      LocallyOfFiniteType (X ↘ Spec (.of ℂ)) ∧ topologicalKrullDim X = 2 ∧
        ∃ ℱ : FoliationByCurves ℂ X, ¬ ℱ.IsAlgebraicallyIntegrable := by
  obtain ⟨X, h1, h2, h3, h4, ℱ, hℱ⟩ := exists_foliation_not_isAlgebraicallyIntegrable
  have h : HasExample (Scheme.functionFieldBaseAlgebra ℂ X) :=
    ⟨ℱ.rational, ℱ.finrank_rational, hℱ⟩
  rw [← rationalFunctionsAlgebra_eq] at h
  obtain ⟨W, hW, hint⟩ := h
  exact ⟨X, h1, h2, h3, h4, ⟨W, hW⟩, hint⟩

/-- **There are enough differentially closed fields.** Every field `k` of characteristic zero is
contained in the field of constants of some differentially closed field `𝕌`. So the definition of
strongly minimal vector fields is not empty. (If `k` belongs to `Type u`, then there is such a field
`𝕌` in `Type (max u v)`, for every `v`.) -/
theorem exists_isDifferentiallyClosedField (k : Type u) [Field k] [CharZero k] :
    ∃ (𝕌 : Type (max u v)) (_ : Field 𝕌) (_ : Algebra k 𝕌) (δ : Derivation k 𝕌 𝕌),
      IsDifferentiallyClosedField δ := by
  obtain ⟨𝕌, h1, h2, δ, hδ⟩ := exists_isDifferentiallyClosed.{u, v} k
  exact ⟨𝕌, h1, h2, δ, (isDifferentiallyClosedField_iff δ).2 hδ⟩

/-- **There are generic solutions.** Let `F` be the field of the rational functions on a variety
over a field `k` of characteristic zero. Every rational vector field `D` has a generic solution in
some differentially closed field whose field of constants contains `k`. So the definition of a
minimal generic type is not empty. -/
theorem exists_genericSolution {k : Type v} {F : Type u} [Field k] [Field F] [CharZero F]
    [Algebra k F] (D : Derivation k F F) :
    ∃ (𝕌 : Type u) (_ : Field 𝕌) (_ : Algebra k 𝕌) (δ : Derivation k 𝕌 𝕌) (a : F →ₐ[k] 𝕌),
      IsDifferentiallyClosedField δ ∧ ∀ f, δ (a f) = a (D f) := by
  obtain ⟨𝕌, h1, h2, δ, a, hδ, ha⟩ := exists_isSolution D
  exact ⟨𝕌, h1, h2, δ, a, (isDifferentiallyClosedField_iff δ).2 hδ, ha⟩

end P0117
