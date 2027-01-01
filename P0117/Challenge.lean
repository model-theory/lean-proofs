module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Topology.KrullDimension

/-!
# Foliations on surfaces and strongly minimal vector fields

Let `v` be an algebraic vector field on a surface, and let `f` be a nonzero rational function. Then
`v` and `f v` have the same trajectories, wherever both are defined and not zero; only the speed is
different. One says that `v` and `f v` define the same *foliation*. This file is about a property
of vector fields that depends on the speed. A vector field `v` is *strongly minimal* if the set of
the solutions of the differential equation `x' = v(x)` in a differentially closed field is infinite,
and each of its definable subsets is finite or has a finite complement in it. For a surface this
means that, over every differential field, the coordinates of a solution have the transcendence
degree 0 or 2: either they are algebraic, or they satisfy no algebraic relations except those that
hold on the whole surface. Strong minimality is also the first step in the study of the algebraic
relations between several solutions.

R. Jaoui, *On the density of strongly minimal algebraic vector fields*, Ann. Sci. Éc. Norm. Supér.
(4) 59 (2026), 753–809, cited here as [J] with the numbers of arXiv:2301.06362v2, proves that a
generic system of `n` differential equations given by complex polynomials of degree at most `d` is
strongly minimal, for all `n, d ≥ 2` (Theorem A), and asks which foliations support a strongly
minimal vector field. In dimension two, the only known obstruction was a nonconstant rational
function that is constant on the trajectories, a *rational first integral*. Foliations with such a
function are called algebraically integrable. Question 1.5.3 of [J] is:

*Is it true that every non algebraically-integrable foliation on a projective surface supports (on a
Zariski-open set) a strongly minimal algebraic vector field?*

The answer was known to be yes for generic foliations in the sense of S. C. Coutinho and J. V.
Pereira, and for the foliations of the equation `y'' y = y'` of B. Poizat and of related equations
([J], Section 1.5). It can also be derived from [J], Theorem C and Remark 4.4.2, for every foliation
with a singular point that does not lie on an invariant algebraic curve. That theorem does not
apply, for example, to the foliations of the plane that are given by `x ∂/∂x + μ y ∂/∂y` with an
irrational number `μ`, because all their singular points lie on invariant lines.

**The answer is yes.**

* `P0117.exists_isGeneratedBy_complex`: the answer to the question. The surface does not have to be
  projective.
* `P0117.exists_isGeneratedBy`: the same for every algebraically closed field of characteristic zero
  in the place of `ℂ`.
* `P0117.not_isStronglyMinimalVectorField`: the converse. A foliation that is algebraically
  integrable does not support a strongly minimal vector field on any nonempty affine open set.

The vector field in the proof vanishes along a curve outside of `U`. Such vector fields are studied
by their *generic type*, the type over the base field of a solution that does not lie on any curve
over this field. Strong minimality implies that this type is *minimal*: it is not algebraic, but all
its forking extensions are. [J], Section 1.5, also asks which foliations are defined by a rational
vector field with a minimal generic type.

* `P0117.genericTypeIsMinimal_of_vanishesAlongCurve`: a criterion. Let `D` be a rational vector
  field on a surface without nonconstant rational first integrals that vanishes along a curve. Its
  generic type is minimal if the eigenvalue of its linear part transversal to the curve is not
  constant.
* `P0117.exists_vanishesAlongCurve`: every foliation on a surface that is not algebraically
  integrable is defined by a vector field to which the criterion applies.
* `P0117.exists_genericTypeIsMinimal_iff`: a foliation on a surface is defined by a rational vector
  field with a minimal generic type if and only if it is not algebraically integrable.

Three theorems are checks of the definitions.

* `P0117.exists_not_isAlgebraicallyIntegrable`: there are foliations as in the first theorem.
* `P0117.exists_isDifferentiallyClosedField`: there are differentially closed fields as in the
  definition of strongly minimal vector fields, so this definition is not empty.
* `P0117.exists_genericSolution`: every rational vector field has generic solutions, so the
  definition of a minimal generic type is not empty either.

## Conventions

* The surfaces are schemes. `X.Over (Spec (.of k))` says that `X` is a scheme over the field `k`,
  that is, that a morphism from `X` to the spectrum of `k` is given, which is written
  `X ↘ Spec (.of k)`. `LocallyOfFiniteType (X ↘ Spec (.of k))` says that the rings of the functions
  on the affine open subsets of `X` are finitely generated algebras over `k`. `IsIntegral X` says
  that `X` is irreducible and reduced, and `topologicalKrullDim X = 2` that its dimension is two. So
  `X` can be any irreducible algebraic surface over `k`, projective or not, and it may have singular
  points.
* `∃ (U : X.Opens) (_ : Nonempty U) (D : …), …` says that there are a nonempty Zariski-open subset
  `U` of `X` and a vector field `D` on `U` such that …. `IsAffineOpen U` says that `U` is affine.
  `Γ(X, U)` is the ring of the regular functions on `U`, and `X.functionField` is the field of the
  rational functions on `X`. `X.germToFunctionField U f` is the function `f` on `U`, regarded as a
  rational function on `X`.
* `Derivation k A A` consists of the derivations of the algebra `A` over `k`, that is, of the linear
  maps `D : A → A` over `k` with `D (f g) = f D(g) + g D(f)`. A vector field on an affine variety is
  a derivation of the ring of its functions, and a rational vector field on `X` is a derivation of
  the field of rational functions. `h • D` is the multiple of `D` by the function `h`.
* `Algebra.Smooth k Γ(X, U)` says that `U` is smooth over `k`. `IsUnit (D f)` says that the function
  `D f` has an inverse, that is, that it has no zeros on `U`.
* `Fin n` is the set `{0, …, n - 1}`, so `Fin n → 𝕌` is the set of the `n`-tuples of elements of
  `𝕌`, and `g : Fin n → A` is an `n`-tuple of functions. `A →ₐ[k] 𝕌` consists of the homomorphisms
  of algebras over `k`. `Algebra.adjoin k (Set.range g) = ⊤` says that the functions `g` generate
  the algebra `A` over `k`.
* `MvPolynomial (Fin n) 𝕌` consists of the polynomials in `n` variables with coefficients in `𝕌`,
  `p.degreeOf i` is the degree of `p` in the `i`-th variable, `Fin.last n` is the last one of the
  variables with the numbers `0, …, n`, and `p.eval b` is the value of `p` at the tuple `b`.
  `δ^[i] b` is the `i`-th derivative `δ (δ (… b))`.
* `(Set.univ : Set 𝕌).Definable L Y` says that the set `Y` of tuples is definable in the structure
  `𝕌` by a first-order formula of the language `L` with parameters from `𝕌`, and `B.Definable L Y`
  that it is definable with parameters from the set `B`.
* A formula `φ : L.Formula (Fin n ⊕ Fin r)` has two tuples of variables, `x` with `n` entries and
  `y` with `r` entries. `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true. A formula with
  parameters from a set `C` has in the place of `y` one variable for each element of `C`.
  `M ↪ₑ[L] N` consists of the elementary embeddings of `M` in `N`. If `e` is one of them, `N` is
  regarded as an elementary extension of `M`, in which `e '' C` is the image of the set `C` and
  `e ∘ b` that of the tuple `b`.
* A curve on `X` is given by its generic point `γ`. Then `X.presheaf.stalk γ` is the local ring of
  the curve, that is, the ring of the rational functions on `X` that are regular at some point of
  the curve. It is a subring of `X.functionField`; the inclusion is called `algebraMap`. The residue
  field `X.residueField γ` is the field of the rational functions on the curve, and `X.residue γ f`
  is the residue class of `f`, that is, the restriction of `f` to the curve.
* `Submodule F V` consists of the subspaces of the vector space `V` over the field `F`, and
  `Module.finrank F W` is the dimension of `W`. `Set.range (algebraMap k F)` is the image of `k` in
  `F`, that is, the set of the constant functions if `F` is the field of rational functions.
* The letters in `Type u`, `Scheme.{u}` and `.{v}` are parameters of Lean for the size of the fields
  and the schemes. They are arbitrary. In the theorems, `k` belongs to `Type u`, and the fields `𝕌`
  in the definition of strongly minimal vector fields belong to `Type v`. If `v` is at least `u`,
  for example for `k = ℂ` and every `v`, then there are such fields `𝕌` by
  `exists_isDifferentiallyClosedField`. If `v` is smaller, there may be none, and then the condition
  says nothing. `max u v` is the larger one of `u` and `v`. In the theorems on generic types, the
  fields `𝕌` belong to `Type u`, like `k`, and by `exists_genericSolution` there are always generic
  solutions in such fields.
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

/-! ### The theorems -/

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
        IsStronglyMinimalVectorField.{v} D := by
  sorry

/-- **The same for other fields.** In the first theorem, every algebraically closed field `k` of
characteristic zero can take the place of `ℂ`. -/
theorem exists_isGeneratedBy {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (ℱ : FoliationByCurves k X) (hℱ : ¬ ℱ.IsAlgebraicallyIntegrable) :
    ∃ (U : X.Opens) (_ : Nonempty U) (D : Derivation k Γ(X, U) Γ(X, U)),
      IsAffineOpen U ∧ Algebra.Smooth k Γ(X, U) ∧ ℱ.IsGeneratedBy U D ∧ (∃ f, IsUnit (D f)) ∧
        IsStronglyMinimalVectorField.{v} D := by
  sorry

/-- **The converse.** Let `ℱ` be a one-dimensional foliation on a surface over `k` that is
algebraically integrable. Then no vector field on a nonempty affine open set that is tangent to `ℱ`
is strongly minimal. In particular, `ℱ` does not support a strongly minimal vector field. -/
theorem not_isStronglyMinimalVectorField {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (ℱ : FoliationByCurves k X) (hℱ : ℱ.IsAlgebraicallyIntegrable) (U : X.Opens) [Nonempty U]
    (hU : IsAffineOpen U) (D : Derivation k Γ(X, U) Γ(X, U)) (hD : ℱ.IsTangent U D) :
    ¬ IsStronglyMinimalVectorField.{max u v} D := by
  sorry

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
    (hlk : l ∉ Set.range (algebraMap k (X.residueField γ))) : GenericTypeIsMinimal.{u} D := by
  sorry

/-- **The criterion applies to every foliation without first integrals.** Every one-dimensional
foliation on a surface over `k` that is not algebraically integrable is defined by a rational vector
field `D` as in the criterion: `D` vanishes along a curve, and its transversal eigenvalue along this
curve is not constant. -/
theorem exists_vanishesAlongCurve {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (ℱ : FoliationByCurves k X) (hℱ : ¬ ℱ.IsAlgebraicallyIntegrable) :
    ∃ D ∈ ℱ.rational, ∃ (γ : X) (l : X.residueField γ), VanishesAlongCurve D γ ∧
      IsTransversalEigenvalueAlong D γ l ∧ l ∉ Set.range (algebraMap k (X.residueField γ)) := by
  sorry

/-- **Which foliations are defined by vector fields with a minimal generic type.** A one-dimensional
foliation on a surface over `k` is defined by a rational vector field `D ≠ 0` with a minimal generic
type if and only if it is not algebraically integrable. -/
theorem exists_genericTypeIsMinimal_iff {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (ℱ : FoliationByCurves k X) :
    (∃ D ∈ ℱ.rational, D ≠ 0 ∧ GenericTypeIsMinimal.{u} D) ↔ ¬ ℱ.IsAlgebraicallyIntegrable := by
  sorry

/-- **The hypotheses can be satisfied.** There is a one-dimensional foliation on a complex algebraic
surface that is not algebraically integrable. In the proof the surface is the affine plane, and the
foliation is given by the vector field `x ∂/∂x + √2 y ∂/∂y`. -/
theorem exists_not_isAlgebraicallyIntegrable :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of ℂ))) (_ : IsIntegral X),
      LocallyOfFiniteType (X ↘ Spec (.of ℂ)) ∧ topologicalKrullDim X = 2 ∧
        ∃ ℱ : FoliationByCurves ℂ X, ¬ ℱ.IsAlgebraicallyIntegrable := by
  sorry

/-- **There are enough differentially closed fields.** Every field `k` of characteristic zero is
contained in the field of constants of some differentially closed field `𝕌`. So the definition of
strongly minimal vector fields is not empty. (If `k` belongs to `Type u`, then there is such a field
`𝕌` in `Type (max u v)`, for every `v`.) -/
theorem exists_isDifferentiallyClosedField (k : Type u) [Field k] [CharZero k] :
    ∃ (𝕌 : Type (max u v)) (_ : Field 𝕌) (_ : Algebra k 𝕌) (δ : Derivation k 𝕌 𝕌),
      IsDifferentiallyClosedField δ := by
  sorry

/-- **There are generic solutions.** Let `F` be the field of the rational functions on a variety
over a field `k` of characteristic zero. Every rational vector field `D` has a generic solution in
some differentially closed field whose field of constants contains `k`. So the definition of a
minimal generic type is not empty. -/
theorem exists_genericSolution {k : Type v} {F : Type u} [Field k] [Field F] [CharZero F]
    [Algebra k F] (D : Derivation k F F) :
    ∃ (𝕌 : Type u) (_ : Field 𝕌) (_ : Algebra k 𝕌) (δ : Derivation k 𝕌 𝕌) (a : F →ₐ[k] 𝕌),
      IsDifferentiallyClosedField δ ∧ ∀ f, δ (a f) = a (D f) := by
  sorry

end P0117
