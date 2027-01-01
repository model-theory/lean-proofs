module

public import Formalized.Common.PregeometryRank
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import PaperLib.FieldTheory.IsRealClosed.Ultraproduct

/-!
# Generic functions: the definitions

We consider functions `f j` on compact intervals `I j = [a j, b j]` with rational end points,
together with all their derivatives (`GenericJets.JetData`). They are smooth on `(a j, b j]`. At the
left end point `a j` they are smooth, too, or they have an asymptotic expansion in powers of
`x - a j` with rational exponents that may be differentiated termwise
(`GenericJets.HasLeftExpansion`). The functions are extended to the field `ℝ*` of the hyperreal
numbers. A *point* is a pair `P = (j, z)` with `z ∈ I j`, for real or hyperreal `z`. Its
*coordinates* are the numbers

    crd 0 = z,  crd 1 = f j z,  crd 2 = (f j)' z,  crd 3 = (f j)'' z, …

For `z = a j` they are the number `a j` and the coefficients of the expansion, up to rational
factors. For a finite set `Y` of points and a number `h`, `jets _ (fun _ => h) Y` is the set of all
coordinates with numbers at most `h` of the points of `Y`. These are at most `(h + 1) * #Y` numbers.

The functions are *generic* (`GenericJets.JetData.IsGeneric`) if for every finite set `Y` of real
points and every `h` the transcendence degree of `jets _ (fun _ => h) Y` is at least `h * #Y`. So
one algebraic relation for every point is allowed. For example, the values of all derivatives of
`f j` at an algebraic number are algebraically independent, and a generic function satisfies no
algebraic differential equation. The main theorems say that countably many generic functions
generate, together with the field operations, an o-minimal structure on `ℝ`
(`GenericJets.isOMinimal_of_isGeneric`), and that this structure is polynomially bounded
(`GenericJets.isPolynomiallyBounded_of_isGeneric`).

This file contains the definitions that the proof uses.

* Transcendence degrees are ranks in the pregeometry of the relative algebraic closure
  (`GenericJets.acl`), for one fixed big field. All values are natural numbers.
* `GenericJets.IsJetClosed`, `GenericJets.hull`: closed sets, and the least closed set that
  contains a set.
* `GenericJets.IsMin`, `GenericJets.IsGood`: finite sets of points with the least possible rank.
* `GenericJets.System`, `GenericJets.JetData.Sol`: systems of polynomial equations for the
  coordinates of `n` points and a parameter `X`, and their solutions.
* `GenericJets.JetData.Compatible`: two embeddings of a field in `ℝ*` that cannot be distinguished
  by the order and the functions.
-/

@[expose] public section

open Set

noncomputable section

namespace GenericJets

/-! ## Points and closed sets in a pregeometry -/

section Geometry

variable {α Pt : Type*}

/-- The coordinates of the points of the finite set `Y`, for the point `P` those with the numbers
`0, …, o P`. -/
def jets (x : Pt → ℕ → α) (o : Pt → ℕ) (Y : Finset Pt) : Set α :=
  {a | ∃ P ∈ Y, ∃ i ≤ o P, a = x P i}

/-- A set `A` is closed if it is closed for the pregeometry, if it contains with the first
coordinate of a point all its coordinates, and if every nonempty finite set `Y` of points outside of
`A` has over `A` a rank greater than `h * #Y`. -/
structure IsJetClosed (c : ClosureOperator (Set α)) (x : Pt → ℕ → α) (A : Set α) : Prop where
  /-- `A` is closed for the pregeometry. -/
  closure_subset : c A ⊆ A
  /-- `A` contains all coordinates of its points. -/
  jet_mem : ∀ P, x P 0 ∈ A → ∀ i, x P i ∈ A
  /-- Points outside of `A` are generic over `A`, and a bit more. -/
  lt_rk : ∀ (Y : Finset Pt) (h : ℕ), Y.Nonempty → (∀ P ∈ Y, x P 0 ∉ A) →
    Y.card * h < c.rk A (jets x (fun _ => h) Y)

/-- The intersection of all closed sets that contain `A`. -/
def hull (c : ClosureOperator (Set α)) (x : Pt → ℕ → α) (A : Set α) : Set α :=
  ⋂₀ {B | IsJetClosed c x B ∧ A ⊆ B}

/-- Every finite set `Y` of points has at least the rank `h * #Y`. -/
def IsGenericGeometry (c : ClosureOperator (Set α)) (x : Pt → ℕ → α) : Prop :=
  ∀ (Y : Finset Pt) (h : ℕ), Y.card * h ≤ c.rk ∅ (jets x (fun _ => h) Y)

/-- The number `rk (jets h Y / C) - h * #Y` is the least possible among all finite sets `Y` of
points and all `h`. -/
def IsMin (c : ClosureOperator (Set α)) (x : Pt → ℕ → α) (C : Set α) (h : ℕ) (Y : Finset Pt) :
    Prop :=
  ∀ (h' : ℕ) (Y' : Finset Pt), c.rk C (jets x (fun _ => h) Y) + Y'.card * h' ≤
    c.rk C (jets x (fun _ => h') Y') + Y.card * h

/-- A finite set `Y` of points outside of `A` is good for `(A, e)` if the rank of `e` and the
coordinates of `Y` over `A` is at most `h * #Y + 1`. If `A` is closed and `e ∉ A`, then this is the
least possible value. -/
structure IsGood (c : ClosureOperator (Set α)) (x : Pt → ℕ → α) (A : Set α) (e : α) (h : ℕ)
    (Y : Finset Pt) : Prop where
  /-- The points are outside of `A`. -/
  notMem : ∀ P ∈ Y, x P 0 ∉ A
  /-- The rank is as small as possible. -/
  rk_le : c.rk A ({e} ∪ jets x (fun _ => h) Y) ≤ Y.card * h + 1

end Geometry

/-! ## The algebraic closure in a field -/

/-- The relative algebraic closure in a field `K` of characteristic zero: `acl K A` is the set of
all elements of `K` that are algebraic over the field generated by `A`. -/
def acl (K : Type*) [Field K] [CharZero K] : ClosureOperator (Set K) :=
  (AlgebraicIndependent.matroid ℚ K).toClosureOperator rfl

theorem acl_isPregeometry (K : Type*) [Field K] [CharZero K] : (acl K).IsPregeometry :=
  Matroid.isPregeometry_toClosureOperator _ _

theorem mem_acl_iff {K : Type*} [Field K] [CharZero K] {A : Set K} {x : K} :
    x ∈ acl K A ↔ IsAlgebraic (Algebra.adjoin ℚ A) x := by
  change x ∈ (AlgebraicIndependent.matroid ℚ K).closure A ↔ _
  rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]

/-! ## Functions and their coordinates -/

/-- **Expansions at the left end point.** Let `f 0, f 1, …` be functions on `[a, b]` such that
`f (i + 1)` is the derivative of `f i` on `(a, b]`. This condition says that `f 0` has at `a` an
asymptotic expansion

    f 0 (a + s) = c 0 + c 1 * s ^ μ 1 + c 2 * s ^ μ 2 + ⋯

with rational exponents `0 < μ 1 < μ 2 < ⋯` that may be differentiated termwise, and that `f i a` is
the coefficient `c i`, up to a positive rational factor.

In the definition the coefficients are found one after the other. Let `ν i` be the difference of the
exponents number `i + 1` and `i`. If one differentiates the series and divides by `s ^ (ν 0 - 1)`,
then the constant term disappears, and the next one becomes the constant term. So one obtains
functions `g 0 = f 0, g 1, g 2, …`. The condition is that they are continuous on `[a, b]`, and that
`g i` has the value `f i a` at `a`. For functions that are smooth on `[a, b]` one can take `ν i = 1`
and `g i = f i`. -/
def HasLeftExpansion (a b : ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ (ν : ℕ → ℚ) (g : ℕ → ℝ → ℝ), (∀ i, 0 < ν i) ∧ (∀ x ∈ Icc a b, g 0 x = f 0 x) ∧
    (∀ i, g i a = f i a) ∧ (∀ i, ContinuousOn (g i) (Icc a b)) ∧ ∀ i, ∀ x ∈ Ioc a b,
      HasDerivWithinAt (g i) ((x - a) ^ ((ν i : ℝ) - 1) * g (i + 1) x) (Icc a b) x

/-- Functions on compact intervals with rational end points, with all derivatives. They are smooth
except at the left end point, where they may have an expansion in powers with rational
exponents. -/
structure JetData (J : Type) where
  /-- The left end point of the interval number `j`. -/
  a : J → ℚ
  /-- The right end point of the interval number `j`. -/
  b : J → ℚ
  a_lt_b : ∀ j, a j < b j
  /-- For `x > a j`, `f j i x` is the derivative of order `i` of the function number `j`, and
  `f j i (a j)` is the coefficient number `i` of its expansion at `a j`. -/
  f : J → ℕ → ℝ → ℝ
  hasDerivWithinAt : ∀ j i, ∀ x ∈ Ioc (a j : ℝ) (b j),
    HasDerivWithinAt (f j i) (f j (i + 1) x) (Icc (a j : ℝ) (b j)) x
  hasLeftExpansion : ∀ j, HasLeftExpansion (a j) (b j) (f j)
  /-- Outside of the interval all functions are defined to be zero. -/
  f_of_notMem : ∀ j i, ∀ x ∉ Icc (a j : ℝ) (b j), f j i x = 0

/-- The coordinates of the number `z` for the function number `j`: first `z` itself, and then the
values at `z` of the function and its derivatives. -/
def crd {J K : Type*} (F : J → ℕ → K → K) (j : J) (z : K) : ℕ → K
  | 0 => z
  | i + 1 => F j i z

@[simp] theorem crd_zero {J K : Type*} (F : J → ℕ → K → K) (j : J) (z : K) : crd F j z 0 = z := rfl

@[simp] theorem crd_succ {J K : Type*} (F : J → ℕ → K → K) (j : J) (z : K) (i : ℕ) :
    crd F j z (i + 1) = F j i z := rfl

/-- The extension of a real function to the hyperreal numbers. -/
def star (f : ℝ → ℝ) (x : ℝ*) : ℝ* := Filter.Germ.map f x

@[simp] theorem star_ofSeq (f : ℝ → ℝ) (u : ℕ → ℝ) :
    star f (Hyperreal.ofSeq u) = Hyperreal.ofSeq fun n => f (u n) := rfl

@[simp] theorem star_coe (f : ℝ → ℝ) (x : ℝ) : star f (x : ℝ*) = (f x : ℝ*) := rfl

/-- Rational numbers as constant sequences. -/
theorem ratCast_eq_ofSeq (r : ℚ) : (r : ℝ*) = Hyperreal.ofSeq fun _ => (r : ℝ) :=
  (map_ratCast Hyperreal.coeRingHom r).symm

namespace JetData

variable {J : Type} (D : JetData J)

/-- The extensions of the functions and their derivatives to the hyperreal numbers. -/
def F (j : J) (i : ℕ) : ℝ* → ℝ* := star (D.f j i)

/-- The interval number `j` in the hyperreal numbers. -/
def I (j : J) : Set ℝ* := Icc (D.a j : ℝ*) (D.b j)

theorem ofSeq_mem_I {j : J} {u : ℕ → ℝ} : Hyperreal.ofSeq u ∈ D.I j ↔
    ∀ᶠ m in Filter.hyperfilter ℕ, u m ∈ Icc (D.a j : ℝ) (D.b j) := by
  simp only [I, mem_Icc, ratCast_eq_ofSeq, Hyperreal.ofSeq_le_ofSeq, Filter.eventually_and]

/-- Outside of the interval the functions are zero. -/
theorem F_of_notMem {j : J} {i : ℕ} {z : ℝ*} (hz : z ∉ D.I j) : D.F j i z = 0 := by
  obtain ⟨u, rfl⟩ := Hyperreal.ofSeq_surjective z
  rw [ofSeq_mem_I] at hz
  exact Filter.Germ.coe_eq.2 ((Ultrafilter.eventually_not.2 hz).mono fun m hm =>
    D.f_of_notMem j i _ hm)

/-- The functions are generic: for every finite set `Y` of pairs `(j, z)`, where `z` is a real
number in the interval number `j`, and every `h` the coordinates of these points with numbers at
most `h` have at least the transcendence degree `h * #Y` over the rational numbers. -/
def IsGeneric : Prop :=
  ∀ Y : Finset (J × ℝ), (∀ P ∈ Y, P.2 ∈ Icc (D.a P.1 : ℝ) (D.b P.1)) → ∀ h : ℕ,
    Y.card * h ≤ (acl ℝ).rk ∅ (jets (fun P : J × ℝ => crd D.f P.1 P.2) (fun _ => h) Y)

/-- A point: a function number `idx` and a hyperreal number `val` in its interval. -/
@[ext] structure Pt where
  /-- The number of the function. -/
  idx : J
  /-- The first coordinate. -/
  val : ℝ*
  mem : val ∈ D.I idx

instance : DecidableEq D.Pt := Classical.decEq _

variable {D} in
/-- The coordinates of a point. -/
def Pt.crd (P : D.Pt) : ℕ → ℝ* := GenericJets.crd D.F P.idx P.val

variable {D} in
@[simp] theorem Pt.crd_zero (P : D.Pt) : P.crd 0 = P.val := rfl

/-- The coordinates with numbers at most `h` of the points of `Y`. -/
abbrev E (h : ℕ) (Y : Finset D.Pt) : Set ℝ* := jets Pt.crd (fun _ => h) Y

/-- Closed sets of hyperreal numbers. -/
abbrev Closed (A : Set ℝ*) : Prop := IsJetClosed (acl ℝ*) (Pt.crd (D := D)) A

/-- The least closed set that contains `A`. -/
abbrev hull (A : Set ℝ*) : Set ℝ* := GenericJets.hull (acl ℝ*) (Pt.crd (D := D)) A

end JetData

/-! ## Infinitely small differences -/

/-- The hyperreal numbers `x` and `y` are infinitely close with respect to the subfield `S`: their
distance is smaller than every positive element of `S`. -/
def Near (S : Subfield ℝ*) (x y : ℝ*) : Prop := ∀ δ ∈ S, 0 < δ → |x - y| < δ

/-- The positive numbers `b 0, …, b (s - 1)` have independent orders of magnitude with respect to
the subfield `S`: no monomial in the `b i` with integer exponents that are not all zero lies between
two positive elements of `S`. -/
structure MagIndep (S : Subfield ℝ*) {s : ℕ} (b : Fin s → ℝ*) : Prop where
  pos : ∀ i, 0 < b i
  not_between : ∀ k : Fin s → ℤ, k ≠ 0 → ∀ H ∈ S, 0 < H →
    ¬ (H⁻¹ ≤ ∏ i, b i ^ k i ∧ ∏ i, b i ^ k i ≤ H)

/-! ## Systems of equations for the coordinates of `n` points -/

/-- The variables of the polynomials: `none` is the parameter `X`, and `some (l, i)` is the
coordinate number `i` of the point number `l`. -/
abbrev JVar (n : ℕ) : Type := Option (Fin n × ℕ)

/-- The variables for coordinates with numbers at most `h`, and the parameter. -/
def jvars (n h : ℕ) : Set (JVar n) := {v | ∀ l i, v = some (l, i) → i ≤ h}

/-- The values of the variables for the parameter `X` and the points `(idx l, q l)`. -/
def jval {J K : Type*} (F : J → ℕ → K → K) {n : ℕ} (idx : Fin n → J) (X : K) (q : Fin n → K) :
    JVar n → K
  | none => X
  | some (l, i) => crd F (idx l) (q l) i

/-- The value of a polynomial with coefficients in `k` for the parameter `X` and the points
`(idx l, q l)`; the coefficients are mapped by `φ`. -/
def jeval {J k K : Type*} [CommRing k] [CommRing K] (φ : k →+* K) (F : J → ℕ → K → K)
    {n : ℕ} (idx : Fin n → J) (X : K) (q : Fin n → K) : MvPolynomial (JVar n) k →+* K :=
  MvPolynomial.eval₂Hom φ (jval F idx X q)

/-- The total derivative along the point number `l`: the derivative of the coordinate `0` of this
point is `1`, the derivative of its coordinate `i ≥ 1` is the coordinate `i + 1`, and the parameter
and the other points are constant. -/
def dtot (k : Type*) [CommRing k] {n : ℕ} (l : Fin n) :
    Derivation k (MvPolynomial (JVar n) k) (MvPolynomial (JVar n) k) :=
  MvPolynomial.mkDerivation k fun
    | none => 0
    | some (m, i) => if m = l then (if i = 0 then 1 else MvPolynomial.X (some (m, i + 1))) else 0

/-- A system for `n` points with coefficients in `k`. It consists of the equations `eqn a = 0`, a
minor `Δ` of size `n` of the matrix of the total derivatives of the `eqn a` that has to be different
from zero, and finitely many inequalities. The polynomials `lam` and `mul` witness that along the
vector field `(X, q)' = (Δ, lam)` the values of the `eqn a` satisfy a homogeneous linear
differential equation. -/
structure System (k : Type*) [CommRing k] (n : ℕ) where
  /-- The number of equations. -/
  r : ℕ
  /-- The equations. -/
  eqn : Fin r → MvPolynomial (JVar n) k
  /-- The columns of the minor. -/
  sel : Fin n → Fin r
  /-- The vector field. -/
  lam : Fin n → MvPolynomial (JVar n) k
  /-- The matrix of the linear differential equation. -/
  mul : Fin r → Fin r → MvPolynomial (JVar n) k
  flow : ∀ a, (Matrix.of fun l m => dtot k l (eqn (sel m))).det * MvPolynomial.pderiv none (eqn a) +
    ∑ l, lam l * dtot k l (eqn a) = ∑ b, mul a b * eqn b
  /-- The polynomials that have to be positive. -/
  pos : Finset (MvPolynomial (JVar n) k)

/-- The minor of the total derivatives. -/
def System.minor {k : Type*} [CommRing k] {n : ℕ} (S : System k n) :
    MvPolynomial (JVar n) k :=
  (Matrix.of fun l m => dtot k l (S.eqn (S.sel m))).det

namespace JetData

variable {J : Type} (D : JetData J)

/-- The points `(idx l, q l)` in the interior of the intervals, pairwise different, are a solution
of the system over `X`. The coefficients of the system are mapped by `φ` to the hyperreal
numbers. -/
structure Sol {k : Type*} [CommRing k] (φ : k →+* ℝ*) {n : ℕ} (idx : Fin n → J) (S : System k n)
    (X : ℝ*) (q : Fin n → ℝ*) : Prop where
  mem : ∀ l, q l ∈ Ioo (D.a (idx l) : ℝ*) (D.b (idx l))
  ne : ∀ l m, l ≠ m → idx l = idx m → q l ≠ q m
  eq_zero : ∀ a, jeval φ D.F idx X q (S.eqn a) = 0
  minor_ne : jeval φ D.F idx X q S.minor ≠ 0
  pos : ∀ G ∈ S.pos, 0 < jeval φ D.F idx X q G

/-- Two embeddings `φ` and `ψ` of a field `k` in the hyperreal numbers are compatible if they give
the same order and the same functions on `k`. -/
structure Compatible {k : Type*} [Field k] (φ ψ : k →+* ℝ*) : Prop where
  lt_iff : ∀ a b, φ a < φ b ↔ ψ a < ψ b
  apply_eq_iff : ∀ j i a b, φ b = D.F j i (φ a) ↔ ψ b = D.F j i (ψ a)

end JetData

end GenericJets
