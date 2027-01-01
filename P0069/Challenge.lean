module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.ModelTheory.Order

/-!
# Integrals of definable functions need not be definable in any o-minimal structure

Let `f` be a continuous function on the unit square that is definable in an o-minimal expansion of
the field of real numbers. L. van den Dries, *O-minimal structures and real analytic geometry*,
Current Developments in Mathematics 1998, page 147, Question 4, asked whether the expansion of this
structure by the function `x ↦ ∫ f(x, t) dt`, where `t` runs from `0` to `1`, is always o-minimal.
The form with `n` parameters `x` is in R. Bianconi and R. Figueiredo, *O-minimal de Rham
cohomology*, arXiv:1904.05485v2, Section 7, under the name Bröcker's question.

For some structures the answer was known to be yes. For example, if `f` is definable in the
expansion `ℝ_an` of the field of real numbers by all restricted analytic functions, then the
integral is definable in `ℝ_an,exp`; see van den Dries, page 147. A. Lerario and L. Mathis call a
more general form of the question, for integrals over `ℝ ^ m`, "a major open question in o-minimal
geometry" (*On tameness of zonoids*, arXiv:2011.10598v2, Remark 4).

In general the answer is no, for every `n ≥ 1`.

* `P0069.exists_smooth_integral_not_definable`: there is one smooth function `h` on `[0, 1]` such
  that the expansion of the field of real numbers by `h` is o-minimal and polynomially bounded, but
  for every `n ≥ 1` the integral of `h (1 / (1 + |x|² + t²))` over `0 ≤ t ≤ 1`, as a function of `x`
  in `ℝ ^ n`, is not definable in any o-minimal structure on the real numbers. This function and the
  field operations even define the set of integers.
* `P0069.exists_integral_not_definable_square`: the answer to the original question, on the unit
  square.

For functions `f` of one variable the integral from `0` to `x`, as a function of its end point `x`,
is always definable in a larger o-minimal structure. This follows from a theorem of P. Speissegger,
*The Pfaffian closure of an o-minimal structure*, J. reine angew. Math. 508 (1999), 189–211: every
o-minimal expansion of the field of real numbers has an o-minimal expansion, its Pfaffian closure,
that is closed under the addition of Rolle leaves. The fractional integral of order `α > 0` of a
continuous function `f`, in the sense of Riemann and Liouville, is the function
`x ↦ (1 / Γ(α)) ∫ (x - u) ^ (α - 1) f(u) du`, where `u` runs from `0` to `x`. For `α = 1` it is the
antiderivative of `f`, and for an integer `α` it is the antiderivative repeated `α` times.

* `P0069.definable_fracIntegral_nat`: if `α` is an integer, then the fractional integral of order
  `α` of a definable continuous function on `[0, 1]` is definable in the Pfaffian closure.
* `P0069.exists_fracIntegral_eq`: if `α` is not an integer, then every smooth function on a compact
  interval in `(0, 1]` is the fractional integral of order `α` of a smooth function `h` on `[0, 1]`
  such that the expansion of the field of real numbers by `h` is o-minimal and polynomially bounded.
  In particular, the fractional integral of `h` need not be definable in any o-minimal structure.

## Conventions

* A *structure* on `ℝ` is given by a first-order language `L` and an interpretation of its symbols
  in `ℝ`, a term of the type `L.Structure ℝ` of Mathlib. The assumptions `L.IsOrdered` and
  `L.OrderedStructure ℝ` say that `L` has a symbol for the order, and that this symbol is
  interpreted by the usual order of the real numbers.
* `A.Definable L S` says that the set `S` of tuples of real numbers is definable in the structure by
  a first-order formula of `L` with parameters from the set `A`. So `(∅ : Set ℝ).Definable L S`
  means definable without parameters, and `(univ : Set ℝ).Definable L S` means definable with
  arbitrary parameters. `A.Definable₁ L S` is the same for a set `S` of real numbers.
* A structure *expands the field of real numbers* if the graphs of the addition and of the
  multiplication are definable in it without parameters.
* A function is definable if its graph is definable.
* `v : Fin 3 → ℝ` is a triple `(v 0, v 1, v 2)` of real numbers. `f : ℝ → ℝ → ℝ` is a function of
  two variables, and `Function.uncurry f` is the same function on the pairs. `Icc c d` is the closed
  interval `[c, d]`, and `range ((↑) : ℤ → ℝ)` is the set of integers.
* `ContDiff ℝ ∞ h` says that `h` has derivatives of all orders on the real line, and
  `ContDiffOn ℝ ∞ φ (Icc c d)` says the same for `φ` on `[c, d]`, with one-sided derivatives at the
  end points. `ContDiffOn ℝ 1 a U` says that `a` is continuously differentiable on the open set `U`.
* `letI := M; P` is the statement `P` for the structure `M`.
* The numbers and letters in `Language.{0, 0}` and `Language.{u, v}` are parameters of Lean for the
  size of a language. Where a theorem is about all languages `L` or `L'`, they may have any size.
* `∫ t in a..b, f t` is the integral over the interval from `a` to `b` for the Lebesgue measure.
  `Real.Gamma` is the gamma function.
-/

@[expose] public section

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

open Set
open scoped ContDiff

universe u v

namespace FirstOrder.Language

/-- A structure on a linearly ordered set `M` is **o-minimal** if every subset of `M` that is
definable with parameters from `M` is a finite union of points and open intervals. (L. van den
Dries, Definitions 1.1 and 1.4. There the order is a part of the structure. In the theorems below
this is the assumption `OrderedStructure`.) -/
class IsOMinimal (L : Language) (M : Type*) [LinearOrder M] [L.Structure M] : Prop where
  /-- Every definable subset of `M` is a finite union of points and open intervals. -/
  isFiniteUnionOfPointsAndIntervals_of_definable₁ :
    ∀ ⦃s : Set M⦄, (Set.univ : Set M).Definable₁ L s → s.IsFiniteUnionOfPointsAndIntervals

/-! ### The expansion of the field of real numbers by one function -/

/-- The function symbols `+`, `·` and a new one for a function of `m` variables. -/
inductive RealFieldFun (m : ℕ) : ℕ → Type
  /-- The addition. -/
  | add : RealFieldFun m 2
  /-- The multiplication. -/
  | mul : RealFieldFun m 2
  /-- The additional function of `m` variables. -/
  | new : RealFieldFun m m

/-- The only relation symbol is `≤`. -/
inductive RealFieldRel : ℕ → Type
  /-- The order. -/
  | le : RealFieldRel 2

/-- The language with the symbols `≤`, `+`, `·` and a new symbol for a function of `m`
variables. -/
def realFieldLang (m : ℕ) : Language.{0, 0} := ⟨RealFieldFun m, RealFieldRel⟩

/-- **The structure `(ℝ, ≤, +, ·, F)`** for a function `F` of `m` real variables. -/
@[reducible] def realFieldWith {m : ℕ} (F : (Fin m → ℝ) → ℝ) : (realFieldLang m).Structure ℝ where
  funMap f := match f with
    | .add => fun v => v 0 + v 1
    | .mul => fun v => v 0 * v 1
    | .new => F
  RelMap r := match r with
    | .le => fun v => v 0 ≤ v 1

/-! ### Polynomially bounded structures -/

/-- A structure on the real numbers is **polynomially bounded** if for every function `g : ℝ → ℝ`
that is definable with parameters there is a natural number `m` such that `|g x| ≤ x ^ m` for all
sufficiently large `x`. -/
def IsPolynomiallyBounded (L : Language.{u, v}) [L.Structure ℝ] : Prop :=
  ∀ g : ℝ → ℝ, (univ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 1 = g (v 0)} →
    ∃ m : ℕ, ∀ᶠ x in Filter.atTop, |g x| ≤ x ^ m

end FirstOrder.Language

/-! ### Rolle leaves and the Pfaffian closure -/

/-- **Rolle leaves.** Let `U ⊆ ℝ ^ n`, and let `a : U → ℝ ^ n` be a function. We regard `a` as the
differential form `ω = a 0 * dx 0 + ⋯ + a (n - 1) * dx (n - 1)`. The set `L ⊆ U` is a Rolle leaf of
`ω` if the following holds.

* `L` is connected and closed in `U`.
* Every point of `L` has an open neighbourhood `V ⊆ U` in which `L` is the set of zeros of a
  continuously differentiable function `F`, and at the points of `L` in `V` the derivative of `F` is
  a multiple of `ω` by a number different from zero. So `L` is a hypersurface whose tangent space at
  every point is the kernel of `ω`.
* If a continuously differentiable curve `γ` in `U` begins and ends in `L`, then there is a time
  strictly between the beginning and the end at which its derivative is in the kernel of `ω`. -/
def Real.IsRolleLeaf {n : ℕ} (U : Set (Fin n → ℝ)) (a : (Fin n → ℝ) → (Fin n → ℝ))
    (L : Set (Fin n → ℝ)) : Prop :=
  L ⊆ U ∧ IsConnected L ∧ IsClosed (((↑) : U → Fin n → ℝ) ⁻¹' L) ∧
  (∀ p ∈ L, ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V ⊆ U ∧ p ∈ V ∧
    ∃ F : (Fin n → ℝ) → ℝ, ContDiffOn ℝ 1 F V ∧
      L ∩ V = {x ∈ V | F x = 0} ∧
      ∀ x ∈ L ∩ V, ∃ lam : ℝ, lam ≠ 0 ∧ HasFDerivAt F
        (lam • (∑ i : Fin n, a x i • ContinuousLinearMap.proj (R := ℝ) i)) x) ∧
  (∀ γ : ℝ → Fin n → ℝ, ContDiff ℝ 1 γ → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U) →
    γ 0 ∈ L → γ 1 ∈ L →
    ∃ t ∈ Ioo (0 : ℝ) 1, ∑ i : Fin n, a (γ t) i * deriv (fun s ↦ γ s i) t = 0)

/-- A structure on the real numbers is **Pfaffian closed** if it is closed under the addition of
Rolle leaves. This means the following. Let `U ⊆ ℝ ^ n` be an open set, and let `a : U → ℝ ^ n` be a
continuously differentiable function without zeros whose graph is definable with parameters. Then
all Rolle leaves of the differential form `a 0 * dx 0 + ⋯ + a (n - 1) * dx (n - 1)` on `U` are
definable with parameters. -/
def FirstOrder.Language.IsPfaffianClosed (L : Language) [L.Structure ℝ] : Prop :=
  ∀ (n : ℕ) (U : Set (Fin n → ℝ)) (a : (Fin n → ℝ) → Fin n → ℝ) (S : Set (Fin n → ℝ)),
    IsOpen U → ContDiffOn ℝ 1 a U → (∀ x ∈ U, a x ≠ 0) →
    (univ : Set ℝ).Definable L {v : Fin n ⊕ Fin n → ℝ |
      (fun i => v (.inl i)) ∈ U ∧ (fun i => v (.inr i)) = a fun i => v (.inl i)} →
    Real.IsRolleLeaf U a S → (univ : Set ℝ).Definable L S

/-! ### The theorems -/

open FirstOrder FirstOrder.Language

namespace P0069

/-- The function on `ℝ` that is equal to `h` on `[0, 1]` and zero elsewhere, as a function of one
variable `v = (v 0)`. So `realFieldWith (onUnit h)` is the expansion of the field of real numbers by
the restriction of `h` to `[0, 1]`. -/
noncomputable def onUnit (h : ℝ → ℝ) (v : Fin 1 → ℝ) : ℝ := Set.indicator (Icc (0 : ℝ) 1) h (v 0)

/-- **An integral that is not definable in any o-minimal structure.** There is a smooth function `h`
on `[0, 1]` with the following properties.

* The structure `(ℝ, ≤, +, ·, h)` is o-minimal and polynomially bounded.
* For every `n ≥ 1` let `B` be the function `B x = ∫ h (1 / (1 + |x|² + t²)) dt` on `ℝ ^ n`, where
  `t` runs from `0` to `1`. Then `B` is not definable in any o-minimal structure `L` on the ordered
  set of real numbers, not even with parameters. In the structure `(ℝ, ≤, +, ·, B)` the set of
  integers is definable without parameters.

The function under the integral is smooth, and it is definable in the first structure. Here `h` is a
smooth function on the real line, and only its values on `[0, 1]` matter. The variables of the graph
of `B` are the `n` coordinates of `x` (the indices `.inl i`) and the value of `B` (the index
`.inr ()`). -/
theorem exists_smooth_integral_not_definable :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (letI := realFieldWith (onUnit h);
        (realFieldLang 1).IsOMinimal ℝ ∧ (realFieldLang 1).IsPolynomiallyBounded) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ B : (Fin n → ℝ) → ℝ,
        (∀ x, B x = ∫ t in (0 : ℝ)..1, h (1 / (1 + ∑ i, x i ^ 2 + t ^ 2))) →
        (∀ (L : Language.{u, v}) [L.IsOrdered] [L.Structure ℝ] [L.OrderedStructure ℝ],
          L.IsOMinimal ℝ → ¬ (univ : Set ℝ).Definable L {v : Fin n ⊕ Unit → ℝ |
            v (.inr ()) = B fun i => v (.inl i)}) ∧
        letI := realFieldWith B
        (∅ : Set ℝ).Definable₁ (realFieldLang n) (range ((↑) : ℤ → ℝ)) := by
  sorry

/-- **The answer to the question of van den Dries.** There are a structure `L` on the real numbers
and a function `f : ℝ × ℝ → ℝ` with the following properties. The structure is o-minimal and expands
the field of real numbers. The function `f` is continuous and definable in it without parameters.
But the function `x ↦ ∫ f(x, t) dt` on `[0, 1]`, where `t` runs from `0` to `1`, is not definable in
any o-minimal structure `L'` on the ordered set of real numbers, not even with parameters.

In particular, the expansion of `L` by this function is not o-minimal. The function depends only on
the values of `f` on the unit square. -/
theorem exists_integral_not_definable_square :
    ∃ (L : Language.{0, 0}) (_ : L.IsOrdered) (_ : L.Structure ℝ) (_ : L.OrderedStructure ℝ)
      (f : ℝ → ℝ → ℝ),
      L.IsOMinimal ℝ ∧
      (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 + v 1 = v 2} ∧
      (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 * v 1 = v 2} ∧
      Continuous (Function.uncurry f) ∧
      (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 2 = f (v 0) (v 1)} ∧
      ∀ (L' : Language.{u, v}) [L'.IsOrdered] [L'.Structure ℝ] [L'.OrderedStructure ℝ],
        L'.IsOMinimal ℝ → ¬ (univ : Set ℝ).Definable L' {v : Fin 2 → ℝ |
          v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = ∫ t in (0 : ℝ)..1, f (v 0) t} := by
  sorry

/-- The **fractional integral** of order `α` of `f`, in the sense of Riemann and Liouville. -/
noncomputable def fracIntegral (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / Real.Gamma α * ∫ u in (0 : ℝ)..x, (x - u) ^ (α - 1) * f u

/-- **Fractional integrals whose order is an integer.** Let `L` be an o-minimal structure on the
real numbers that expands the field of real numbers and is Pfaffian closed, for example the Pfaffian
closure of another o-minimal structure. Let `f` be a continuous function on `[0, 1]` that is
definable in `L` with parameters. Then for every integer `k ≥ 1` the fractional integral of order
`k` of `f`, as a function on `[0, 1]`, is definable in `L` with parameters.

So if `f` is definable in an o-minimal expansion of the field of real numbers, then the fractional
integral is definable in the Pfaffian closure of this structure. -/
theorem definable_fracIntegral_nat {L : Language.{u, v}} [L.IsOrdered] [L.Structure ℝ]
    [L.OrderedStructure ℝ] (hO : L.IsOMinimal ℝ)
    (hadd : (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 + v 1 = v 2})
    (hmul : (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 * v 1 = v 2}) (hP : L.IsPfaffianClosed)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfd : (univ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = f (v 0)})
    {k : ℕ} (hk : 1 ≤ k) : (univ : Set ℝ).Definable L
      {v : Fin 2 → ℝ | v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = fracIntegral k f (v 0)} := by
  sorry

/-- **Fractional integrals whose order is not an integer.** Let `α > 0` be a real number that is not
an integer, let `[c, d] ⊆ (0, 1]` be a compact interval, and let `φ` be a smooth function on
`[c, d]`. Then there is a smooth function `h` on `[0, 1]` such that the structure
`(ℝ, ≤, +, ·, h)` is o-minimal and polynomially bounded and the fractional integral of order `α` of
`h` is equal to `φ` on `[c, d]`.

If `φ` has infinitely many isolated zeros, then it follows that the fractional integral of `h` is
not definable in any o-minimal structure on the real numbers. -/
theorem exists_fracIntegral_eq {α : ℝ} (hα : 0 < α) (hα' : ∀ k : ℤ, α ≠ k) {c d : ℝ}
    (hc : 0 < c) (hd : d ≤ 1) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ (Icc c d)) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (letI := realFieldWith (onUnit h);
        (realFieldLang 1).IsOMinimal ℝ ∧ (realFieldLang 1).IsPolynomiallyBounded) ∧
      ∀ x ∈ Icc c d, fracIntegral α h x = φ x := by
  sorry

end P0069
