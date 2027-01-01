module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Pseudo real closed fields: the theory is NTP₂ if and only if the field is bounded

A field `K` is *pseudo real closed* (PRC) if every absolutely irreducible variety over `K` that has
a nonsingular rational point in every real closure of `K` has a `K`-rational point. The name and the
definition are those of A. Prestel, *Pseudo real closed fields*, in: Set theory and model theory,
Lecture Notes in Mathematics 872 (1981), 127–156: the field is existentially closed in every regular
extension to which all its orders extend. By Theorem 1.2 there this is the same. The real closed
fields are examples. A field without orders is PRC if and only if it is pseudo-algebraically closed.
A field is *bounded* if it has only finitely many Galois extensions of degree `m`, for every `m`.

A. Chernikov, I. Kaplan and P. Simon, *Groups and fields with NTP₂*, Proc. Amer. Math. Soc. 143
(2015), 395–406, arXiv:1212.6213, Conjecture 5.1, conjecture:

*The theory of a PRC field is NTP₂ if and only if the field is bounded.*

The conjecture has a second part, on pseudo `p`-adically closed fields, which is not considered
here.

**The statement is true.** It is the first theorem of this file, `P0048.isNTP2_iff_isBounded`.

* For the fields of characteristic zero this is Theorem 4.23 of S. Montenegro, *Pseudo real closed
  fields, pseudo p-adically closed fields and NTP₂*, Ann. Pure Appl. Logic 168 (2017), 191–232,
  arXiv:1411.7654.
* A PRC field of positive characteristic has no orders, so it is pseudo-algebraically closed. For
  pseudo-algebraically closed fields the two halves of the statement follow from two theorems. If
  the field is bounded, then its theory is simple (Z. Chatzidakis and A. Pillay, *Generic structures
  and simple theories*, Ann. Pure Appl. Logic 95 (1998), 71–92, cited after Montenegro, page 3), and
  simple theories are NTP₂. If the field is not bounded, then its theory is not NTP₂
  (Z. Chatzidakis, *Independence in (unbounded) PAC fields, and imaginaries*, notes, 2008, Section
  3.5, cited after Chernikov, Kaplan and Simon, page 9).

Chernikov, Kaplan and Simon remark after their conjecture that the theory of an unbounded PRC field
is not NTP₂. They derive this from the last theorem.

**The burden.** Let `K` be a bounded PRC field of characteristic zero that has exactly `n ≥ 1`
orders. Montenegro proves that the theory of `K` is strong, and that the burden of the formula
`x = x` in one variable is `n` (Theorem 4.22). The second theorem of this file,
`P0048.isBurden_orders`, is the statement on the burden. It says also that the number of the orders
is finite (Remark 3.2 there). That the theory is strong is not formalized.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`, and `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true. `Fin m` is the set
  `{0, …, m - 1}`.
* The textbooks define NTP₂ in a monster model of a complete theory `T`. Here the tuples lie in some
  model of `T`, and the condition that infinitely many formulas are consistent is replaced by the
  condition that any finitely many of them have a common solution. By compactness, this gives the
  same property of complete theories.
* The variables `x` of a formula in one variable are indexed by `Fin 1`, which has one element.
* The cardinal numbers belong to `Cardinal`. `Cardinal.mk ι` is the cardinality of `ι`, and
  `IsLUB S κ` says that `κ` is the least upper bound of the set `S`. `S.ncard` is the number of the
  elements of the finite set `S`.
* `M ⊨ T` says that `M` is a model of `T`, and `L.completeTheory M` is the set of all sentences that
  are true in `M`. `J.card` is the number of the elements of the finite set `J`.
* `MvPolynomial (Fin n) K` is the ring of the polynomials in the variables `X₀, …, Xₙ₋₁` over `K`;
  `eval x f` and `aeval x f` are the value of the polynomial `f` at the point `x`, in `K` and in an
  extension of `K`; `pderiv i f` is the partial derivative of `f` with respect to the variable `Xᵢ`;
  `I.map g` is the ideal that the image of the ideal `I` under `g` generates.
* `IsRealClosed R` says that the field `R` is real closed, and `Algebra.IsAlgebraic K R` says that
  `R` is an algebraic extension of `K`. `IntermediateField K L` consists of the fields between `K`
  and `L`. `Module.finrank K E` is the degree of `E` over `K` if it is finite, and `0` otherwise.
* `ringKrullDim A` is the Krull dimension of the ring `A`. It belongs to `WithBot ℕ∞`, which
  consists of the natural numbers, `∞` and `-∞`; the zero ring has the dimension `-∞`.
* The letters `u`, `v`, `w` in `Type u` are bounds of Lean for the size of sets. By the theorem of
  Löwenheim and Skolem they are no restriction for the definitions of NTP₂ and of the burden, and an
  algebraic extension of a field `K` is not larger than `K` or `ℕ`.
-/

@[expose] public noncomputable section

universe u v w u₁ u₂ u₃

namespace FirstOrder.Language

/-! ### NTP₂ -/

section

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; y)` has the **tree property of the second kind** (TP₂) in `M`: there are a
number `k` and an array of tuples `b i j` with the following two properties. In every row `i`, no
tuple `a` satisfies `k` of the formulas `φ(x; b i 0)`, `φ(x; b i 1)`, `φ(x; b i 2)`, … For every
choice `f` of one column in each row and for every `m`, some tuple `a` satisfies the formulas
`φ(x; b i (f i))` for all `i < m`. By compactness, this is the usual condition that the formulas
`φ(x; b i (f i))` for all `i` are consistent. (A. Chernikov, *Theories without the tree property of
the second kind*, Ann. Pure Appl. Logic 165 (2014), arXiv:1204.0832v3, Definition 3.1, where only
`k = 2` is allowed. This gives the same NTP₂ theories, by the proof of Lemma 3.2 there.) -/
def Formula.HasTreePropertyTwoIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℕ → β → M),
    (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
    ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → M, ∀ i < m, φ.Realize (Sum.elim a (b i (f i)))

/-- The formula `φ(x; y)` has the tree property of the second kind in some model of `T`. -/
def Theory.HasTreePropertyTwo (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyTwoIn M

/-- The theory `T` is **NTP₂**: no formula `φ(x; y)` in finitely many variables has the tree
property of the second kind. -/
def Theory.IsNTP2 (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreePropertyTwo φ

end

/-! ### Inp-patterns and the burden -/

section

variable {L : Language.{u, v}} {α : Type u₁}

/-- Let `φ i (x; yᵢ)`, for `i ∈ ι`, be formulas and let `k i` be natural numbers. Tuples `c i j` in
the structure `M`, for `i ∈ ι` and `j ∈ ℕ`, form an **inp-pattern** for these formulas and numbers
if the following two conditions hold. In every row `i`, no tuple satisfies `k i` of the formulas
`φ i (x; c i 0)`, `φ i (x; c i 1)`, … For every choice `f` of one column in each row, any finitely
many of the formulas `φ i (x; c i (f i))` have a common solution. By compactness, this is the usual
condition that the formulas `φ i (x; c i (f i))` for all `i` are consistent. (A. Chernikov,
*Theories without the tree property of the second kind*, Definition 2.1; S. Montenegro, Definition
4.2.) -/
def IsInpPattern {ι : Type u₂} {β : ι → Type u₃} {M : Type w} [L.Structure M]
    (φ : ∀ i, L.Formula (α ⊕ β i)) (k : ι → ℕ) (c : ∀ i, ℕ → β i → M) : Prop :=
  (∀ (i : ι) (J : Finset ℕ), J.card = k i →
    ¬ ∃ a : α → M, ∀ j ∈ J, (φ i).Realize (Sum.elim a (c i j))) ∧
  ∀ (f : ι → ℕ) (s : Finset ι), ∃ a : α → M, ∀ i ∈ s, (φ i).Realize (Sum.elim a (c i (f i)))

/-- Some model of `T` contains an inp-pattern in the variables `x`, which are indexed by `α`, whose
rows are indexed by `ι`. The tuples `yᵢ` of variables in the formulas `φ i (x; yᵢ)` are finite. -/
def Theory.HasInpPattern (T : L.Theory) (α : Type u₁) (ι : Type u₂) : Prop :=
  ∃ (M : Type (max u v u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T) (m : ι → ℕ)
    (φ : ∀ i, L.Formula (α ⊕ Fin (m i))) (k : ι → ℕ) (c : ∀ i, ℕ → Fin (m i) → M),
    IsInpPattern φ k c

/-- The **burden** of `T` in the variables `x`, which are indexed by `α`, is `κ`: the cardinal `κ`
is the supremum of the numbers of rows of the inp-patterns in these variables. In the sources this
is the burden of the partial type `x = x`. The burden was introduced by H. Adler, *Strong theories,
burden, and weight*, preprint (2007). -/
def Theory.IsBurden (T : L.Theory) (α : Type u₁) (κ : Cardinal.{u₂}) : Prop :=
  IsLUB {μ : Cardinal.{u₂} | ∃ ι : Type u₂, Cardinal.mk ι = μ ∧ T.HasInpPattern α ι} κ

end

end FirstOrder.Language

namespace P0048

open FirstOrder FirstOrder.Language MvPolynomial

/-! ### Pseudo real closed fields and bounded fields -/

/-- Let `I` be an ideal of `K[X₁, …, Xₙ]`, and let `R` be an extension of `K`. The point `x ∈ Rⁿ` is
a *nonsingular zero* of `I` if it is a zero and if the rank of the Jacobian matrix of `I` at `x` is
`n - d`, where `d` is the dimension of the variety of `I`. The rows of the Jacobian matrix are the
vectors `(∂f/∂X₁ (x), …, ∂f/∂Xₙ (x))`, for `f ∈ I`, and `d` is the Krull dimension of
`K[X₁, …, Xₙ] / I`. -/
def IsNonsingularZero {K R : Type*} [Field K] [Field R] [Algebra K R] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (x : Fin n → R) : Prop :=
  (∀ f ∈ I, aeval x f = 0) ∧
    (Module.finrank R (Submodule.span R
      {v : Fin n → R | ∃ f ∈ I, v = fun i => aeval x (pderiv i f)}) : WithBot ℕ∞) +
        ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = n

/-- A field `K` is *pseudo real closed* if every absolutely irreducible variety over `K` that has a
nonsingular rational point in every real closure of `K` has a `K`-rational point.

It is enough to consider affine varieties. They are given by the ideals `I` of a polynomial ring
over `K` that generate a prime ideal over the algebraic closure of `K`. The real closures of `K`
with respect to its orders are the real closed fields that are algebraic over `K`. If `K` has no
order, then the condition on the real closures is empty, and the definition says that `K` is
pseudo-algebraically closed. -/
def IsPRC (K : Type u) [Field K] : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
    (I.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).IsPrime →
      (∀ (R : Type u) [Field R] [Algebra K R], IsRealClosed R → Algebra.IsAlgebraic K R →
        ∃ x : Fin n → R, IsNonsingularZero I x) →
      ∃ x : Fin n → K, ∀ f ∈ I, eval x f = 0

/-- A field `K` is *bounded* if it has only finitely many Galois extensions of degree `m` (inside a
fixed algebraic closure), for every natural number `m`. Extensions that are not separable are not
counted. For example, every separably closed field is bounded. -/
def IsBounded (K : Type u) [Field K] : Prop :=
  ∀ m : ℕ, {E : IntermediateField K (AlgebraicClosure K) |
    FiniteDimensional K E ∧ IsGalois K E ∧ Module.finrank K E = m}.Finite

/-- The *orders* of the field `K`. An order is given by the set `P` of the elements `x ≥ 0`. These
sets `P` are closed under addition and multiplication, they contain `x` or `-x` for every `x`, and
they contain both only for `x = 0`. -/
def orders (K : Type u) [Field K] : Set (Set K) :=
  {P | (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P ∧ x * y ∈ P) ∧
    ∀ x, (x ∈ P ∨ -x ∈ P) ∧ (x ∈ P → -x ∈ P → x = 0)}

/-! ### The theorems -/

/-- The theory of the field `K` in the language of rings: the set of all sentences that are true in
`K`. The symbols `+`, `·`, `-`, `0`, `1` have their usual meaning (`compatibleRingOfRing`). -/
def fieldTheory (K : Type u) [Field K] : Language.ring.Theory :=
  letI := Ring.compatibleRingOfRing K
  Language.ring.completeTheory K

/-- **Theorem** (S. Montenegro, Theorem 4.23, for the fields of characteristic zero; in positive
characteristic it follows from theorems of Z. Chatzidakis and A. Pillay and of Z. Chatzidakis). Let
`K` be a pseudo real closed field. Then the theory of `K` is NTP₂ if and only if `K` is bounded. -/
theorem isNTP2_iff_isBounded (K : Type u) [Field K] (hK : IsPRC K) :
    (fieldTheory K).IsNTP2 ↔ IsBounded K := by
  sorry

/-- **Theorem** (S. Montenegro, Theorem 4.22). Let `K` be a bounded pseudo real closed field that
has at least one order. Then `K` has only finitely many orders, and the burden of its theory in one
variable is the number of its orders. (A field that has an order has characteristic zero.) -/
theorem isBurden_orders (K : Type u) [Field K] (hK : IsPRC K) (hb : IsBounded K)
    (h : (orders K).Nonempty) :
    (orders K).Finite ∧ (fieldTheory K).IsBurden (Fin 1) ((orders K).ncard : Cardinal.{0}) := by
  sorry

end P0048
