module

public import Formalized.Common.HahnField.Defs
public import Formalized.Common.ValuedFieldEmbedding
public import Formalized.P0087.Additive
public import Mathlib.ModelTheory.Complexity

/-!
# P0087: additive conditions, and terms with roots

Let `q` be a power of a prime `p`, and let `K = 𝔽_q((t^ℚ))`. This file contains the definitions for
the theorems that say that every formula is equivalent in `K` to a combination of additive
conditions.

* `P0087.AdditiveCondition F α`: the *additive conditions* over `F` in the variables `x i` with `i`
  in `α`. These are the formulas `∃ w, P(x, w) = g(x)`, where `P` and `g` are polynomials over `F`,
  and `P` is additive in `w`. `P0087.AdditiveCondition.Holds` says that such a formula is true in
  `K` for a tuple, and `P0087.polyEval x g` is the value `g(x)`.
* `P0087.root`: the function `r` on `K`. Let `a ≠ 0` be an element of `K` with the leading
  coefficient `c`. Then `r(a)` is the element with the leading coefficient `1` that satisfies
  `a = c r(a) ^ (q - 1)`. Moreover, `r(0) = 0`.
* `P0087.RTerm F α`: the *`r`-terms*. They are built from the variables `x i` and constants for the
  elements of `F` by addition, multiplication and the function `r`.
* `P0087.RCondition F α`: the *additive `r`-conditions*. These are the formulas
  `∃ w, c₀(x) w + c₁(x) w ^ p + … + c_m(x) w ^ (p ^ m) = g(x)`, where the `c_i` and `g` are
  `r`-terms.
-/

@[expose] public section

open Polynomial FirstOrder FirstOrder.Language TauCeti
open scoped HahnSeries

namespace P0087

/-! ### Additive conditions -/

/-- An **additive condition** over `F` in the variables `x i` with `i` in `α`: a formula
`∃ w, P(x, w) = g(x)`, where `P` and `g` are polynomials over `F`, and `P` is additive in `w`. -/
structure AdditiveCondition (F : Type*) [Field F] (α : Type*) where
  /-- The polynomial `P(x, w)`. -/
  poly : (MvPolynomial α F)[X]
  /-- The polynomial `P(x, w)` is additive in `w`. -/
  isAdditive : IsAdditive poly
  /-- The polynomial `g(x)`. -/
  rhs : MvPolynomial α F

/-- The value `g(x)` of a polynomial `g` over `F` for a tuple `x` of elements of `F((t^ℚ))`. The
coefficient `a` of `g` is read as the constant series `a`, which is `HahnSeries.C a`. -/
noncomputable def polyEval {F : Type*} [Field F] {α : Type*} (x : α → F⟦ℚ⟧) :
    MvPolynomial α F →+* F⟦ℚ⟧ :=
  MvPolynomial.eval₂Hom HahnSeries.C x

/-- The additive condition `∃ w, P(x, w) = g(x)` is true in `F((t^ℚ))` for the tuple `x`. -/
def AdditiveCondition.Holds {F : Type*} [Field F] {α : Type*} (c : AdditiveCondition F α)
    (x : α → F⟦ℚ⟧) : Prop :=
  ∃ w : F⟦ℚ⟧, c.poly.eval₂ (polyEval x) w = polyEval x c.rhs

/-! ### Roots -/

variable {F : Type*} [Field F]

open Classical in
/-- The **function `r`** on `K = F((t^ℚ))`, where `F` has `q` elements: `r(0) = 0`, and if `a ≠ 0`
has the leading coefficient `c`, then `r(a)` is the element with the leading coefficient `1` that
satisfies `a = c r(a) ^ (q - 1)`. There is exactly one such element; see `P0087.root_spec` and
`P0087.root_unique`. -/
noncomputable def root (a : F⟦ℚ⟧) : F⟦ℚ⟧ :=
  if h : a ≠ 0 ∧ ∃ b : F⟦ℚ⟧, b.leadingCoeff = 1 ∧
      a = HahnSeries.C a.leadingCoeff * b ^ (Nat.card F - 1) then h.2.choose else 0

/-- An **`r`-term** in the variables `x i` with `i` in `α`: it is built from variables and constants
for the elements of `F` by addition, multiplication and the function `r`. -/
inductive RTerm (F : Type*) (α : Type*)
  | var (i : α) : RTerm F α
  | const (c : F) : RTerm F α
  | add (s t : RTerm F α) : RTerm F α
  | mul (s t : RTerm F α) : RTerm F α
  | root (s : RTerm F α) : RTerm F α

/-- The value of an `r`-term for a tuple `x` of elements of `F((t^ℚ))`. -/
noncomputable def RTerm.eval {α : Type*} (x : α → F⟦ℚ⟧) : RTerm F α → F⟦ℚ⟧
  | var i => x i
  | const c => HahnSeries.C c
  | add s t => s.eval x + t.eval x
  | mul s t => s.eval x * t.eval x
  | root s => P0087.root (s.eval x)

/-- An **additive `r`-condition** in the variables `x i` with `i` in `α`: a formula
`∃ w, c₀(x) w + c₁(x) w ^ p + … + c_m(x) w ^ (p ^ m) = g(x)`, where the `c_i` and `g` are
`r`-terms. -/
structure RCondition (F : Type*) (α : Type*) where
  /-- The number `m`. -/
  degree : ℕ
  /-- The `r`-terms `c₀, …, c_m`. -/
  coeff : Fin (degree + 1) → RTerm F α
  /-- The `r`-term `g`. -/
  rhs : RTerm F α

/-- The additive `r`-condition `∃ w, c₀(x) w + … + c_m(x) w ^ (p ^ m) = g(x)` is true in
`F((t^ℚ))` for the tuple `x`. Here `p` is the characteristic of `F`. -/
def RCondition.Holds {α : Type*} (p : ℕ) (c : RCondition F α) (x : α → F⟦ℚ⟧) : Prop :=
  ∃ w : F⟦ℚ⟧, ∑ i, (c.coeff i).eval x * w ^ p ^ (i : ℕ) = c.rhs.eval x

end P0087
