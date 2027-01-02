module

public import PaperLib.ModelTheory.Arithmetic.EndExtension
public import PaperLib.ModelTheory.Arithmetic.SemiringLanguage

/-!
# P0025: bounded existential formulas in the language of ordered semirings

The question is stated in `Formalized.P0025.Language`, for the language `{0, S, +, ·, <}`. The proof
uses the language `{0, 1, +, ·, ≤}` (`FirstOrder.Language.arithmetic` of PaperLib). This file
contains the two definitions for this language that the proof needs.

* `P0025.IsE₁` is the class of the *bounded existential* formulas, or `E₁` formulas: a block of
  bounded existential quantifiers `∃ x ≤ t` in front of a quantifier-free formula. The variable `x`
  does not occur in the term `t`, but the variables that are quantified before it may occur in `t`.
* `P0025.trueForallE₁` is the theory `∀E₁(ℕ)`: all sentences `∀ x₁ … xₙ, φ(x₁, …, xₙ)` with an `E₁`
  formula `φ` that are true in `ℕ`.

It makes no difference which of the two languages is used, since each can be translated into the
other one:

* `S(x)` is `x + 1`, and `x < y` is `¬ y ≤ x`; the quantifier `∃ x < t` becomes `∃ x ≤ t`, and the
  condition `x < t` is added to the quantifier-free part of the formula;
* `1` is `S(0)`, and `x ≤ y` is `¬ y < x`; the quantifier `∃ x ≤ t` becomes `∃ x < S(t)`.

Both translations map quantifier-free formulas to quantifier-free formulas and `E₁` formulas to `E₁`
formulas, and they preserve the truth in `ℕ`. The proof needs only the second translation. It is
carried out in `Formalized.P0025.Language`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0025

/-- `E₁` formulas, or *bounded existential* formulas: a block of bounded existential quantifiers
`∃ x ≤ t` in front of a quantifier-free formula. -/
inductive IsE₁ : ∀ {n : ℕ}, Language.arithmetic.BoundedFormula Empty n → Prop
  /-- Every quantifier-free formula is an `E₁` formula. -/
  | of_isQF {n : ℕ} {φ : Language.arithmetic.BoundedFormula Empty n} (h : φ.IsQF) : IsE₁ φ
  /-- If `φ` is an `E₁` formula, then `∃ x ≤ t, φ` is an `E₁` formula. -/
  | bdExLe {n : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin n))
      {φ : Language.arithmetic.BoundedFormula Empty (n + 1)} (h : IsE₁ φ) :
      IsE₁ (BoundedFormula.bdExLe t φ)

/-- The theory `∀E₁(ℕ)`: all sentences `∀ x₁ … xₙ, φ(x₁, …, xₙ)` that are true in `ℕ` and in which
`φ` is an `E₁` formula. -/
def trueForallE₁ : Language.arithmetic.Theory :=
  {σ | ℕ ⊨ σ ∧ ∃ (n : ℕ) (φ : Language.arithmetic.BoundedFormula Empty n), IsE₁ φ ∧ σ = φ.alls}

end P0025
