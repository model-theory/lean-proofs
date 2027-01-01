module

public import Foundation.FirstOrder.Arithmetic.Basic.Model
public import Formalized.Common.PeanoMathlib.Defs

/-!
# Formulas of arithmetic in Mathlib and in Foundation

The libraries Mathlib and Foundation have different formulas. In Mathlib formulas are built from
`⊥`, equations and relations with `→` and `∀`. In Foundation they are built from `⊤`, `⊥`, atomic
formulas and negated atomic formulas with `∧`, `∨`, `∀` and `∃`; there `=` is a relation symbol,
and the negation of a formula is the dual formula. Both libraries distinguish free variables, with
indices in a type `ξ`, and bound variables. In Foundation the bound variables are counted from the
innermost quantifier, and in Mathlib from the outermost one.

* `PA.toTerm` translates the terms of Foundation, and `PA.toFormula` the formulas. The formula
  `PA.toFormula φ true` has the same meaning as `φ`, and `PA.toFormula φ false` has the same meaning
  as the negation of `φ` (`PA.realize_toFormula_true`, `PA.realize_toFormula_false`).
* `PA.toTerm_surjective`, `PA.toFormula_surjective`: every formula of Mathlib is the translation of
  a formula of Foundation. So there is no need for a translation in the other direction.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open FFL.FirstOrder (Semiterm Semiformula)
open FFL (ORingStructure)

namespace PA

variable {ξ : Type*} {n : ℕ}

/-! ### Terms -/

/-- The function symbols. -/
def toFunc : {k : ℕ} → (ℒₒᵣ).Func k → Func k
  | _, .zero => .zero
  | _, .one => .one
  | _, .add => .add
  | _, .mul => .mul

/-- The translation of terms. The bound variables are counted from the other end. -/
def toTerm : Semiterm ℒₒᵣ ξ n → lang.Term (ξ ⊕ Fin n)
  | .bvar i => .var (.inr i.rev)
  | .fvar x => .var (.inl x)
  | .func f v => .func (toFunc f) fun i => toTerm (v i)

theorem toTerm_surjective : Function.Surjective (toTerm : Semiterm ℒₒᵣ ξ n → _) := by
  intro t
  induction t with
  | var x =>
    obtain x | i := x
    · exact ⟨.fvar x, rfl⟩
    · exact ⟨.bvar i.rev, by simp [toTerm]⟩
  | func f v ih =>
    choose w hw using ih
    cases f with
    | zero => exact ⟨.func .zero w, by simp [toTerm, toFunc, hw]⟩
    | one => exact ⟨.func .one w, by simp [toTerm, toFunc, hw]⟩
    | add => exact ⟨.func .add w, by simp [toTerm, toFunc, hw]⟩
    | mul => exact ⟨.func .mul w, by simp [toTerm, toFunc, hw]⟩

section

variable {M : Type*} [ORingStructure M]

/-- The translation of a term has the same value. -/
theorem realize_toTerm (t : Semiterm ℒₒᵣ ξ n) (a : ξ → M) (e : Fin n → M) :
    (toTerm t).realize (Sum.elim a (e ∘ Fin.rev)) = t.val e a := by
  induction t with
  | bvar i => simp [toTerm]
  | fvar x => simp [toTerm]
  | func f v ih =>
    rw [toTerm, Term.realize_func]
    simp only [ih]
    cases f <;> rfl

end

/-! ### Formulas -/

/-- An atomic formula. -/
def atom : {k : ℕ} → (ℒₒᵣ).Rel k → (Fin k → Semiterm ℒₒᵣ ξ n) → lang.BoundedFormula ξ n
  | _, .eq, v => .equal (toTerm (v 0)) (toTerm (v 1))
  | _, .lt, v => .rel .lt fun i => toTerm (v i)

/-- The formula `χ` if `b = s`, and its negation if not. -/
def signed (b s : Bool) (χ : lang.BoundedFormula ξ n) : lang.BoundedFormula ξ n :=
  if b = s then χ else χ.imp .falsum

/-- The translation of formulas. If `b` is `true`, then `toFormula φ b` has the same meaning as `φ`,
and if `b` is `false`, then it has the same meaning as the negation of `φ`. -/
def toFormula : {n : ℕ} → Semiformula ℒₒᵣ ξ n → Bool → lang.BoundedFormula ξ n
  | _, .rel R v, b => signed b true (atom R v)
  | _, .nrel R v, b => signed b false (atom R v)
  | _, .verum, b => signed b false .falsum
  | _, .falsum, b => signed b true .falsum
  | _, .and φ ψ, b => signed b false ((toFormula φ true).imp (toFormula ψ false))
  | _, .or φ ψ, b => signed b true ((toFormula φ false).imp (toFormula ψ true))
  | _, .all φ, b => signed b true (toFormula φ true).all
  | _, .exs φ, b => signed b false (toFormula φ false).all

theorem signed_self (b : Bool) (χ : lang.BoundedFormula ξ n) : signed b b χ = χ := by
  simp [signed]

theorem atom_eq_surjective (t₁ t₂ : lang.Term (ξ ⊕ Fin n)) :
    ∃ v : Fin 2 → Semiterm ℒₒᵣ ξ n, atom .eq v = .equal t₁ t₂ := by
  obtain ⟨s₁, rfl⟩ := toTerm_surjective t₁
  obtain ⟨s₂, rfl⟩ := toTerm_surjective t₂
  exact ⟨![s₁, s₂], rfl⟩

theorem atom_lt_surjective (t : Fin 2 → lang.Term (ξ ⊕ Fin n)) :
    ∃ v : Fin 2 → Semiterm ℒₒᵣ ξ n, atom .lt v = .rel .lt t := by
  choose v hv using fun i => toTerm_surjective (t i)
  exact ⟨v, by simp [atom, hv]⟩

/-- Every formula of Mathlib is the translation of a formula of Foundation, with both signs. -/
theorem exists_toFormula_eq (χ : lang.BoundedFormula ξ n) :
    ∀ b : Bool, ∃ φ : Semiformula ℒₒᵣ ξ n, toFormula φ b = χ := by
  induction χ with
  | falsum =>
    rintro (_ | _)
    · exact ⟨.verum, signed_self _ _⟩
    · exact ⟨.falsum, signed_self _ _⟩
  | equal t₁ t₂ =>
    obtain ⟨v, hv⟩ := atom_eq_surjective t₁ t₂
    rintro (_ | _)
    · exact ⟨.nrel .eq v, (signed_self _ _).trans hv⟩
    · exact ⟨.rel .eq v, (signed_self _ _).trans hv⟩
  | rel R t =>
    cases R
    obtain ⟨v, hv⟩ := atom_lt_surjective t
    rintro (_ | _)
    · exact ⟨.nrel .lt v, (signed_self _ _).trans hv⟩
    · exact ⟨.rel .lt v, (signed_self _ _).trans hv⟩
  | imp χ₁ χ₂ ih₁ ih₂ =>
    rintro (_ | _)
    · obtain ⟨φ₁, h₁⟩ := ih₁ true
      obtain ⟨φ₂, h₂⟩ := ih₂ false
      exact ⟨.and φ₁ φ₂, by rw [toFormula, h₁, h₂, signed_self]⟩
    · obtain ⟨φ₁, h₁⟩ := ih₁ false
      obtain ⟨φ₂, h₂⟩ := ih₂ true
      exact ⟨.or φ₁ φ₂, by rw [toFormula, h₁, h₂, signed_self]⟩
  | all χ ih =>
    rintro (_ | _)
    · obtain ⟨φ, h⟩ := ih false
      exact ⟨.exs φ, by rw [toFormula, h, signed_self]⟩
    · obtain ⟨φ, h⟩ := ih true
      exact ⟨.all φ, by rw [toFormula, h, signed_self]⟩

theorem toFormula_surjective :
    Function.Surjective fun φ : Semiformula ℒₒᵣ ξ n => toFormula φ true :=
  fun χ => exists_toFormula_eq χ true

section

variable {M : Type*} [ORingStructure M]

theorem realize_signed (b s : Bool) (χ : lang.BoundedFormula ξ n) (a : ξ → M) (x : Fin n → M) :
    (signed b s χ).Realize a x ↔ (χ.Realize a x ↔ b = s) := by
  unfold signed
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    exact Iff.rfl

theorem realize_atom {k : ℕ} (R : (ℒₒᵣ).Rel k) (v : Fin k → Semiterm ℒₒᵣ ξ n) (a : ξ → M)
    (e : Fin n → M) :
    (atom R v).Realize a (e ∘ Fin.rev) ↔ (Semiformula.rel R v).Eval e a := by
  cases R with
  | eq =>
    refine Iff.trans ?_ Semiformula.eval_rel.symm
    simp only [atom, BoundedFormula.Realize, realize_toTerm]
    exact Iff.rfl
  | lt =>
    refine Iff.trans ?_ Semiformula.eval_rel.symm
    simp only [atom, BoundedFormula.Realize, realize_toTerm]
    exact Iff.rfl

omit [ORingStructure M] in
/-- A tuple with one more entry, counted from the two ends. -/
theorem vecCons_comp_rev (x : M) (e : Fin n → M) :
    (Matrix.vecCons x e : Fin (n + 1) → M) ∘ Fin.rev = Fin.snoc (e ∘ Fin.rev) x := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.rev_castSucc]

/-- **Satisfaction.** The translation is satisfied by the same tuples: with the sign `true` it has
the meaning of `φ`, and with the sign `false` that of the negation of `φ`. -/
theorem realize_toFormula {n : ℕ} (φ : Semiformula ℒₒᵣ ξ n) (b : Bool) (a : ξ → M)
    (e : Fin n → M) : (toFormula φ b).Realize a (e ∘ Fin.rev) ↔ (φ.Eval e a ↔ b = true) := by
  induction φ generalizing b with
  | verum =>
    have h : (Semiformula.verum : Semiformula ℒₒᵣ ξ _).Eval e a := trivial
    cases b <;> simp [toFormula, realize_signed, BoundedFormula.Realize, h]
  | falsum =>
    have h : ¬(Semiformula.falsum : Semiformula ℒₒᵣ ξ _).Eval e a := id
    cases b <;> simp [toFormula, realize_signed, BoundedFormula.Realize, h]
  | rel R v => cases b <;> simp [toFormula, realize_signed, realize_atom]
  | nrel R v => cases b <;> simp [toFormula, realize_signed, realize_atom]
  | and φ ψ ih₁ ih₂ =>
    have h : (Semiformula.and φ ψ).Eval e a ↔ φ.Eval e a ∧ ψ.Eval e a := Iff.rfl
    cases b <;> simp [toFormula, realize_signed, ih₁, ih₂, h]
  | or φ ψ ih₁ ih₂ =>
    have h : (Semiformula.or φ ψ).Eval e a ↔ φ.Eval e a ∨ ψ.Eval e a := Iff.rfl
    cases b <;> simp [toFormula, realize_signed, ih₁, ih₂, h, or_iff_not_imp_left]
  | all φ ih =>
    have h : (Semiformula.all φ).Eval e a ↔ ∀ x, φ.Eval (Matrix.vecCons x e) a := Iff.rfl
    cases b <;> simp [toFormula, realize_signed, ← vecCons_comp_rev, ih, h]
  | exs φ ih =>
    have h : (Semiformula.exs φ).Eval e a ↔ ∃ x, φ.Eval (Matrix.vecCons x e) a := Iff.rfl
    cases b <;> simp [toFormula, realize_signed, ← vecCons_comp_rev, ih, h]

theorem realize_toFormula_true {n : ℕ} (φ : Semiformula ℒₒᵣ ξ n) (a : ξ → M) (e : Fin n → M) :
    (toFormula φ true).Realize a (e ∘ Fin.rev) ↔ φ.Eval e a := by
  simp [realize_toFormula]

theorem realize_toFormula_false {n : ℕ} (φ : Semiformula ℒₒᵣ ξ n) (a : ξ → M) (e : Fin n → M) :
    (toFormula φ false).Realize a (e ∘ Fin.rev) ↔ ¬φ.Eval e a := by
  simp [realize_toFormula]

end

end PA
