module

public import Formalized.P0095.DefTools
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.ModelTheory.Complexity
import PaperLib.FieldTheory.IsAlgClosed.QuantifierElimination

/-!
# P0095: algebraically closed fields are minimal

This file is a check of the definition `FirstOrder.Language.IsMinimal`, and the main theorem does
not need it. It proves the converse of the main theorem in `Formalized.P0095`: every algebraically
closed field is minimal (`P0095.isMinimal_of_isAlgClosed`). So the hypothesis of the main theorem
can be satisfied, and the infinite minimal fields are exactly the algebraically closed fields.

This is well known. The theory of algebraically closed fields has quantifier elimination, so every
subset of an algebraically closed field `K` that is definable with parameters is given by a
quantifier-free formula. Such a formula is a Boolean combination of polynomial equations in one
variable, and the set of solutions of such an equation is finite or all of `K`.

Quantifier elimination is taken from PaperLib
(<https://github.com/google-deepmind/formal-papers>,
`FieldTheory/IsAlgClosed/QuantifierElimination`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Polynomial

universe u

namespace P0095

variable {K : Type u} [Field K] [CompatibleRing K]

/-- If the variables of a term of the language of rings are polynomials in `x`, then the value of
the term is a polynomial in `x`. -/
theorem exists_eval_eq_realize {ι : Type*} (t : Language.ring.Term ι) {v : K → ι → K}
    (hv : ∀ i, ∃ p : K[X], ∀ x, p.eval x = v x i) :
    ∃ p : K[X], ∀ x, p.eval x = t.realize (v x) := by
  induction t with
  | var i => exact hv i
  | func f ts ih =>
    choose p hp using ih
    cases f with
    | add => exact ⟨p 0 + p 1, fun x => by simp [Term.realize, CompatibleRing.funMap_add, hp]⟩
    | mul => exact ⟨p 0 * p 1, fun x => by simp [Term.realize, CompatibleRing.funMap_mul, hp]⟩
    | neg => exact ⟨-p 0, fun x => by simp [Term.realize, CompatibleRing.funMap_neg, hp]⟩
    | zero => exact ⟨0, fun x => by simp [Term.realize, CompatibleRing.funMap_zero]⟩
    | one => exact ⟨1, fun x => by simp [Term.realize, CompatibleRing.funMap_one]⟩

/-- In every field, a quantifier-free formula in one variable `x`, with parameters, defines a finite
or a cofinite set. Here the variables of the formula are more generally polynomials in `x`. -/
theorem finite_or_finite_compl_of_isQF {ι : Type*} {n : ℕ} {φ : Language.ring.BoundedFormula ι n}
    (hφ : φ.IsQF) {v : K → ι → K} {w : K → Fin n → K}
    (hv : ∀ i, ∃ p : K[X], ∀ x, p.eval x = v x i) (hw : ∀ i, ∃ p : K[X], ∀ x, p.eval x = w x i) :
    {x | φ.Realize (v x) (w x)}.Finite ∨ {x | ¬φ.Realize (v x) (w x)}.Finite := by
  induction hφ with
  | falsum => exact Or.inl (by simp [BoundedFormula.Realize])
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      have hvw (i : ι ⊕ Fin n) : ∃ p : K[X], ∀ x, p.eval x = Sum.elim (v x) (w x) i :=
        i.rec hv hw
      obtain ⟨p₁, hp₁⟩ := exists_eval_eq_realize t₁ hvw
      obtain ⟨p₂, hp₂⟩ := exists_eval_eq_realize t₂ hvw
      simp only [BoundedFormula.realize_bdEqual, ← hp₁, ← hp₂]
      by_cases hp : p₁ = p₂
      · exact Or.inr (by simp [hp])
      · refine Or.inl ((finite_setOfPred_isRoot (sub_ne_zero.2 hp)).subset fun x hx => ?_)
        simpa [sub_eq_zero] using hx
    | rel R => exact R.elim
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_imp]
    rcases ih₁ with ih₁ | ih₁
    · exact Or.inr (ih₁.subset fun x hx => (Classical.not_imp.1 hx).1)
    · rcases ih₂ with ih₂ | ih₂
      · refine Or.inl ((ih₁.union ih₂).subset fun x hx => ?_)
        by_cases h : φ₁.Realize (v x) (w x)
        · exact Or.inr (hx h)
        · exact Or.inl h
      · exact Or.inr (ih₂.subset fun x hx => (Classical.not_imp.1 hx).2)

/-- Every algebraically closed field is minimal. -/
theorem isMinimal_of_isAlgClosed (K : Type u) [Field K] [CompatibleRing K] [IsAlgClosed K] :
    Language.ring.IsMinimal K := by
  refine ⟨inferInstance, fun D hD => ?_⟩
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hD
  obtain ⟨ψ, hψ, hφψ⟩ := (IsAlgClosed.hasQuantifierElimination K).exists_isQF φ
  have hD : D = {x : K | ψ.Realize (Sum.elim Subtype.val fun _ => x) default} :=
    Set.ext fun x => (Set.ext_iff.1 hφ fun _ => x).trans (hφψ _ _)
  rw [hD]
  refine finite_or_finite_compl_of_isQF hψ (Sum.rec (fun a => ?_) fun i => ?_) fun i => i.elim0
  · exact ⟨C a, by simp⟩
  · exact ⟨X, by simp⟩

end P0095
