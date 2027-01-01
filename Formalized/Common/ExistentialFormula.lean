module

public import Formalized.Vendor.TauCeti.ModelTheory.ModelCompleteness
import TauCeti.ModelTheory.Complexity

/-!
# Existential formulas in normal form

Every existential formula has the form `∃ y, θ(x, y)` with a quantifier-free formula `θ` and a
finite tuple `y` of variables. Over a model complete theory, this holds for all formulas.

## Main results

* `FirstOrder.Language.BoundedFormula.IsExistential.exists_isQF_realize_iff`: the normal form of an
  existential formula.
* `FirstOrder.Language.Theory.IsModelComplete.exists_isQF_realize_iff`: over a model complete
  theory, every formula has such a normal form.
-/

@[expose] public section

namespace FirstOrder.Language

variable {L : Language} {α β : Type*}

/-- An existential formula is `∃ y, θ(x, y)` with a quantifier-free formula `θ`. -/
theorem BoundedFormula.IsExistential.exists_isQF_realize_iff {φ : L.Formula α}
    (h : φ.IsExistential) : ∃ (m : ℕ) (θ : L.Formula (α ⊕ Fin m)), θ.IsQF ∧
      ∀ (M : Type*) [L.Structure M] (x : α → M),
        φ.Realize x ↔ ∃ y : Fin m → M, θ.Realize (Sum.elim x y) := by
  have key {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsExistential) :
      ∃ (m : ℕ) (ψ : L.BoundedFormula α m), ψ.IsQF ∧ φ.exs = ψ.exs := by
    induction h with
    | of_isQF h => exact ⟨_, _, h, rfl⟩
    | ex _ ih => exact ih
  obtain ⟨m, ψ, hψ, h⟩ := key h
  refine ⟨m, ψ.toFormula, hψ.toFormula, fun M _ x => ?_⟩
  rw [show φ = ψ.exs from h, realize_exs]
  exact exists_congr fun y => (realize_toFormula ψ (Sum.elim x y)).symm

/-- **Existential normal forms in model complete theories.** If `T` is model complete, then every
formula is equivalent over `T` to a formula `∃ y, θ(x, y)` with a quantifier-free formula `θ`. -/
theorem Theory.IsModelComplete.exists_isQF_realize_iff {T : L.Theory} (hT : T.IsModelComplete)
    (φ : L.Formula α) : ∃ (m : ℕ) (θ : L.Formula (α ⊕ Fin m)), θ.IsQF ∧
      ∀ (M : Type*) [L.Structure M] [Nonempty M] [M ⊨ T] (x : α → M),
        φ.Realize x ↔ ∃ y : Fin m → M, θ.Realize (Sum.elim x y) := by
  obtain ⟨ψ, hψ, hφψ⟩ := hT.exists_isExistential φ
  obtain ⟨m, θ, hθ, h⟩ := hψ.exists_isQF_realize_iff
  exact ⟨m, θ, hθ, fun M _ _ _ x => hφψ.realize_iff.trans (h M x)⟩

end FirstOrder.Language
