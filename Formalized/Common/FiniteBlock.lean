module

public import Mathlib.ModelTheory.Complexity
import Formalized.Vendor.TauCeti.ModelTheory.Supplement
import Mathlib.Data.Finset.Sum

/-!
# Formulas with a large block of variables

* `FirstOrder.Language.Formula.exists_fin_realize_iff`: only finitely many variables of a block of
  variables occur in a formula.
-/

@[expose] public section

namespace FirstOrder.Language

variable {L : Language} {α β : Type*}

/-- A formula contains only finitely many of the variables of a block `y` of variables. -/
theorem Formula.exists_fin_realize_iff (φ : L.Formula (α ⊕ β)) :
    ∃ (n : ℕ) (r : Fin n → β) (ψ : L.Formula (α ⊕ Fin n)), (φ.IsQF → ψ.IsQF) ∧
      ∀ (M : Type*) [L.Structure M] (x : α → M) (y : β → M),
        φ.Realize (Sum.elim x y) ↔ ψ.Realize (Sum.elim x (y ∘ r)) := by
  classical
  let s : Finset β := φ.freeVarFinset.toRight
  let f : φ.freeVarFinset → α ⊕ Fin s.card
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr b, hb⟩ => .inr (s.equivFin ⟨b, Finset.mem_toRight.2 hb⟩)
  refine ⟨s.card, fun i => (s.equivFin.symm i : β), φ.restrictFreeVar f,
    fun h => h.restrictFreeVar f, fun M _ x y => ?_⟩
  refine (BoundedFormula.realize_restrictFreeVar (Sum.elim x y) ?_).symm
  rintro ⟨a | b, hb⟩
  · rfl
  · simp [f]

end FirstOrder.Language
