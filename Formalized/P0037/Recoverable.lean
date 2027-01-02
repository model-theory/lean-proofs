module

public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Recovery from one extra value

The counting argument needs only this field-theoretic property of a polynomial map.
-/

@[expose] public section

universe w

namespace P0037

/-- An arbitrary finite tuple of nonzero inputs is rationally determined over any
infinite subfield by its images and one additional image of a nonzero input. -/
def Recoverable {F : Type w} [Field F] (f : F → F) : Prop :=
  ∀ A : Subfield F, Infinite A → ∀ (n : ℕ) (t : Fin n → F), (∀ i, t i ≠ 0) →
    ∃ u : F, u ≠ 0 ∧ ∀ S : Subfield F, A ≤ S →
      (∀ i, f (t i) ∈ S) → f u ∈ S → ∀ i, t i ∈ S

end P0037
