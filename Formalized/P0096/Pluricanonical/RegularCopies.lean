module

public import Mathlib

@[expose] public section

/-! # Two disjoint copies force relative algebraic closure -/

open IntermediateField

namespace P0096.AbcBridge

theorem regular_of_two_copies {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] {m : ℕ} (σ : Fin m → E →ₐ[F] L) (hm : 2 ≤ m)
    (hd : ∀ i, (σ i).fieldRange.LinearDisjoint
      ↥(⨆ l : Fin m, ⨆ _ : l < i, (σ l).fieldRange)) : IsIntegrallyClosedIn F E := by
  let C := algebraicClosure F E
  let i : Fin m := ⟨1, hm⟩
  let j : Fin m := ⟨0, by omega⟩
  let f := (σ i).comp C.val
  let g := (σ j).comp C.val
  have h : f.fieldRange.LinearDisjoint g.fieldRange := by
    refine (hd i).of_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · refine le_trans ?_ (le_iSup₂ (f := fun l (_ : l < i) ↦ (σ l).fieldRange)
        j (show j < i from Nat.zero_lt_succ _))
      rintro _ ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  have hC : C.LinearDisjoint C :=
    .of_isField (h.isField_of_isAlgebraic' (.inl inferInstance))
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap F E).injective, fun {x} hx => ?_⟩
  have hx' : x ∈ C := hx
  rw [hC.eq_bot_of_self] at hx'
  exact hx'

end P0096.AbcBridge
