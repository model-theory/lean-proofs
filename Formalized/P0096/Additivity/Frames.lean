module

public import Formalized.P0096.Lang.RatioCriterion

/-!
# Regular forms with common denominator for the coordinates

A finitely generated extension in characteristic zero is of general type
exactly when one nonzero regular form of positive degree stays regular after
multiplication by each coordinate. This includes transcendence degree zero.
-/

@[expose] public section

open P0096.RatioCriterion

namespace P0096.Cover

variable {Ω : Type} [Field Ω] {F E : Subfield Ω} {d : ℕ}
  {t : Fin d → Ω} {δ : Fin d → Ω → Ω}

/-- Clear all the coordinates simultaneously, with a nonzero form even for an
empty coordinate family. -/
theorem exists_frame_of_coord [CharZero Ω] (hG : IsGeneralType F E) (hC : Coord F E t δ) :
    ∃ (m : ℕ) (g : Ω), 0 < m ∧ g ≠ 0 ∧ RegForm F E δ m g ∧
      ∀ j, RegForm F E δ m (g * t j) := by
  classical
  obtain ⟨heff, halg⟩ := (isGeneralType_iff hC hG.1).mp hG
  let S := Finset.univ.image t
  have hS : ∀ x ∈ S, x ∈ formQuot hC := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact mem_formQuot_of_isAlgebraic hC (hC.mem i) (halg _ (hC.mem i))
  obtain ⟨m, hm, g, hg0, hg, hgt⟩ := clear_finset hC heff S hS
  exact ⟨m, g, hm, hg0, hg, fun j ↦ hgt _ (Finset.mem_image_of_mem t (Finset.mem_univ j))⟩

/-- A general type extension admits coordinates and a common regular form. -/
theorem exists_frame [CharZero Ω] (hG : IsGeneralType F E) :
    ∃ (d : ℕ) (t : Fin d → Ω) (δ : Fin d → Ω → Ω) (m : ℕ) (g : Ω),
      Coord F E t δ ∧ 0 < m ∧ g ≠ 0 ∧ RegForm F E δ m g ∧
      ∀ j, RegForm F E δ m (g * t j) := by
  obtain ⟨d, t, δ, hC, _⟩ := hG.2
  obtain ⟨m, g, hm, hg0, hg, hgt⟩ := exists_frame_of_coord hG hC
  exact ⟨d, t, δ, m, g, hC, hm, hg0, hg, hgt⟩

/-- Each coordinate is a quotient in the same degree. Thus the extension is
algebraic over the field of ratios in that degree. -/
theorem isGeneralType_of_frame {m : ℕ} {g : Ω}
    (hFG : ∃ S : Finset Ω, E = F ⊔ Subfield.closure S) (hC : Coord F E t δ)
    (hm : 0 < m) (hg0 : g ≠ 0) (hg : RegForm F E δ m g)
    (hgt : ∀ j, RegForm F E δ m (g * t j)) : IsGeneralType F E := by
  have hle : F ⊔ Subfield.closure (Set.range t) ≤ formField F E δ m := by
    refine sup_closure_le.2 ⟨le_sup_left, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact mem_sup_closure ⟨g * t j, g, hgt j, hg, hg0, (mul_div_cancel_left₀ (t j) hg0).symm⟩
  exact ⟨hFG, d, t, δ, hC, m, hm, fun x hx ↦ isAlgebraic_mono hle (hC.alg x hx)⟩

end P0096.Cover
