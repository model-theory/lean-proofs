module

public import Formalized.P0096.Bridge

/-! # Passing additivity for subfields to the original tower of fields -/

@[expose] public section

namespace P0096.ArcCover

/-- It suffices to work inside the top field of the given tower. -/
theorem additivity_of_top
    (h : ∀ {Ω : Type} [Field Ω] [CharZero Ω] {F E : Subfield Ω},
      IsGeneralType F E → IsGeneralType E ⊤ → IsGeneralType F ⊤) : P0096.Additivity := by
  intro k E L _ _ _ _ _ _ _ _ _ hE hL
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hE' := (generalType_iff (F := k) (E := E) (algebraMap E L)).1 hE
  rw [← IsScalarTower.algebraMap_eq k E L] at hE'
  rw [generalType_iff_top] at hL ⊢
  exact h hE' hL

/-- Additivity in ambient subfields implies additivity for general extensions. -/
theorem additivity_of_subfield
    (h : ∀ {Ω : Type} [Field Ω] [CharZero Ω] {F E L : Subfield Ω},
      IsGeneralType F E → IsGeneralType E L → IsGeneralType F L) : P0096.Additivity :=
  additivity_of_top fun hE hL ↦ h hE hL

end P0096.ArcCover
