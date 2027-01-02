module

public import Formalized.P0096.Additivity.ArcBase
public import Formalized.P0096.Additivity.AllVal

/-!
# Common forms for a finite family of functions on a general type factor

For each valuation of the ambient field, restrict to the factor E and use
one differential basis there for the whole family of regular forms.
-/

@[expose] public section

namespace P0096.ArcCover

open P0096.RatioCriterion

variable {Ω : Type} [Field Ω] [CharZero Ω] {F E : Subfield Ω}

/-- With prescribed coordinates and any finite set of functions in E, a single
nonzero regular form clears their poles at every place of the ambient field. -/
theorem exists_frame_finset (hG : IsGeneralType F E)
    {d : ℕ} {t : Fin d → Ω} {δ : Fin d → Ω → Ω} (hC : Coord F E t δ)
    (S : Finset Ω) (hS : ∀ s ∈ S, s ∈ E) :
    ∃ (m : ℕ) (g : Ω), 0 < m ∧ g ≠ 0 ∧ RegForm F E δ m g ∧
      ∀ v : Places F, ∃ b ∈ v.val, ∃ u : Fin d → Ω,
        (∀ i, u i ∈ v.val ∧ u i ∈ E) ∧ g = b * jac δ u ^ m ∧ ∀ s ∈ S, b * s ∈ v.val := by
  obtain ⟨heff, halg⟩ := (isGeneralType_iff hC hG.1).mp hG
  have hQ : ∀ s ∈ S, s ∈ formQuot hC := fun s hs ↦
    mem_formQuot_of_isAlgebraic hC (hS s hs) (halg s (hS s hs))
  obtain ⟨m, hm, g, hg0, hg, hall⟩ := clear_finset hC heff S hQ
  refine ⟨m, g, hm, hg0, hg, fun v ↦ ?_⟩
  have hV : IsValRing ⊤ v.val.toSubring :=
    ⟨fun _ _ ↦ trivial, fun x _ ↦ v.val.mem_or_inv_mem x⟩
  obtain ⟨u, hu, hj, hreg⟩ := Cover.exists_regForm_frame hG.1 hC _
    (hV.inf (show E ≤ ⊤ from le_top)) (fun x hx ↦ ⟨v.property x hx, hC.le hx⟩)
  refine ⟨g / jac δ u ^ m, (hreg _ _ hg).1, u, hu,
    (div_mul_cancel₀ _ (pow_ne_zero m hj)).symm, fun s hs ↦ ?_⟩
  rw [div_mul_eq_mul_div]
  exact (hreg _ _ (hall s hs)).1

end P0096.ArcCover
