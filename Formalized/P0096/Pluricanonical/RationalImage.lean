module

public import Formalized.P0096.Pluricanonical.AbsoluteImage

@[expose] public section

/-! # Sufficiency of a pointed image over the rationals -/

open IntermediateField

namespace P0096.AbcBridge

/-- The arity can be chosen independently of the algebraically closed subfield
of constants. Only the relative function field is needed to find it. -/
def RationalImage : Prop :=
  ∀ (F E : Type) [Field F] [CharZero F] [Field E] [Algebra F E], GeneralType F E →
    ∃ m : ℕ, 2 ≤ m ∧ ∀ (L : Type) [Field L] [CharZero L] [Algebra F L]
      (σ : Fin m → E →ₐ[F] L), ⨆ i, (σ i).fieldRange = ⊤ →
        (∀ i, (σ i).fieldRange.LinearDisjoint ↥(⨆ l : Fin m, ⨆ _ : l < i, (σ l).fieldRange)) →
        ∃ W : IntermediateField ℚ L, GeneralType ℚ W ∧
          ∀ i j, ((σ i).fieldRange : Set L) ⊆ adjoin F ((W : Set L) ∪ (σ j).fieldRange)

theorem fiberedPowers_of_rationalImage (h : RationalImage) : FiberedPowers := by
  intro k F E _ _ _ _ _ _ _ _ hE
  have : CharZero F := Algebra.charZero_of_charZero k F
  obtain ⟨m,hm,hw⟩ := h F E hE
  refine ⟨m,hm,?_⟩
  intro L _ _ _ _ σ hs hd
  have : CharZero L := Algebra.charZero_of_charZero k L
  obtain ⟨W,hW,recov⟩ := hw L σ hs hd
  refine ⟨adjoin k (W : Set L),generalType_change_constants k W hW,?_⟩
  intro i j
  exact (recov i j).trans (adjoin.mono F _ _ (Set.union_subset_union_left _
    (subset_adjoin k (W : Set L))))

end P0096.AbcBridge
