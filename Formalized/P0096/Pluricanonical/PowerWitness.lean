module

public import Formalized.P0096.Pluricanonical.AsPower
public import Formalized.P0096.Pluricanonical.ModelModuli
public import Formalized.P0096.Pluricanonical.MarkedImage
public import Formalized.P0096.Pluricanonical.RegularCopies

@[expose] public section

/-! # The pointed moduli image over the prime field -/

open FunctionField Set IntermediateField

namespace P0096.AbcBridge

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]

theorem exists_power_witness (big : IsOfLogGeneralType F E) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ (L : Type) [Field L] [CharZero L] [Algebra F L]
      (σ : Fin m → E →ₐ[F] L), ⨆ i, (σ i).fieldRange = ⊤ →
        (∀ i, (σ i).fieldRange.LinearDisjoint ↥(⨆ l : Fin m, ⨆ _ : l < i, (σ l).fieldRange)) →
        ∃ (W : IntermediateField ℚ L) (a : ℕ), 0 < a ∧ HasBigPluricanonicalSystem ℚ W a ∧
          ∀ i j, ((σ i).fieldRange : Set L) ⊆ adjoin F ((W : Set L) ∪ (σ j).fieldRange) := by
  classical
  by_cases h : IsIntegrallyClosedIn F E
  · obtain ⟨l,hl⟩ := big
    obtain ⟨s,q,r,n,p,b,ξ,z,τ,moduli,independent⟩ :=
      exists_independent_moduli hl Size.𝒮 Size.absorbs_ack
    obtain ⟨m,hm,witness⟩ :=
      FrameDegree.exists_pointed_image moduli independent Size.absorbs_id
    refine ⟨m,hm,?_⟩
    intro L _ _ _ σ hs hd
    exact witness L σ (as_fibre_power σ hs hd)
  · refine ⟨2,le_rfl,?_⟩
    intro L _ _ _ σ _ hd
    exact False.elim (h (regular_of_two_copies σ le_rfl hd))

end P0096.AbcBridge
