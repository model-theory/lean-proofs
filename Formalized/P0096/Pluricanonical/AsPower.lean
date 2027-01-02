module

public import Formalized.P0096.Pluricanonical.CopiesFree
public import Formalized.Vendor.ABC.Lib.Field.LinearDisjointness.FibrePower

@[expose] public section

/-! # Comparing the two notions of an independent fibre power -/

open IntermediateField FunctionField

namespace P0096.AbcBridge

variable {F E L : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]

theorem as_fibre_power {m : ℕ} (σ : Fin m → E →ₐ[F] L)
    (hs : ⨆ i, (σ i).fieldRange = ⊤)
    (hd : ∀ i, (σ i).fieldRange.LinearDisjoint
      ↥(⨆ l : Fin m, ⨆ _ : l < i, (σ l).fieldRange)) : IsFibrePower F σ := by
  constructor
  · rw [iSup_eq_adjoin] at hs
    exact hs
  intro ι z hz
  exact indep_copies hz.1 σ hd

end P0096.AbcBridge
