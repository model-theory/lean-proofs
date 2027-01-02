module

public import Formalized.P0096.Additivity.ArcSlope
public import Formalized.P0096.Additivity.ArcConclusion

/-! # A function-field criterion via a positive cotangent tensor -/

@[expose] public section

namespace P0096.ArcCover

variable {Ω : Type} [Field Ω] [CharZero Ω] {F : Subfield Ω} {S : Finset Ω} {r : ℕ}

/-- A single nonzero tensor which clears the poles of a set of field
generators suffices, by the arc inequality with no boundary. -/
theorem generalType_of_tensor (h1 : 1 ∈ S) (hgen : (⊤ : Subfield Ω) = F ⊔ Subfield.closure S)
    {T : MultilinearMap (RingHom.id Ω) (fun _ : Fin r => Derivation F Ω Ω) Ω}
    (hT : T ≠ 0) (hb : Bounded F S T) : IsGeneralType F ⊤ := by
  obtain ⟨d,t,δ,hC⟩ := exists_coord_of_fg le_top ⟨S,hgen⟩
  obtain ⟨H⟩ := exists_height F S h1 hgen
  obtain ⟨m,c,hm,hc,h⟩ := slope_of_tensor h1 hgen hC H hT hb
  exact generalType_of_slope hgen hC H (Nat.succ_pos _) hm hc h

end P0096.ArcCover
