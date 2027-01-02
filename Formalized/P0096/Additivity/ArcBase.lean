module

public import Formalized.P0096.Bridge
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Arc.LogCanonicalTensors

/-! # Places and homogeneous coordinates for the arc criterion -/

@[expose] public section

namespace P0096.ArcCover

variable {Ω : Type} [Field Ω]

abbrev Places (F : Subfield Ω) := {O : ValuationSubring Ω // ∀ x ∈ F, x ∈ O}

structure Height (F : Subfield Ω) (S : Finset Ω) where
  pivot : Places F → Ω
  mem (v) : pivot v ∈ S
  ne (v) : pivot v ≠ 0
  dvd (v) (x) (hx : x ∈ S) : x / pivot v ∈ v.val
  big {s : Set Ω} (hs : s.Finite) : ∃ n : ℕ, ∃ c : Ω, 0 < n ∧ c ≠ 0 ∧
    ∀ v, (pivot v)⁻¹ ^ n * c ∈ v.val ∧ ∀ z ∈ s, (pivot v)⁻¹ ^ n * c * z ∈ v.val

end P0096.ArcCover
