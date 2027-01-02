module

public import Formalized.P0096.Pluricanonical.PointedCore
public import Formalized.Vendor.ABC.Lib.Pluricanonical.FibrePower.Basic

@[expose] public section

/-!
# Rational recovery from the field of marked moduli

Use Cramer's rule on the pluricanonical image, followed by a count of
embeddings. Algebraic independence of the moduli is needed by the
geometric theorem, not by this recovery argument.
-/

namespace P0096.FrameDegree

open Set IntermediateField Matrix FunctionField Shafarevich Uniform

variable {K R L : Type} [Field K] [Field R] [Field L] [Algebra K R] [Algebra K L]
  [CharZero K] [CharZero L] [IsIntegrallyClosedIn K R]
  {m q s n r p : ℕ} {ε : Fin m → R →ₐ[K] L} {ξ : Fin r → R} {z : Fin n → R}
  {τ : Fin p → K} {σ : GrowthScale} {b : Finset K}

/-- The pointed-moduli field and any one point recover the entire tuple over K.
It suffices to use the cross-ratios and the copies of z inside this field. -/
theorem pointed_recovery (h : HasModuli σ s q b ξ (range τ) z)
    (hε : IsFibrePower K ε) (hs : ⨆ i, (ε i).fieldRange = ⊤)
    (hd : ∀ i, (ε i).fieldRange.LinearDisjoint
      ↥(⨆ l : Fin m, ⨆ _ : l < i, (ε l).fieldRange))
    (hr : 2 * r ≤ m) (many : Module.finrank (adjoin K (range z)) R ^ (2*r) ≤ m) :
    ∀ i l, ((ε i).fieldRange : Set L) ⊆ adjoin K
      ((pointedModuli ξ z τ ε : Set L) ∪ (ε l).fieldRange) := by
  exact pointed_core hε hs hd h.adjoin_eq_top h.one_mem h.linearIndependent
    h.fibre hr many (range τ)

end P0096.FrameDegree
