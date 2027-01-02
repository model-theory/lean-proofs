module

public import Formalized.P0096.Pluricanonical.PointedRecovery
public import Formalized.P0096.Pluricanonical.MarkedCriterion

@[expose] public section

/-! # The absolute image and rational recovery at a common arity -/

namespace P0096.FrameDegree
open Set IntermediateField FunctionField Shafarevich

/-- The number of copies simultaneously meets the geometric and the
field-theoretic thresholds. It is independent of L and of the chosen
embeddings of R into L. -/
theorem exists_pointed_image {K R : Type} [Field K] [Field R] [Algebra K R]
    [CharZero K] [IsIntegrallyClosedIn K R]
    {q s n r p : ℕ} {ξ : Fin r → R} {z : Fin n → R}
    {τ : Fin p → K} {σ : GrowthScale} {b : Finset K}
    (h : HasModuli σ s q b ξ (range τ) z)
    (hτ : AlgebraicIndependent ℚ τ) (hσ : σ.Absorbs id) :
    HasMarkedImage K R := by
  refine marked_image_of_big h.pos h.adjoin_eq_top h.one_mem h.linearIndependent h.fibre
    (range τ) (σ (s + 200)) ?_
  intro m hm L _ _ _ ε hε
  have hbig := h.fibre_power_dominates_generalType (E := K) hε hτ hσ
    (by simpa only [Fintype.card_fin] using hm)
  rw [Fintype.card_fin] at hbig
  exact hbig

end P0096.FrameDegree
