module

public import Formalized.P0096.Pluricanonical.PrimeModuli
public import Formalized.P0096.Pluricanonical.ScaleModel
public import Formalized.Vendor.ABC.Lib.Pluricanonical.Moduli.Small

@[expose] public section

/-!
# Existence of the independent moduli required for the fibre power theorem

Start with one big pluricanonical system on a regular function field.
The choice of the level, the coordinates and the moduli precedes the
choice of the number of marked points.
-/

open FunctionField Shafarevich Set

namespace P0096.AbcBridge

variable {K R : Type} [Field K] [CharZero K] [Field R] [Algebra K R] [IsIntegrallyClosedIn K R]

theorem exists_independent_moduli {l : ℕ}
    (big : HasBigPluricanonicalSystem K R l) (σ : GrowthScale) (hσ : σ.Absorbs (ack 4)) :
    ∃ (s q r n p : ℕ) (b : Finset K) (ξ : Fin r → R) (z : Fin n → R) (τ : Fin p → K),
      HasModuli σ s q b ξ (range τ) z ∧ AlgebraicIndependent ℚ τ := by
  obtain ⟨Y,b,X,s,hX,hl⟩ := exists_scale_model K R big.fg σ l
  obtain ⟨m,r,ξ,point⟩ := hX.exists_isSmallPluricanonicalPoint hσ big hl
  obtain ⟨T,z,hT,-⟩ := point.exists_hasModuli hσ.id_of_ack
  obtain ⟨u,p,τ,le,hi,hsub,root⟩ := exists_prime_parameters σ (s + 1470 + 500)
    (hT.finite_and_ncard_le hσ.id_of_ack).1
  exact ⟨_,m,r,X.n,p,b,ξ,z,τ,hT.of_subset hσ.id_of_ack hsub le root,hi⟩

end P0096.AbcBridge
