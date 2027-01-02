module

public import Formalized.P0096.Additivity.DerivBasis
public import Formalized.P0096.Additivity.ArcBase

/-!
# Removing the logarithmic units in the arc bound
-/

@[expose] public section

namespace P0096.ArcCover

variable {Ω : Type} [Field Ω] [CharZero Ω] {F : Subfield Ω} {d : ℕ}
  {t y : Fin d → Ω} {δ D : Fin d → Ω → Ω}

/-- Convert the logarithmic determinant bound into a bound
in the original coordinate system. -/
theorem slope_normalize {v : Places F} (hC : Coord F ⊤ t δ) (hY : Coord F ⊤ y D)
    (hy : ∀ i, y i ≠ 0) (hmem : ∀ i, (y i)⁻¹ ∈ v.val) {p c : Ω} {a m : ℕ}
    (h : ((derivBasis hC).det (logDerivBasis hY hy) ^ a / p⁻¹) ^ m * c ∈ v.val) :
    (p / jac δ y ^ a) ^ m * c ∈ v.val := by
  let q := ∏ i, y i
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hy i
  have hqi : q⁻¹ ∈ v.val := by
    unfold q
    rw [← Finset.prod_inv_distrib]
    exact v.val.toSubring.prod_mem fun i _ ↦ hmem i
  have hj : jac D t = (jac δ y)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hC.jac_chain hY.der hY.mem, hY.jac_self]
  have he : q⁻¹ ^ a * ((derivBasis hC).det (logDerivBasis hY hy) ^ a / p⁻¹) =
      p / jac δ y ^ a := by
    rw [det_logDerivBasis hC hY hy, hj, div_inv_eq_mul, ← mul_assoc, ← mul_pow]
    change (q⁻¹ * (q * _)) ^ a * p = _
    rw [inv_mul_cancel_left₀ hq, inv_pow, div_eq_mul_inv, mul_comm]
  rw [← he, mul_pow, mul_assoc]
  exact mul_mem (pow_mem (pow_mem hqi a) m) h

end P0096.ArcCover
