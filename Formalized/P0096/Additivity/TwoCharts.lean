module

public import Formalized.P0096.Additivity.Parameter

/-! # A common numerator on the two charts of the parameter line -/

@[expose] public section
noncomputable section

open Polynomial

namespace P0096.Cover

variable {Ω : Type} [Field Ω] [CharZero Ω] {F M E : Subfield Ω} {x : Ω}
  {d m : ℕ} {δ : Fin d → Ω → Ω} {t : Fin d → Ω}

/-- A single scalar clears the family above the finite chart. At infinity
an extra inverse power suffices. The bound is independent of the valuation. -/
theorem clear_two_charts (hx : x ≠ 0) (hM : M = F ⊔ Subfield.closure {x})
    (hFG : ∃ S : Finset Ω, E = M ⊔ Subfield.closure S)
    (hC : Coord M E t δ)
    {ι : Type} [Finite ι] (g : ι → Ω) (hg : ∀ i, RegForm M E δ m (g i)) :
    ∃ c ∈ M, c ≠ 0 ∧ ∃ n : ℕ, ∀ V : Subring Ω, IsValRing E V →
      (∀ z ∈ F, z ∈ V) → ∀ i, (x ∈ V → At V δ m (c * g i)) ∧
        (x⁻¹ ∈ V → At V δ m (x⁻¹ ^ n * (c * g i))) := by
  obtain ⟨p,hp0,hp⟩ := clear_polynomial hM hFG hC g hg
  obtain ⟨q,hq0,hq⟩ := clear_polynomial (hM.trans parameter_inv.symm) hFG hC g hg
  let c := aeval x p * (x ^ q.natDegree * aeval x⁻¹ q)
  have hc : c ∈ M := by
    have hxM : x ∈ M := hM ▸ mem_sup_closure rfl
    have hpM : aeval x p ∈ M := hM ▸ aeval_mem_sup p
    have hqM : aeval x⁻¹ q ∈ M := (hM.trans parameter_inv.symm) ▸ aeval_mem_sup q
    exact M.mul_mem hpM (M.mul_mem (M.pow_mem hxM _) hqM)
  refine ⟨c,hc,mul_ne_zero hp0 (mul_ne_zero (pow_ne_zero _ hx) hq0),
    p.natDegree+q.natDegree, ?_⟩
  intro V hV hF i
  constructor
  · intro h
    have he : x ^ q.natDegree * aeval x⁻¹ q ∈ V := by
      simpa only [inv_inv] using aeval_at_inverse (x := x⁻¹) hF
        (by rwa [inv_inv]) (inv_ne_zero hx) q
    have h' := (hp V hV hF h i).left_mul he
    convert h' using 1
    unfold c
    ring
  · intro h
    have h' := (hq V hV hF h i).left_mul (aeval_at_inverse hF h hx p)
    convert h' using 1
    unfold c
    rw [pow_add]
    have ht : x⁻¹ ^ q.natDegree * x ^ q.natDegree = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
    linear_combination (x⁻¹ ^ p.natDegree * aeval x p * aeval x⁻¹ q * g i) * ht

end P0096.Cover
