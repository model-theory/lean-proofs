module

public import Formalized.P0096.Additivity.UniformClearing
public import Formalized.P0096.Additivity.AllVal

/-! # Relative forms over a parameter and its reciprocal -/

@[expose] public section
noncomputable section

open Polynomial

namespace P0096.Cover

variable {Ω : Type} [Field Ω] {F M E : Subfield Ω} {x : Ω}
  {d m : ℕ} {δ : Fin d → Ω → Ω} {t : Fin d → Ω}

theorem aeval_in_subring {V : Subring Ω} (hF : ∀ z ∈ F, z ∈ V) (hx : x ∈ V)
    (p : F[X]) : aeval x p ∈ V := by
  rw [aeval_eq_sum_range]
  exact V.sum_mem fun i _ => V.mul_mem (hF _ (p.coeff i).property) (V.pow_mem hx i)

theorem aeval_at_inverse {V : Subring Ω} (hF : ∀ z ∈ F, z ∈ V)
    (hx : x⁻¹ ∈ V) (hx0 : x ≠ 0) (p : F[X]) :
    x⁻¹ ^ p.natDegree * aeval x p ∈ V := by
  rw [aeval_eq_sum_range, Finset.mul_sum]
  refine V.sum_mem fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  change x⁻¹ ^ p.natDegree * ((p.coeff i : Ω) * x^i) ∈ V
  rw [← Nat.sub_add_cancel hi', pow_add, mul_assoc, mul_left_comm (x⁻¹^i), ← mul_pow,
    inv_mul_cancel₀ hx0,one_pow,mul_one]
  exact V.mul_mem (V.pow_mem hx (p.natDegree-i)) (hF _ (p.coeff i).property)

theorem parameter_inv :
    F ⊔ Subfield.closure {x⁻¹} = F ⊔ Subfield.closure {x} := by
  apply le_antisymm
  · exact sup_closure_le.mpr ⟨le_sup_left, Set.singleton_subset_iff.mpr
      (Subfield.inv_mem _ (mem_sup_closure rfl))⟩
  · refine sup_closure_le.mpr ⟨le_sup_left, Set.singleton_subset_iff.mpr ?_⟩
    simpa using Subfield.inv_mem (F ⊔ Subfield.closure {x⁻¹}) (mem_sup_closure rfl)

/-- A polynomial clears a finite family of relative regular forms uniformly. -/
theorem clear_polynomial [CharZero Ω]
    (hM : M = F ⊔ Subfield.closure {x})
    (hFG : ∃ S : Finset Ω, E = M ⊔ Subfield.closure S)
    (hC : Coord M E t δ)
    {ι : Type} [Finite ι] (g : ι → Ω) (hg : ∀ i, RegForm M E δ m (g i)) :
    ∃ p : F[X], aeval x p ≠ 0 ∧ ∀ V : Subring Ω, IsValRing E V →
      (∀ z ∈ F, z ∈ V) → x ∈ V → ∀ i, At V δ m (aeval x p * g i) := by
  subst M
  let B := (Algebra.adjoin F ({x} : Set Ω)).toSubring
  have hB : B ≤ (F ⊔ Subfield.closure {x}).toSubring := by
    intro y hy
    obtain ⟨p,rfl⟩ := (mem_adjoin_iff (M := F) (z := x)).mp hy
    exact aeval_mem_sup p
  have hfield : ∀ W : Subring Ω, B ≤ W → (∀ z ∈ B, z⁻¹ ∈ W) →
      ∀ z ∈ F ⊔ Subfield.closure {x}, z ∈ W := by
    intro W hw hi z hz
    obtain ⟨p,q,hq,he,-⟩ := exists_fraction hz
    have hA (p : F[X]) : aeval x p ∈ B := mem_adjoin_iff.mpr ⟨p,rfl⟩
    rw [(eq_div_iff hq).mpr he, div_eq_mul_inv]
    exact W.mul_mem (hw (hA p)) (hi _ (hA q))
  obtain ⟨b,hb,hb0,H⟩ := clear_family hC hB hfield g
    (fun W hw hf i => regForm_at_valuation hFG hC (hg i) W hw hf)
  obtain ⟨p,rfl⟩ := (mem_adjoin_iff (M := F) (z := x)).mp hb
  refine ⟨p,hb0,fun V hv hf hx => H V hv ?_⟩
  intro y hy
  obtain ⟨q,rfl⟩ := (mem_adjoin_iff (M := F) (z := x)).mp hy
  exact aeval_in_subring hf hx q

end P0096.Cover
