module

public import Formalized.P0160.MainEstimate.Vertical

/-!
# A simultaneous bound at the Gauss places

A finite family of functions on a curve is bounded at every Gauss place by a single tuple
of elements of the ground field. We use a common denominator, then divide the reduced
coefficients of the numerators by one nonzero reduced coefficient of the denominator.
-/

@[expose] public section

open Polynomial

namespace P0160

variable {L : Type*} [Field L] {F : Subfield L} {t z : L} {G : Polynomial (Polynomial L)}

/-- A nonzero value of a polynomial has a nonzero reduced coefficient. -/
theorem exists_redCoeff_ne_zero (hG : G.Monic) (hGz : aevalAeval t z G = 0)
    {Q : Polynomial (Polynomial L)} (hQ : aevalAeval t z Q ≠ 0) :
    ∃ (k : ℕ) (l : Fin G.natDegree), redCoeff G Q (k, l) ≠ 0 := by
  obtain ⟨D, hD⟩ := exists_degree_bound G fun _ : Unit => Q
  by_contra! h
  refine hQ ?_
  rw [aevalAeval_eq_sum_redCoeff hG hGz Q (hD ())]
  exact Finset.sum_eq_zero fun ν _ => by rw [h ν.1 ν.2, map_zero, zero_mul]

/-- A tuple over the coefficient field that dominates all the given functions, independently
of the Gauss place. Its first entry is `1`. -/
theorem exists_gauss_tuple (hG : G.Monic) (hGF : G ∈ polyRing F.toSubring)
    (hGz : aevalAeval t z G = 0) {α : Type*} [Finite α] {g : α → L}
    (hg : ∀ i, g i ∈ Subfield.closure ((F : Set L) ∪ {t, z})) :
    ∃ (n : ℕ) (c : Option (Fin n) → L), c none = 1 ∧ (∀ j, c j ∈ F) ∧
      ∀ (v : AbsoluteValue L ℝ), GaussPlace v F t z G → ∀ i, v (g i) ≤ ⨆ j, v (c j) := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨Q, hQ, hQ0, P, hP⟩ := exists_poly_denominator hg
  obtain ⟨k, l, hkl⟩ := exists_redCoeff_ne_zero hG hGz hQ0
  obtain ⟨D, hD⟩ := exists_degree_bound G P
  let A := α × Fin D × Fin G.natDegree
  let e := Fintype.equivFin A
  let r := redCoeff G Q (k, l)
  let f (p : A) := redCoeff G (P p.1) (p.2.1, p.2.2) / r
  let c (j : Option (Fin (Fintype.card A))) := j.elim 1 fun j => f (e.symm j)
  refine ⟨_, c, rfl, ?_, fun v hv i => ?_⟩
  · have hr : r ∈ F := redCoeff_mem hG hGF hQ _
    have hf (p : A) : f p ∈ F :=
      div_mem (redCoeff_mem hG hGF (hP p.1).1 _) hr
    rintro (_ | j)
    · exact one_mem _
    · exact hf _
  · let B := ⨆ j, v (c j)
    have hB : 0 ≤ B := Real.iSup_nonneg fun _ => v.nonneg _
    have h1 : v r ≤ v (aevalAeval t z Q) := hv.abv_redCoeff_le_abv hG hGF hGz hQ k l
    refine le_of_mul_le_mul_left ?_ (v.pos hQ0)
    rw [← map_mul, ← (hP i).2]
    refine hv.abv_le_of_redCoeff_le hG hGz (hD i) (mul_nonneg (v.nonneg _) hB) fun ν => ?_
    have h2 : v (redCoeff G (P i) (ν.1, ν.2) / r) ≤ B := by
      have h3 := le_iSup_of_finite (fun j => v (c j)) (some (e (i, ν)))
      simpa [c, f] using h3
    rw [map_div₀, div_le_iff₀ (v.pos hkl)] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_left h1 hB).trans_eq (mul_comm _ _))

end P0160
