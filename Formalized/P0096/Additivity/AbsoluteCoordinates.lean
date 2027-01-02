module

public import Formalized.P0096.Bridge

/-! # Adding one parameter to a system of coordinates -/

@[expose] public section

namespace P0096.Cover

variable {Ω : Type} [Field Ω] {F M L : Subfield Ω} {d e : ℕ} {x u : Ω}
  {t : Fin d → Ω}

section
variable {δ : Fin (e+1) → Ω → Ω}

/-- Scaling only the first column of a Jacobian determinant. -/
theorem jac_cons_scaled {a : Ω} (h : ∀ i, δ i u = a * δ i x) (v : Fin e → Ω) :
    jac δ (Fin.cons u v : Fin (e + 1) → Ω) =
      a * jac δ (Fin.cons x v : Fin (e + 1) → Ω) := by
  let w : Fin (e+1) → Ω := Fin.cons a (fun _ ↦ 1)
  let A := Matrix.of fun i j ↦ δ i ((Fin.cons x v : Fin (e+1) → Ω) j)
  have eq : (Matrix.of fun i j ↦ δ i ((Fin.cons u v : Fin (e+1) → Ω) j)) =
      Matrix.of fun i j ↦ w j * A i j := by
    ext i j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simpa only [Matrix.of_apply, A, w, Fin.cons_zero] using h i
    · simp [A, w]
  rw [jac, jac, eq, Matrix.det_mul_row, Fin.prod_univ_succ]
  simp [w, A]

end

variable [CharZero Ω] {δ : Fin d → Ω → Ω}

theorem exists_abs_coord (hM : M = F ⊔ Subfield.closure {x})
    (hx : Transcendental F x) (hC : Coord M L t δ) :
    ∃ D : Fin (d + 1) → Ω → Ω, Coord F L (Fin.cons x t : Fin (d+1) → Ω) D := by
  have hFM : F ≤ M := by rw [hM]; exact le_sup_left
  have hxM : x ∈ M := hM ▸ mem_sup_closure rfl
  have hcons : ∀ i, (Fin.cons x t : Fin (d+1) → Ω) i ∈ L := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hC.le hxM
    · simpa using hC.mem j
  refine exists_coord (hFM.trans hC.le) hcons
    (algebraicIndependent_cons hFM hxM hx hC.algebraicIndependent) fun z hz => ?_
  refine isAlgebraic_mono ?_ (hC.alg z hz)
  have h1 : x ∈ Set.range (Fin.cons x t : Fin (d+1) → Ω) := ⟨0, by simp⟩
  rw [hM]
  refine sup_closure_le.2 ⟨sup_closure_le.2 ⟨le_sup_left,
    Set.singleton_subset_iff.2 (mem_sup_closure h1)⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact mem_sup_closure ⟨i.succ, by simp⟩

end P0096.Cover
