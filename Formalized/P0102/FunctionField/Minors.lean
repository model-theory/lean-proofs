module

public import Formalized.P0102.V4.Plucker

/-!
# Minors of products of matrices

Let `Y` be a matrix with `r` columns. This file contains the facts on the minors of size `r` of
`Y` that the proof of the bound for the defects of the fields `k(t)^alg` needs.

* The columns of `Y` are linearly independent if and only if some minor is not zero.
* The minors of `A * Y` are linear combinations of the minors of `Y` whose coefficients are
  products of entries of `A`. So the Plücker height of `A * Y` is at most the Plücker height of
  `Y` plus a number that depends only on `A` (`P0102.GVFHeight.plucker_mul_left_le`).
* If one replaces a column of `Y` by a linear combination of the columns, then all minors are
  multiplied with the coefficient of this column.
-/

@[expose] public section

universe w

namespace P0102

variable {K : Type w} {ι κ : Type*} {r : ℕ}

/-- The minors of the image of a matrix under a homomorphism of rings. -/
theorem minors_map {L G : Type*} [CommRing K] [CommRing L] [FunLike G K L] [RingHomClass G K L]
    (φ : G) (Y : Matrix ι (Fin r) K) : minors (Y.map φ) = φ ∘ minors Y := by
  funext f
  exact (RingHom.map_det (φ : K →+* L) (Y.submatrix f id)).symm

/-- The minors of `Y * C` for a square matrix `C`. -/
theorem minors_mul_right [CommRing K] (Y : Matrix ι (Fin r) K) (C : Matrix (Fin r) (Fin r) K) :
    minors (Y * C) = fun f => C.det * minors Y f := by
  funext f
  have h1 : (Y * C).submatrix f id = Y.submatrix f id * C := by
    ext i j
    simp [Matrix.mul_apply]
  rw [minors, h1, Matrix.det_mul, mul_comm]
  rfl

/-- The minors of `A * Y` are combinations of the minors of `Y`. -/
theorem minors_mul_left [CommRing K] [Fintype ι] (A : Matrix κ ι K) (Y : Matrix ι (Fin r) K)
    (f : Fin r → κ) :
    minors (A * Y) f = ∑ g : Fin r → ι, (∏ i, A (f i) (g i)) * minors Y g := by
  have h1 : (A * Y).submatrix f id =
      Matrix.of fun i => ∑ g : ι, A (f i) g • Y.row g := by
    ext i j
    simp [Matrix.mul_apply]
  rw [minors, h1]
  change (Matrix.detRowAlternating : (Fin r → K) [⋀^Fin r]→ₗ[K] K).toMultilinearMap
    (fun i => ∑ g : ι, A (f i) g • Y.row g) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

/-- If some minor of size `r` of a matrix with `r` columns is not zero, then the columns are
linearly independent. -/
theorem linearIndependent_col_of_minors_ne_zero [Field K] {Y : Matrix ι (Fin r) K}
    (h : minors Y ≠ 0) : LinearIndependent K Y.col := by
  obtain ⟨f, hf⟩ := Function.ne_iff.1 h
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  have h1 : (Y.submatrix f id).mulVec c = 0 := by
    funext i
    have h2 := congrFun hc (f i)
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h2
  exact hf (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, Function.ne_iff.2 hne, h1⟩)

/-- The columns of a matrix are linearly independent if and only if some minor is not zero. -/
theorem linearIndependent_col_iff [Field K] [Finite ι] {Y : Matrix ι (Fin r) K} :
    LinearIndependent K Y.col ↔ minors Y ≠ 0 :=
  ⟨fun h => GVFHeight.minors_ne_zero h, linearIndependent_col_of_minors_ne_zero⟩

/-- Replacing a column by a linear combination of the columns is a multiplication from the
right. -/
theorem updateCol_mulVec [CommRing K] [Fintype ι] (U : Matrix ι (Fin r) K) (j : Fin r)
    (c : Fin r → K) :
    U.updateCol j (U.mulVec c) = U * (1 : Matrix (Fin r) (Fin r) K).updateCol j c := by
  ext i j'
  by_cases h : j' = j
  · subst h
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, h, Matrix.one_apply]

/-- If a column is replaced by a linear combination of the columns, then every minor is multiplied
with the coefficient of this column. -/
theorem minors_updateCol_mulVec [CommRing K] (U : Matrix ι (Fin r) K) (j : Fin r)
    (c : Fin r → K) :
    minors (U.updateCol j (U.mulVec c)) = fun f => c j * minors U f := by
  funext f
  have h1 : (U.updateCol j (U.mulVec c)).submatrix f id =
      (U.submatrix f id).updateCol j fun i => ∑ j', c j' • (U.submatrix f id) i j' := by
    ext i j'
    by_cases h : j' = j
    · subst h
      simp [Matrix.mulVec, dotProduct, mul_comm]
    · simp [h]
  rw [minors, h1, Matrix.det_updateCol_sum, smul_eq_mul]
  rfl

namespace GVFHeight

/-- A height without Archimedean error has `ρ = 0`. -/
theorem rho_eq_zero [Field K] (H : GVFHeight 0 K) : H.rho = 0 := by
  have h1 : H.ht 2 ≤ 0 := by
    have h5 := H.ht_add_le 1 1
    rwa [H.ht_one, one_add_one_eq_two, zero_add, zero_add] at h5
  rw [rho, le_antisymm h1 (H.ht_nonneg 2), zero_div]

variable {e : ℝ} [Field K] (H : GVFHeight e K)

/-- The Plücker height of `A * Y` is at most the Plücker height of `Y` plus a number that depends
only on `A`. -/
theorem plucker_mul_left_le [Fintype ι] [Finite κ] (A : Matrix κ ι K) {Y : Matrix ι (Fin r) K}
    (hAY : minors (A * Y) ≠ 0) :
    H.plucker (A * Y) ≤ H.plucker Y +
      H.height (fun p : (Fin r → κ) × (Fin r → ι) => ∏ i, A (p.1 i) (p.2 i)) +
        H.rho * Real.log (Fintype.card (Fin r → ι)) := by
  have := Fintype.ofFinite κ
  have h1 : minors (A * Y) = (Matrix.of fun (f : Fin r → κ) (g : Fin r → ι) =>
      ∏ i, A (f i) (g i)).mulVec (minors Y) := by
    funext f
    rw [minors_mul_left]
    rfl
  have hY : minors Y ≠ 0 := by
    intro h0
    apply hAY
    rw [h1, h0, Matrix.mulVec_zero]
  have hM : (Matrix.of fun (f : Fin r → κ) (g : Fin r → ι) => ∏ i, A (f i) (g i)) ≠ 0 := by
    intro h0
    apply hAY
    rw [h1, h0, Matrix.zero_mulVec]
  rw [plucker, h1]
  have h2 := H.height_mulVec_le hM hY
  have h3 : (fun p : (Fin r → κ) × (Fin r → ι) =>
      (Matrix.of fun (f : Fin r → κ) (g : Fin r → ι) => ∏ i, A (f i) (g i)) p.1 p.2) =
      fun p => ∏ i, A (p.1 i) (p.2 i) := rfl
  rw [h3] at h2
  rw [plucker]
  linarith

/-- The height of a tuple of combinations `∑ₗ wₗ x_{i l}` is at most the sum of the heights of `w`
and of `x`, up to the Archimedean error. -/
theorem height_sum_mul_le [Finite ι] [Fintype κ] {w : κ → K} {x : ι × κ → K} (hw : w ≠ 0)
    (hx : x ≠ 0) :
    H.height (fun i => ∑ l, w l * x (i, l)) ≤
      H.height w + H.height x + H.rho * Real.log (Fintype.card κ) := by
  rw [← H.height_prod hw hx]
  refine H.height_le_of_forall_sum_rho fun i =>
    ⟨Finset.univ.toList.map fun l => w l * x (i, l), by simp, fun a ha => ?_, ?_⟩
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
    exact .inr ⟨(l, (i, l)), .inl rfl⟩
  · rw [Finset.sum_map_toList]

end GVFHeight

end P0102
