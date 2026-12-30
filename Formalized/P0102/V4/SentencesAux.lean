module

public import Formalized.P0102.V4.Plucker

/-!
# Bases of bounded height for the matrices with the identity matrix on top

Let `K` be a globally valued field, and let `X` be the matrix with the identity matrix of size `r`
above a matrix `B` with `n` rows. This file contains the estimates that are needed to write the
bound `P0102.GVFHeight.SatB r n` as a family of sentences: if the heights of the entries of `B` and
the height of `2` are at most `c`, then an invertible matrix `C` for which the sum of the heights
of the columns of `X * C` is at most the Plücker height of `X` plus `ρ r log r + ε`, with `ε ≤ 1`,
can be chosen so that the heights of its entries are at most `(n r + 3 r²) c + 1`
(`P0102.GVFHeight.SatB.exists_ht_le`).

For the proof we multiply every column of `C` by a scalar so that one of its entries is `1`. Then
the height of every entry of the column is at most the height of the column of `X * C`, because `C`
consists of the first `r` rows of `X * C`. The Plücker height of `X` is at most the sum of the
heights of the entries of `B` plus `ρ log r!`.
-/

@[expose] public section

universe w

namespace P0102

/-- The columns of a matrix with the identity matrix on top are linearly independent. -/
theorem linearIndependent_col_fromRows_one {K : Type*} [Field K] {r n : ℕ}
    (B : Matrix (Fin n) (Fin r) K) :
    LinearIndependent K (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B).col := by
  rw [← Matrix.mulVec_injective_iff]
  intro x y h
  rw [Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h
  exact funext fun i => congrFun h (Sum.inl i)

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) {r n : ℕ}

/-- The number `ρ log r` is at most `r` times the height of `2`. -/
theorem rho_mul_log_le (r : ℕ) : H.rho * Real.log r ≤ r * H.ht 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have h1 : Real.log r ≤ r * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hr) (by exact_mod_cast Nat.lt_two_pow_self.le)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [rho, div_mul_eq_mul_div, div_le_iff₀ h2]
  nlinarith [H.ht_nonneg 2]

/-- A bound for the sum of the heights of the columns of the matrix with the identity matrix above
the matrix `B`. -/
theorem colSum_fromRows_one_le {B : Matrix (Fin n) (Fin r) K} {c : ℝ}
    (hB : ∀ i j, H.ht (B i j) ≤ c) :
    H.colSum (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B) ≤ r * (n * c) := by
  have h (j : Fin r) :
      H.height (fun i => Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B i j) ≤ n * c := by
    refine (H.height_le_of_forall (x := fun i : Option (Fin n) => i.elim 1 fun i => B i j)
      fun i => ?_).trans ((H.height_option_le_sum_ht _).trans ?_)
    · rcases i with i | i
      · by_cases hij : i = j
        · exact .inr ⟨none, .inl (by simp [hij])⟩
        · exact .inl (by simp [hij])
      · exact .inr ⟨some i, .inl rfl⟩
    · refine (Finset.sum_le_card_nsmul _ _ c fun i _ => hB i j).trans (le_of_eq ?_)
      simp
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => h j).trans (le_of_eq ?_)
  simp

/-- A bound for the Plücker height of the matrix with the identity matrix above the matrix `B`. -/
theorem plucker_fromRows_one_le {B : Matrix (Fin n) (Fin r) K} {c : ℝ}
    (hB : ∀ i j, H.ht (B i j) ≤ c) :
    H.plucker (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B) ≤
      r * (n * c) + r * (r * H.ht 2) := by
  refine (H.plucker_le_colSum (linearIndependent_col_fromRows_one B)).trans
    (add_le_add (H.colSum_fromRows_one_le hB) ?_)
  have h1 : Real.log r.factorial ≤ r * Real.log r := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast r.factorial_pos)
      (by exact_mod_cast r.factorial_le_pow)
  calc H.rho * Real.log r.factorial ≤ H.rho * (r * Real.log r) :=
        mul_le_mul_of_nonneg_left h1 H.rho_nonneg
    _ = r * (H.rho * Real.log r) := by ring
    _ ≤ r * (r * H.ht 2) := mul_le_mul_of_nonneg_left (H.rho_mul_log_le r) (Nat.cast_nonneg r)

/-- Every basis of the column space of a matrix `X` with the identity matrix on top can be changed,
without a change of the heights of its vectors, so that the heights of the entries of the matrix
`C` of the coefficients are at most the sum of the heights of the columns of `X * C`. -/
theorem exists_ht_le_colSum (B : Matrix (Fin n) (Fin r) K) {C₀ : Matrix (Fin r) (Fin r) K}
    (hC₀ : C₀.det ≠ 0) :
    ∃ C : Matrix (Fin r) (Fin r) K, C.det ≠ 0 ∧
      H.colSum (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B * C) =
        H.colSum (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B * C₀) ∧
      ∀ i j, H.ht (C i j) ≤ H.colSum (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B * C) := by
  have h1 (j : Fin r) : ∃ i, C₀ i j ≠ 0 := by
    by_contra! h
    exact hC₀ (Matrix.det_eq_zero_of_column_eq_zero j h)
  choose p hp using h1
  let d : Fin r → K := fun j => (C₀ (p j) j)⁻¹
  have hd (j : Fin r) : d j ≠ 0 := inv_ne_zero (hp j)
  let X : Matrix (Fin r ⊕ Fin n) (Fin r) K := Matrix.fromRows 1 B
  have h2 (j : Fin r) : (fun i => (X * (C₀ * Matrix.diagonal d)) i j) =
      fun i => d j * (X * C₀) i j := by
    funext i
    rw [← Matrix.mul_assoc, Matrix.mul_diagonal, mul_comm]
  have h3 : H.colSum (X * (C₀ * Matrix.diagonal d)) = H.colSum (X * C₀) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2, H.height_mul_left (hd j)]
  have h4 (i j : Fin r) : (X * (C₀ * Matrix.diagonal d)) (Sum.inl i) j = C₀ i j * d j := by
    rw [Matrix.fromRows_mul, Matrix.fromRows_apply_inl, Matrix.one_mul, Matrix.mul_diagonal]
  have h5 (j : Fin r) : (fun i => (X * (C₀ * Matrix.diagonal d)) i j) ≠ 0 := fun h => by
    have h6 := congrFun h (Sum.inl (p j))
    rw [h4] at h6
    exact mul_ne_zero (hp j) (hd j) h6
  refine ⟨C₀ * Matrix.diagonal d, ?_, h3, fun i j => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hC₀ (Finset.prod_ne_zero_iff.2 fun j _ => hd j)
  · have h6 : H.height (fun i => (X * (C₀ * Matrix.diagonal d)) i j) ≤
        H.colSum (X * (C₀ * Matrix.diagonal d)) :=
      Finset.single_le_sum (f := fun j => H.height fun i => (X * (C₀ * Matrix.diagonal d)) i j)
        (fun j _ => H.height_nonneg (h5 j)) (Finset.mem_univ j)
    refine le_trans (le_of_eq ?_) ((H.height_comp_le ![Sum.inl i, Sum.inl (p j)] _).trans h6)
    rw [← H.height_pair, Matrix.mul_diagonal]
    congr 1
    funext k
    fin_cases k
    · simp [X, Matrix.fromRows_mul]
    · simp [X, Matrix.fromRows_mul, d, hp j]

variable {H} in
/-- If a field satisfies the bound `SatB r n`, and if the heights of the entries of `B` and the
height of `2` are at most `c`, then the bound is attained up to `ε ≤ 1` by an invertible matrix
whose entries have a height of at most `(n r + 3 r²) c + 1`. -/
theorem SatB.exists_ht_le (h : H.SatB r n) {B : Matrix (Fin n) (Fin r) K} {c : ℝ}
    (hB : ∀ i j, H.ht (B i j) ≤ c) (h2 : H.ht 2 ≤ c) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : Matrix (Fin r) (Fin r) K, C.det ≠ 0 ∧
      (∀ i j, H.ht (C i j) ≤ (n * r + 3 * r ^ 2) * c + 1) ∧
      H.colSum (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B * C) ≤
        H.plucker (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B) + H.rho * r * Real.log r +
          ε := by
  obtain ⟨C₀, hC₀, h0⟩ := h B ε hε
  obtain ⟨C, hC, h1, h3⟩ := H.exists_ht_le_colSum B hC₀
  rw [← h1] at h0
  refine ⟨C, hC, fun i j => (h3 i j).trans (h0.trans ?_), h0⟩
  have h4 := H.plucker_fromRows_one_le hB
  have h5 : H.rho * r * Real.log r ≤ r * (r * H.ht 2) := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (H.rho_mul_log_le r) (Nat.cast_nonneg r)).trans_eq
      (by ring)
  have h6 : (r : ℝ) * (r * H.ht 2) ≤ r * (r * c) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r))
      (Nat.cast_nonneg r)
  have h7 : 0 ≤ (r : ℝ) * (r * c) :=
    le_trans (mul_nonneg (Nat.cast_nonneg r) (mul_nonneg (Nat.cast_nonneg r) (H.ht_nonneg 2))) h6
  linarith

end GVFHeight

end P0102
