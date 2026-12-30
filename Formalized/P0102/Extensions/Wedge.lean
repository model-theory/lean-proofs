module

public import Formalized.P0102.V4.Plucker
public import Formalized.P0102.FunctionField.Minors

/-!
# The Plücker height of the space `u ∧ W`

Let `u` be a vector and `W` a matrix with `r` columns `w_1, …, w_r`, with the same rows. The matrix
`P0102.wedge u W` has the columns `u ∧ w_j`, that is, the tuples of all numbers
`u_a w_{j,b} - u_b w_{j,a}`. The matrix `P0102.consCol u W` has the columns `u, w_1, …, w_r`.

* `P0102.mul_minors_wedge`: every minor of size `r` of `wedge u W`, multiplied by an entry of `u`,
  is a sum of `2 ^ (r + 1)` terms. Each term is `0` or, up to the sign, a product of `r` entries of
  `u` and a minor of size `r + 1` of `consCol u W`.
* `P0102.GVFHeight.plucker_wedge_le`: hence the Plücker height of `u ∧ W` is at most the one of the
  space that is spanned by `u` and `W`, plus `(r - 1) h(u) + ρ (r + 1) log 2`.
* `P0102.linearIndependent_col_consCol_iff`: the vectors `u, w_1, …, w_r` are linearly independent
  if and only if `u ≠ 0` and the vectors `u ∧ w_j` are linearly independent.
-/

@[expose] public section

universe w

namespace P0102

open scoped Matrix

variable {K : Type w} {ι : Type*} {r : ℕ}

/-- The matrix with the columns `u ∧ w_j`, for the columns `w_j` of `W`. -/
def wedge [CommRing K] (u : ι → K) (W : Matrix ι (Fin r) K) : Matrix (ι × ι) (Fin r) K :=
  Matrix.of fun ab j => u ab.1 * W ab.2 j - u ab.2 * W ab.1 j

/-- The matrix with the first column `u`, followed by the columns of `W`. -/
def consCol (u : ι → K) (W : Matrix ι (Fin r) K) : Matrix ι (Fin (r + 1)) K :=
  Matrix.of fun i => Fin.cons (u i) (W i)

@[simp]
theorem consCol_zero (u : ι → K) (W : Matrix ι (Fin r) K) (i : ι) : consCol u W i 0 = u i := rfl

@[simp]
theorem consCol_succ (u : ι → K) (W : Matrix ι (Fin r) K) (i : ι) (j : Fin r) :
    consCol u W i j.succ = W i j := rfl

/-- Every matrix with `r + 1` columns consists of its first column and the other columns. -/
theorem consCol_col_zero (Y : Matrix ι (Fin (r + 1)) K) :
    consCol (Y.col 0) (Y.submatrix id Fin.succ) = Y := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> rfl

section CommRing

variable [CommRing K]

theorem wedge_apply (u : ι → K) (W : Matrix ι (Fin r) K) (ab : ι × ι) (j : Fin r) :
    wedge u W ab j = u ab.1 * W ab.2 j - u ab.2 * W ab.1 j := rfl

/-- The product of `wedge u W` with a vector. -/
theorem wedge_mulVec (u : ι → K) (W : Matrix ι (Fin r) K) (s : Fin r → K) :
    (wedge u W).mulVec s = fun ab => u ab.1 * W.mulVec s ab.2 - u ab.2 * W.mulVec s ab.1 := by
  funext ab
  simp only [Matrix.mulVec, dotProduct, wedge_apply, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

/-- The columns of `wedge u (W * C)` are the combinations of the columns of `wedge u W`. -/
theorem wedge_mul (u : ι → K) (W : Matrix ι (Fin r) K) (C : Matrix (Fin r) (Fin r) K) :
    wedge u (W * C) = wedge u W * C := by
  ext ab j
  simp only [wedge_apply, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_assoc]

/-- The matrix `wedge u W` over a larger ring. -/
theorem wedge_map {L : Type*} [CommRing L] (g : K →+* L) (u : ι → K) (W : Matrix ι (Fin r) K) :
    (wedge u W).map g = wedge (g ∘ u) (W.map g) := by
  ext ab j
  simp [wedge_apply]

/-- The product of `consCol u W` with a vector. -/
theorem consCol_mulVec [Fintype ι] (u : ι → K) (W : Matrix ι (Fin r) K) (s : Fin (r + 1) → K) :
    (consCol u W).mulVec s = fun b => s 0 * u b + W.mulVec (Fin.tail s) b := by
  funext b
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail, mul_comm]

/-- The matrix `consCol u W` over a larger ring. -/
theorem consCol_map {L : Type*} [CommRing L] (g : K →+* L) (u : ι → K) (W : Matrix ι (Fin r) K) :
    (consCol u W).map g = consCol (g ∘ u) (W.map g) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> rfl

/-- The vectors `u ∧ w_j` do not change if multiples of `u` are added to the vectors `w_j`. -/
theorem wedge_add_mul (u : ι → K) (W : Matrix ι (Fin r) K) (x : Fin r → K) :
    wedge u (Matrix.of fun i j => W i j + x j * u i) = wedge u W := by
  ext ab j
  simp only [wedge_apply, Matrix.of_apply]
  ring

/-- A product of numbers that are equal to given numbers up to the sign is equal to the product
of these numbers up to the sign. -/
theorem prod_eq_or_eq_neg {κ : Type*} (t : Finset κ) (c v : κ → K)
    (h : ∀ k, c k = v k ∨ c k = -v k) :
    ∏ k ∈ t, c k = ∏ k ∈ t, v k ∨ ∏ k ∈ t, c k = -∏ k ∈ t, v k := by
  classical
  induction t using Finset.induction_on with
  | empty => exact .inl rfl
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rcases h a with h1 | h1 <;> rcases ih with h2 | h2 <;> rw [h1, h2]
    · exact .inl rfl
    · exact .inr (by ring)
    · exact .inr (by ring)
    · exact .inl (by ring)

/-- The rows of the minor that belongs to the set `s` in `mul_minors_wedge`. -/
def wedgeRows (a : ι) (f : Fin r → ι × ι) (s : Finset (Fin (r + 1))) : Fin (r + 1) → ι :=
  Fin.cons a fun k => if k.succ ∈ s then (f k).2 else (f k).1

/-- The entries of `u` in the term that belongs to the set `s` in `mul_minors_wedge`. -/
def wedgeEntries (f : Fin r → ι × ι) (s : Finset (Fin (r + 1))) : Fin r → ι :=
  fun k => if k.succ ∈ s then (f k).1 else (f k).2

/-- The coefficients of the rows in the term that belongs to the set `s`. -/
def wedgeCoeff (u : ι → K) (f : Fin r → ι × ι) (s : Finset (Fin (r + 1))) : Fin (r + 1) → K :=
  Fin.cons (if 0 ∈ s then 1 else 0) fun k => if k.succ ∈ s then u (f k).1 else -u (f k).2

/-- A minor of size `r` of the matrix `wedge u W`, multiplied by an entry of `u`, is a sum over
the subsets `s` of a set with `r + 1` elements. The term of `s` is a minor of size `r + 1` of
`consCol u W`, multiplied by `0` or by a product of `r` entries of `u`, up to the sign. -/
theorem mul_minors_wedge (u : ι → K) (W : Matrix ι (Fin r) K) (a : ι) (f : Fin r → ι × ι) :
    u a * minors (wedge u W) f = ∑ s : Finset (Fin (r + 1)),
      (∏ i, wedgeCoeff u f s i) * minors (consCol u W) (wedgeRows a f s) := by
  classical
  let Y := consCol u W
  let m : Fin (r + 1) → Fin (r + 1) → K := Fin.cons (Y a) fun k => u (f k).1 • Y (f k).2
  let m' : Fin (r + 1) → Fin (r + 1) → K := Fin.cons 0 fun k => (-u (f k).2) • Y (f k).1
  have h1 : (Matrix.of (m + m')).det = u a * minors (wedge u W) f := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
    · have h2 : (Matrix.of (m + m')).submatrix (Fin.succAbove 0) Fin.succ =
          (wedge u W).submatrix f id := by
        ext k j
        simp [m, m', Y, wedge_apply]
        ring
      rw [h2]
      simp [m, m', Y, minors]
    · intro k _
      have h3 : Matrix.of (m + m') k.succ 0 = 0 := by
        simp [m, m', Y]
        ring
      rw [h3, mul_zero, zero_mul]
  have h4 (s : Finset (Fin (r + 1))) :
      s.piecewise m m' = fun i => wedgeCoeff u f s i • Y (wedgeRows a f s i) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · by_cases h0 : (0 : Fin (r + 1)) ∈ s <;> simp [Finset.piecewise, h0, m, m', wedgeCoeff,
        wedgeRows]
    · by_cases hk : k.succ ∈ s <;> simp [Finset.piecewise, hk, m, m', wedgeCoeff, wedgeRows]
  rw [← h1]
  change (Matrix.detRowAlternating : (Fin (r + 1) → K) [⋀^Fin (r + 1)]→ₗ[K] K).toMultilinearMap
    (m + m') = _
  rw [MultilinearMap.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h4, MultilinearMap.map_smul_univ]
  rfl

end CommRing

section Field

variable [Field K] [Finite ι]

/-- If the vectors `u, w_1, …, w_r` are linearly independent, then so are the vectors
`u ∧ w_j`. -/
theorem linearIndependent_col_wedge {u : ι → K} {W : Matrix ι (Fin r) K}
    (h : LinearIndependent K (consCol u W).col) : LinearIndependent K (wedge u W).col := by
  have := Fintype.ofFinite ι
  have hu : u ≠ 0 := h.ne_zero 0
  rw [← Matrix.mulVec_injective_iff] at h ⊢
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun s hs => ?_
  have hs' : (wedge u W).mulVec s = 0 := hs
  rw [wedge_mulVec] at hs'
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hu
  have ha' : u a ≠ 0 := ha
  have h2 : (consCol u W).mulVec (Fin.cons (-W.mulVec s a) (u a • s)) = 0 := by
    rw [consCol_mulVec]
    funext b
    have h3 : u a * W.mulVec s b - u b * W.mulVec s a = 0 := congrFun hs' (a, b)
    simp only [Fin.cons_zero, Fin.tail_cons, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    linear_combination h3
  have h4 := @h _ 0 (h2.trans (Matrix.mulVec_zero _).symm)
  funext j
  have h5 : u a * s j = 0 := by simpa using congrFun h4 j.succ
  exact (mul_eq_zero.1 h5).resolve_left ha'

/-- If `u ≠ 0` and the vectors `u ∧ w_j` are linearly independent, then the vectors
`u, w_1, …, w_r` are linearly independent. -/
theorem linearIndependent_col_consCol {u : ι → K} {W : Matrix ι (Fin r) K} (hu : u ≠ 0)
    (h : LinearIndependent K (wedge u W).col) : LinearIndependent K (consCol u W).col := by
  have := Fintype.ofFinite ι
  rw [← Matrix.mulVec_injective_iff] at h ⊢
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun s hs => ?_
  have hs' : ∀ b, s 0 * u b + W.mulVec (Fin.tail s) b = 0 := by
    intro b
    have h1 : (consCol u W).mulVec s b = 0 := congrFun hs b
    rwa [consCol_mulVec] at h1
  have h2 : (wedge u W).mulVec (Fin.tail s) = 0 := by
    rw [wedge_mulVec]
    funext ab
    simp only [Pi.zero_apply]
    linear_combination u ab.1 * hs' ab.2 - u ab.2 * hs' ab.1
  have h3 : Fin.tail s = 0 := @h _ 0 (h2.trans (Matrix.mulVec_zero _).symm)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hu
  have h4 := hs' a
  rw [h3, Matrix.mulVec_zero, Pi.zero_apply, add_zero] at h4
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact (mul_eq_zero.1 h4).resolve_right ha
  · exact congrFun h3 k

/-- The vectors `u, w_1, …, w_r` are linearly independent if and only if `u ≠ 0` and the vectors
`u ∧ w_j` are linearly independent. -/
theorem linearIndependent_col_consCol_iff {u : ι → K} {W : Matrix ι (Fin r) K} :
    LinearIndependent K (consCol u W).col ↔ u ≠ 0 ∧ LinearIndependent K (wedge u W).col :=
  ⟨fun h => ⟨h.ne_zero 0, linearIndependent_col_wedge h⟩,
    fun h => linearIndependent_col_consCol h.1 h.2⟩

namespace GVFHeight

variable {e : ℝ} (H : GVFHeight e K)

/-- The Plücker height of the space of the vectors `u ∧ w` with `w` in a space `W` of dimension
`r + 1` that does not contain `u` is at most the Plücker height of the space that is spanned by
`u` and `W`, plus `r h(u) + ρ (r + 2) log 2`. -/
theorem plucker_wedge_le {u : ι → K} {W : Matrix ι (Fin (r + 1)) K}
    (h : LinearIndependent K (consCol u W).col) :
    H.plucker (wedge u W) ≤
      r * H.height u + H.plucker (consCol u W) + H.rho * ((r + 2) * Real.log 2) := by
  classical
  have hu : u ≠ 0 := h.ne_zero 0
  have hY : minors (consCol u W) ≠ 0 := minors_ne_zero h
  have hρ : 0 ≤ H.rho * ((r + 2) * Real.log 2) :=
    mul_nonneg H.rho_nonneg (mul_nonneg (by positivity) (Real.log_nonneg one_le_two))
  have h0 : 0 ≤ r * H.height u + H.plucker (consCol u W) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg r) (H.height_nonneg hu)) (H.height_nonneg hY)
  by_cases hZ : minors (wedge u W) = 0
  · rw [plucker, hZ, H.height_zero]
    linarith
  have hx : (fun φ : Fin (r + 1) → ι => ∏ k, u (φ k)) ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hu
    exact Function.ne_iff.2 ⟨fun _ => a, Finset.prod_ne_zero_iff.2 fun _ _ => ha⟩
  have h1 : H.height (fun p : ι × (Fin (r + 1) → ι × ι) => u p.1 * minors (wedge u W) p.2) ≤
      H.height (fun p : (Fin (r + 1) → ι) × (Fin (r + 2) → ι) =>
        (∏ k, u (p.1 k)) * minors (consCol u W) p.2) + H.rho * Real.log (2 ^ (r + 2) : ℕ) := by
    refine H.height_le_of_forall_sum_rho fun p =>
      ⟨Finset.univ.toList.map fun s : Finset (Fin (r + 2)) =>
        (∏ i, wedgeCoeff u p.2 s i) * minors (consCol u W) (wedgeRows p.1 p.2 s), ?_,
        fun a ha => ?_, ?_⟩
    · rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin]
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
      by_cases h0s : (0 : Fin (r + 2)) ∈ s
      · refine .inr ⟨(wedgeEntries p.2 s, wedgeRows p.1 p.2 s), ?_⟩
        have h2 : ∏ i, wedgeCoeff u p.2 s i = ∏ k : Fin (r + 1), wedgeCoeff u p.2 s k.succ := by
          rw [Fin.prod_univ_succ]
          simp [wedgeCoeff, h0s]
        rw [h2]
        rcases prod_eq_or_eq_neg Finset.univ (fun k : Fin (r + 1) => wedgeCoeff u p.2 s k.succ)
          (fun k => u (wedgeEntries p.2 s k)) (fun k => by
            by_cases hk : k.succ ∈ s <;> simp [wedgeCoeff, wedgeEntries, hk]) with h3 | h3
        · exact .inl (by rw [h3])
        · exact .inr (by rw [h3, neg_mul])
      · refine .inl ?_
        rw [Fin.prod_univ_succ]
        simp [wedgeCoeff, h0s]
    · rw [Finset.sum_map_toList]
      exact mul_minors_wedge u W p.1 p.2
  rw [H.height_prod hu hZ, H.height_prod hx hY, H.height_prod_pi hu] at h1
  have h2 : Real.log (2 ^ (r + 2) : ℕ) = (r + 2) * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  rw [h2] at h1
  push_cast at h1
  rw [plucker, plucker]
  linarith

end GVFHeight

end Field

end P0102
