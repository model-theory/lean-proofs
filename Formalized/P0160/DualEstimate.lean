module

public import Formalized.P0102.FunctionField.Minors
public import Formalized.P0160.LowerBound

/-!
# The dual form of the lower bound for the heights of linear maps

Suppose that `P0160.HasEstimate j H C` holds for a subfield `j : D → U` of a globally valued field.
Let `Y` be a matrix over `D` with `r` linearly independent columns, and let `g 1, …, g r` be
elements of `U` that are linearly independent over `D`. We show that the height of the tuple of the
minors of `Y` is at most `r` times the height of the tuple `Y g`, up to an error of order `r log r`
(`P0160.HasEstimate.dual`). In other words: if `x` is a tuple over `U` and `r` is the dimension of
the smallest subspace that is defined over `D` and contains `x`, then the height of this subspace is
at most `r h(x) + C' r log r`.

For the proof we apply the estimate to the matrix of the cofactors of `Y`
(`P0160.cofactorRows`). Its norm is the dual norm of that of `Y`, up to a factor. We use only
identities for determinants and the axioms of heights.
-/

@[expose] public section

open P0102 P0102.GVFHeight Matrix

universe w w'

namespace P0160

/-! ### Determinants with a given first row -/

section Ring

variable {K : Type*} [CommRing K] {κ : Type*} {n : ℕ}

/-- The determinant of the matrix with the first row `v` whose other rows are the rows `ρ k` of the
matrix `Y`. -/
def rowDet (v : Fin (n + 1) → K) (Y : Matrix κ (Fin (n + 1)) K) (ρ : Fin n → κ) : K :=
  (Matrix.of (Fin.cons v fun k i => Y (ρ k) i) : Matrix (Fin (n + 1)) (Fin (n + 1)) K).det

/-- The determinant is a linear function of the first row. -/
theorem rowDet_eq_sum (v : Fin (n + 1) → K) (Y : Matrix κ (Fin (n + 1)) K) (ρ : Fin n → κ) :
    rowDet v Y ρ = ∑ i : Fin (n + 1), v i * ((-1) ^ (i : ℕ) *
      (Matrix.of fun (k l : Fin n) => Y (ρ k) (i.succAbove l)).det) := by
  rw [rowDet, Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-1) ^ (i : ℕ) * v i * (Matrix.of fun k l => Y (ρ k) (i.succAbove l)).det = _
  ring

theorem rowDet_sum {ι : Type*} (s : Finset ι) (t : ι → K) (v : ι → Fin (n + 1) → K)
    (Y : Matrix κ (Fin (n + 1)) K) (ρ : Fin n → κ) :
    rowDet (fun i => ∑ b ∈ s, t b * v b i) Y ρ = ∑ b ∈ s, t b * rowDet (v b) Y ρ := by
  simp only [rowDet_eq_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

theorem rowDet_mul (c : K) (v : Fin (n + 1) → K) (Y : Matrix κ (Fin (n + 1)) K) (ρ : Fin n → κ) :
    rowDet (fun i => c * v i) Y ρ = c * rowDet v Y ρ := by
  simpa using rowDet_sum {()} (fun _ => c) (fun _ => v) Y ρ

theorem rowDet_row (Y : Matrix κ (Fin (n + 1)) K) (a : κ) (ρ : Fin n → κ) :
    rowDet (Y a) Y ρ = minors Y (Fin.cons a ρ) := by
  rw [rowDet, minors]
  congr 1
  ext k i
  refine Fin.cases ?_ (fun k => ?_) k <;> simp

theorem rowDet_map {K' : Type*} [CommRing K'] (f : K →+* K') (v : Fin (n + 1) → K)
    (Y : Matrix κ (Fin (n + 1)) K) (ρ : Fin n → κ) :
    rowDet (f ∘ v) (Y.map f) ρ = f (rowDet v Y ρ) := by
  rw [rowDet, rowDet, RingHom.map_det]
  congr 1
  ext k i
  refine Fin.cases ?_ (fun k => ?_) k <;> simp

/-! ### The matrix of the cofactors -/

/-- The cofactors of all square submatrices of `Y` of maximal size. The row `(μ, b)` contains the
cofactors that belong to the row `b` of the submatrix with the rows `μ`. -/
def cofactorRows (Y : Matrix κ (Fin (n + 1)) K) :
    Matrix ((Fin (n + 1) → κ) × Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun p i => (Y.submatrix p.1 id).adjugate i p.2

theorem sum_cofactorRows_mul (Y : Matrix κ (Fin (n + 1)) K)
    (p : (Fin (n + 1) → κ) × Fin (n + 1)) (a : κ) :
    ∑ i, cofactorRows Y p i * Y a i = minors Y (Function.update p.1 p.2 a) := by
  have h1 := congrFun (Matrix.cramer_eq_adjugate_mulVec (Y.submatrix p.1 id)ᵀ (Y a)) p.2
  rw [Matrix.cramer_transpose_apply, ← Matrix.adjugate_transpose] at h1
  have h2 : (Y.submatrix p.1 id).updateRow p.2 (Y a) =
      Y.submatrix (Function.update p.1 p.2 a) id := by
    ext k i
    by_cases hk : k = p.2
    · subst hk
      simp
    · simp [Matrix.updateRow_ne hk, Function.update_of_ne hk]
  rw [minors, ← h2]
  exact h1.symm

theorem minors_mul_eq_sum (Y : Matrix κ (Fin (n + 1)) K) (μ : Fin (n + 1) → κ)
    (g : Fin (n + 1) → K) (i : Fin (n + 1)) :
    minors Y μ * g i = ∑ b, (∑ l, Y (μ b) l * g l) * cofactorRows Y (μ, b) i := by
  have h1 := congrFun (congrArg (fun M => M.mulVec g)
    (Matrix.adjugate_mul (Y.submatrix μ id))) i
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  refine Eq.trans h1.symm ?_
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]
  rfl

theorem minors_mul_rowDet_cofactorRows (Y : Matrix κ (Fin (n + 1)) K) (g : Fin (n + 1) → K)
    (μ : Fin (n + 1) → κ) (σ : Fin n → (Fin (n + 1) → κ) × Fin (n + 1)) :
    minors Y μ * rowDet g (cofactorRows Y) σ =
      ∑ b, (∑ l, Y (μ b) l * g l) * minors (cofactorRows Y) (Fin.cons (μ, b) σ) := by
  rw [← rowDet_mul, funext (minors_mul_eq_sum Y μ g), rowDet_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [← rowDet_row]

theorem minors_mul_minors_cofactorRows (Y : Matrix κ (Fin (n + 1)) K) (μ : Fin (n + 1) → κ)
    (τ : Fin (n + 1) → (Fin (n + 1) → κ) × Fin (n + 1)) :
    minors Y μ * minors (cofactorRows Y) τ =
      (Matrix.of fun a c => minors Y (Function.update (τ a).1 (τ a).2 (μ c))).det := by
  rw [mul_comm, minors, minors, ← Matrix.det_transpose (Y.submatrix μ id), ← Matrix.det_mul]
  congr 1
  ext a c
  rw [Matrix.mul_apply, Matrix.of_apply, ← sum_cofactorRows_mul]
  rfl

theorem cofactorRows_map {K' : Type*} [CommRing K'] (f : K →+* K')
    (Y : Matrix κ (Fin (n + 1)) K) : cofactorRows (Y.map f) = (cofactorRows Y).map f := by
  ext p i
  have h1 := congrFun (congrFun (RingHom.map_adjugate f (Y.submatrix p.1 id)) i) p.2
  exact h1.symm

end Ring

/-! ### Determinants that are not zero -/

section Field

variable {K : Type*} [Field K] {κ : Type*} {n : ℕ}

theorem minors_cofactorRows_ne_zero {Y : Matrix κ (Fin (n + 1)) K} (hY : minors Y ≠ 0) :
    minors (cofactorRows Y) ≠ 0 := by
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hY
  refine Function.ne_iff.2 ⟨fun b => (μ, b), ?_⟩
  have h1 : (cofactorRows Y).submatrix (fun b => (μ, b)) id = (Y.submatrix μ id).adjugateᵀ := rfl
  rw [minors, h1, Matrix.det_transpose, Matrix.det_adjugate]
  exact pow_ne_zero _ hμ

/-- If `Y` has linearly independent columns and `g` is not `0`, then `Y g` is not `0`. -/
theorem sum_mul_ne_zero {Y : Matrix κ (Fin (n + 1)) K} (hY : minors Y ≠ 0) {g : Fin (n + 1) → K}
    (hg : g ≠ 0) : (fun a => ∑ i, Y a i * g i) ≠ 0 := by
  intro h0
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hY
  refine hg (funext fun i => ?_)
  have h3 := minors_mul_eq_sum Y μ g i
  simp only [fun a => congrFun h0 a, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h3
  exact (mul_eq_zero.1 h3).resolve_left hμ

/-- If `Y` has linearly independent columns and `v` is not `0`, then some determinant with the first
row `v` and with other rows of `Y` is not zero. -/
theorem rowDet_ne_zero {Y : Matrix κ (Fin (n + 1)) K} (hY : minors Y ≠ 0) {v : Fin (n + 1) → K}
    (hv : v ≠ 0) : rowDet v Y ≠ 0 := by
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hY
  have hunit : IsUnit (Y.submatrix μ id) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hμ)
  -- `v` is a combination of the rows `μ b`
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1) → K, v = fun i => ∑ b, t b * Y (μ b) i := by
    refine ⟨Matrix.vecMul v (Y.submatrix μ id)⁻¹, ?_⟩
    have h1 : Matrix.vecMul (Matrix.vecMul v (Y.submatrix μ id)⁻¹) (Y.submatrix μ id) = v := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
        Matrix.vecMul_one]
    exact h1.symm
  obtain ⟨b₀, hb₀⟩ : ∃ b, t b ≠ 0 := by
    by_contra! h
    exact hv (by rw [ht]; ext i; simp [h])
  refine Function.ne_iff.2 ⟨μ ∘ b₀.succAbove, ?_⟩
  rw [ht, rowDet_sum, Finset.sum_eq_single b₀]
  · refine mul_ne_zero hb₀ ?_
    rw [rowDet_row]
    have hinj : Function.Injective (Fin.cons b₀ b₀.succAbove : Fin (n + 1) → Fin (n + 1)) :=
      Fin.cons_injective_iff.2
        ⟨fun ⟨k, hk⟩ => Fin.succAbove_ne b₀ k hk, Fin.succAbove_right_injective⟩
    have h1 : (Fin.cons (μ b₀) (μ ∘ b₀.succAbove) : Fin (n + 1) → κ) =
        μ ∘ (Fin.cons b₀ b₀.succAbove : Fin (n + 1) → Fin (n + 1)) := by
      ext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp
    have h2 := ((Matrix.linearIndependent_row_iff_isUnit).2 hunit).comp _ hinj
    rw [minors, h1]
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      ((Matrix.linearIndependent_row_iff_isUnit (A := (Y.submatrix μ id).submatrix
        (Fin.cons b₀ b₀.succAbove : Fin (n + 1) → Fin (n + 1)) id)).1 h2)).ne_zero
  · intro b _ hb
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hb
    rw [rowDet_row, minors, Matrix.det_zero_of_row_eq (i := 0) (j := k.succ)
      (Fin.succ_ne_zero k).symm, mul_zero]
    ext i
    simp [hk]
  · exact fun h => (h (Finset.mem_univ _)).elim

end Field

/-! ### The dual estimate -/

section Estimate

variable {e : ℝ} {D : Type w} {U : Type w'} [Field D] [Field U] {j : D →+* U} {H : GVFHeight e U}
  {C : ℝ}

/-- The estimate for matrices whose rows are indexed by an arbitrary finite set. -/
theorem HasEstimate.of_finite (h : HasEstimate j H C) {κ : Type*} [Finite κ] {n : ℕ}
    {Y : Matrix κ (Fin (n + 1)) D} {u : Fin (n + 1) → U} (hY : LinearIndependent D Y.col)
    (hu : ∀ c : Fin (n + 1) → D, ∑ i, j (c i) * u i = 0 → c = 0) :
    n * H.plucker (Y.map j) ≤ (n + 1) * H.height (rowDet u (Y.map j)) +
      C * ((n + 1) * Real.log (n + 1)) := by
  obtain ⟨m, ⟨E⟩⟩ := Finite.exists_equiv_fin κ
  have hY' : LinearIndependent D (Y.submatrix E.symm id).col := by
    rw [P0102.linearIndependent_col_iff] at hY ⊢
    obtain ⟨f, hf⟩ := Function.ne_iff.1 hY
    refine Function.ne_iff.2 ⟨E ∘ f, ?_⟩
    have h1 : minors (Y.submatrix E.symm id) (E ∘ f) = minors Y f := by
      rw [minors, minors, Matrix.submatrix_submatrix]
      congr 2
      ext k
      simp
    rwa [h1]
  have h1 := h n m (Y.submatrix E.symm id) u hY' hu
  have h2 : H.plucker ((Y.submatrix E.symm id).map j) = H.plucker (Y.map j) :=
    H.plucker_submatrix_equiv (Y.map j) E.symm
  have h3 : H.height (fun s : Fin n → Fin m => (Matrix.of (Fin.cons u fun k i =>
      j ((Y.submatrix E.symm id) (s k) i)) : Matrix (Fin (n + 1)) _ U).det) =
      H.height (rowDet u (Y.map j)) :=
    H.height_comp_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) E.symm) (rowDet u (Y.map j))
  rwa [h2, h3] at h1

/-- **The dual form of the estimate.** -/
theorem HasEstimate.dual (h : HasEstimate j H C) {κ : Type*} [Finite κ] {n : ℕ}
    {Y : Matrix κ (Fin (n + 1)) D} {g : Fin (n + 1) → U} (hY : LinearIndependent D Y.col)
    (hg : ∀ c : Fin (n + 1) → D, ∑ i, j (c i) * g i = 0 → c = 0) :
    H.plucker (Y.map j) ≤ (n + 1) * H.height (fun a => ∑ i, j (Y a i) * g i) +
      (C + 2 * H.rho) * ((n + 1) * Real.log (n + 1)) := by
  have := Fintype.ofFinite κ
  have hY0 : minors Y ≠ 0 := P0102.linearIndependent_col_iff.1 hY
  set Z : Matrix κ (Fin (n + 1)) U := Y.map j with hZdef
  have hZ : minors Z ≠ 0 := by
    obtain ⟨f, hf⟩ := Function.ne_iff.1 hY0
    refine Function.ne_iff.2 ⟨f, ?_⟩
    rw [hZdef, minors_map]
    exact (map_ne_zero j).2 hf
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h1 := congrFun (hg (Pi.single 0 1) (by simp)) 0
    simp at h1
  have hlog : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  have hρ := H.rho_nonneg
  -- the estimate for the matrix of the cofactors
  have hcof : LinearIndependent D (cofactorRows Y).col :=
    P0102.linearIndependent_col_iff.2 (minors_cofactorRows_ne_zero hY0)
  have h1 := h.of_finite hcof hg
  rw [← cofactorRows_map, ← hZdef] at h1
  have hZ' := minors_cofactorRows_ne_zero hZ
  have hdet : rowDet g (cofactorRows Z) ≠ 0 := rowDet_ne_zero hZ' hg0
  -- the values of the determinants with the row `g`
  have h2 : H.plucker Z + H.height (rowDet g (cofactorRows Z)) ≤
      H.height (fun a => ∑ i, Z a i * g i) + H.plucker (cofactorRows Z) +
        H.rho * Real.log (n + 1) := by
    have hne : (fun a => ∑ i, Z a i * g i) ≠ 0 := sum_mul_ne_zero hZ hg0
    rw [plucker, plucker, ← H.height_prod hZ hdet, ← H.height_prod hne hZ']
    have h3 : Real.log (n + 1) = Real.log ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [h3]
    refine H.height_le_of_forall_sum_rho fun p => ?_
    refine ⟨List.ofFn fun b => (∑ l, Z (p.1 b) l * g l) *
      minors (cofactorRows Z) (Fin.cons (p.1, b) p.2), by simp, fun a ha => ?_, ?_⟩
    · obtain ⟨b, rfl⟩ := (List.mem_ofFn' _ _).1 ha
      exact .inr ⟨(p.1 b, Fin.cons (p.1, b) p.2), .inl rfl⟩
    · rw [List.sum_ofFn]
      exact minors_mul_rowDet_cofactorRows Z g p.1 p.2
  -- the minors of the matrix of the cofactors
  have h3 : H.plucker Z + H.plucker (cofactorRows Z) ≤
      (n + 1) * H.plucker Z + H.rho * ((n + 1) * Real.log (n + 1)) := by
    have h4 : H.plucker Z + H.plucker (cofactorRows Z) ≤
        H.height (fun f : Fin (n + 1) → Fin (n + 1) → κ => ∏ c, minors Z (f c)) +
          H.rho * Real.log ((n + 1).factorial : ℕ) := by
      rw [plucker, plucker, ← H.height_prod hZ hZ']
      refine H.height_le_of_forall_sum_rho fun p => ?_
      refine ⟨(Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).toList.map fun π =>
        (Equiv.Perm.sign π : ℤ) * ∏ c, minors Z
          (Function.update (p.2 (π c)).1 (p.2 (π c)).2 (p.1 c)), ?_, fun a ha => ?_, ?_⟩
      · simp [Fintype.card_perm]
      · obtain ⟨π, -, rfl⟩ := List.mem_map.1 ha
        refine .inr ⟨fun c => Function.update (p.2 (π c)).1 (p.2 (π c)).2 (p.1 c), ?_⟩
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h5 | h5 <;> simp [h5]
      · rw [Finset.sum_map_toList]
        refine (minors_mul_minors_cofactorRows Z p.1 p.2).trans ?_
        rw [Matrix.det_apply']
        rfl
    rw [H.height_prod_pi hZ] at h4
    have h5 : Real.log ((n + 1).factorial : ℕ) ≤ (n + 1) * Real.log (n + 1) := by
      have h6 : ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
        exact_mod_cast Nat.factorial_le_pow (n + 1)
      refine (Real.log_le_log (by positivity) h6).trans_eq ?_
      rw [Real.log_pow]
      push_cast
      rfl
    have h6 := mul_le_mul_of_nonneg_left h5 hρ
    have h7 : H.height (minors Z) = H.plucker Z := rfl
    rw [Nat.cast_add_one, h7] at h4
    linarith
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 hn.le
  change H.plucker Z ≤ (n + 1) * H.height (fun a => ∑ i, Z a i * g i) + _
  nlinarith

end Estimate

end P0160
