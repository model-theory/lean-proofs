module

public import Formalized.P0102.PropertyU.Subspace
public import Formalized.P0102.V4.Defect
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The adjugate matrix of a basis, and a basis of sections of large weight

Let `E` be a matrix with rows in `M` and `r` independent columns, the basis of a subspace `U` of
`K ^ M`. A vector `c` in `K ^ r` is a linear form on `U`, with the value `c_j` at the column `j`.
For a family `I` of `r` rows let `E_I` be the square matrix of these rows.

* `P0102.Reembed.adjRow E c`: the family of the entries of the row vectors `c * adj(E_I)`, for all
  `I`. Up to signs, the entries are the coordinates of the contraction of the exterior product of
  the columns of `E` with the form `c`. So for `c ≠ 0` they are Plücker coordinates of the kernel
  of `c` in `U`, and `h(E) - h(adjRow E c)` is, up to `ρ log r`, the integral of minus the
  logarithm of the norm of the form `c`. We call this difference the weight of `c`. The proofs do
  not use this meaning.
* `P0102.Reembed.adjMatrix E`: the matrix of the linear map `c ↦ adjRow E c`.
* `P0102.Reembed.adjMatrix_mul_transpose`: the entries of `adjMatrix E * Eᵀ` are minors of `E`.
* `P0102.Reembed.adjRow_ne_zero`: if `c ≠ 0`, then `adjRow E c ≠ 0`, because one of the matrices
  `E_I` is invertible.
* `P0102.Reembed.plucker_adjMatrix_le`: `h(adjMatrix E) ≤ (r - 1) h(E) + ρ log r!`. Proof: for
  rows `(I_t, k_t)` of `adjMatrix E` and rows `J` of `E`, the product of the two minors is the
  determinant of the matrix of the minors of `E` for the families `I_t` with the entry at `k_t`
  replaced by `J_s` (`P0102.Reembed.minors_adjMatrix_mul_minors`); this is a sum of `r!` products
  of `r` minors of `E`.
* `P0102.Reembed.exists_basis_adjRow_le`: if the defect in rank `r` is at most `c₀`, there is a
  basis `c_1, …, c_r` of `K ^ r` with `∑ h(adjRow E c_i) ≤ (r - 1) h(E) + ρ log r! + c₀ + ε`.
  So the weights of the forms `c_i` add up to at least `h(E) - ρ log r! - c₀ - ε`.
-/

@[expose] public noncomputable section

universe w

namespace P0102.Reembed

variable {K : Type w} [Field K] {M : Type*} {r : ℕ}

/-- The entries of the row vectors `c * adj(E_I)` for all families `I` of `r` rows of `E`. -/
def adjRow (E : Matrix M (Fin r) K) (c : Fin r → K) : (Fin r → M) × Fin r → K :=
  fun p => Matrix.vecMul c (E.submatrix p.1 id).adjugate p.2

/-- The matrix of the linear map `c ↦ adjRow E c`. -/
def adjMatrix (E : Matrix M (Fin r) K) : Matrix ((Fin r → M) × Fin r) (Fin r) K :=
  Matrix.of fun p j => (E.submatrix p.1 id).adjugate j p.2

/-- `adjMatrix E` is the matrix of the linear map `c ↦ adjRow E c`. -/
theorem adjMatrix_mulVec (E : Matrix M (Fin r) K) (c : Fin r → K) :
    (adjMatrix E).mulVec c = adjRow E c :=
  funext fun _ => dotProduct_comm _ _

/-- The entries of `adjMatrix E * Eᵀ` are minors of `E`. -/
theorem adjMatrix_mul_transpose (E : Matrix M (Fin r) K) (p : (Fin r → M) × Fin r) (m : M) :
    (adjMatrix E * E.transpose) p m = minors E (Function.update p.1 p.2 m) := by
  have h : E.submatrix (Function.update p.1 p.2 m) id =
      (E.submatrix p.1 id).updateRow p.2 (E m) := by
    ext i j
    obtain rfl | hi := eq_or_ne i p.2
    · simp
    · simp [hi]
  rw [minors, h, ← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose]
  rfl

/-- A matrix with `r` independent columns has an invertible square submatrix of size `r`. The set
of the rows can be infinite. -/
theorem exists_minors_apply_ne_zero {E : Matrix M (Fin r) K} (hE : LinearIndependent K E.col) :
    ∃ I : Fin r → M, minors E I ≠ 0 := by
  have htop : Submodule.span K (Set.range E.row) = ⊤ := by
    by_contra h
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have h1 : E.mulVec (fun j => f fun j' => if j = j' then 1 else 0) = E.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext m
      have h2 : f (E.row m) = 0 := hf (Submodule.subset_span ⟨m, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at h2
      exact h2
    have h3 := Matrix.mulVec_injective_iff.2 hE h1
    refine hf0 (LinearMap.ext fun v => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_eq_zero fun j _ => by rw [show f _ = 0 from congrFun h3 j, smul_zero]
  have key (n : ℕ) (hn : Module.finrank K (Submodule.span K (Set.range E.row)) = n) :
      ∃ I : Fin n → M, LinearIndependent K (E.row ∘ I) := by
    subst hn
    obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range E.row)
    choose I hI using hf
    exact ⟨I, by rwa [show E.row ∘ I = f from funext hI]⟩
  obtain ⟨I, hI⟩ := key r (by rw [htop, finrank_top, Module.finrank_fin_fun])
  have h2 : IsUnit (E.submatrix I id) := Matrix.linearIndependent_row_iff_isUnit.1 hI
  exact ⟨I, ((Matrix.isUnit_iff_isUnit_det _).1 h2).ne_zero⟩

/-- The family `adjRow E c` of a linear form `c ≠ 0` is not zero. -/
theorem adjRow_ne_zero {E : Matrix M (Fin r) K} (hE : LinearIndependent K E.col)
    {c : Fin r → K} (hc : c ≠ 0) : adjRow E c ≠ 0 := by
  intro h
  obtain ⟨I, hI⟩ := exists_minors_apply_ne_zero hE
  have h1 : Matrix.vecMul c (E.submatrix I id).adjugate = 0 := funext fun k => congrFun h (I, k)
  have h2 : minors E I • c = 0 := by
    rw [← Matrix.vecMul_one c, ← Matrix.vecMul_smul, minors, ← Matrix.adjugate_mul,
      ← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul]
  exact hc ((smul_eq_zero.1 h2).resolve_left hI)

/-- If the columns of `E` are independent, then so are the columns of `adjMatrix E`. -/
theorem linearIndependent_col_adjMatrix {E : Matrix M (Fin r) K}
    (hE : LinearIndependent K E.col) : LinearIndependent K (adjMatrix E).col := by
  rw [← Matrix.mulVec_injective_iff]
  refine (injective_iff_map_eq_zero (adjMatrix E).mulVecLin).2 fun c hc => ?_
  by_contra h
  exact adjRow_ne_zero hE h ((adjMatrix_mulVec E c).symm.trans hc)

/-- The product of a minor of `adjMatrix E` and a minor of `E` is the determinant of a matrix of
minors of `E`: for the rows `(I_t, k_t)` of the first minor and the rows `J_s` of the second one,
its entries are the minors for the families `I_t` with the entry at `k_t` replaced by `J_s`. -/
theorem minors_adjMatrix_mul_minors (E : Matrix M (Fin r) K)
    (I : Fin r → (Fin r → M) × Fin r) (J : Fin r → M) :
    minors (adjMatrix E) I * minors E J =
      (Matrix.of fun t s => minors E (Function.update (I t).1 (I t).2 (J s))).det := by
  rw [minors, minors, ← Matrix.det_transpose (E.submatrix J id), ← Matrix.det_mul]
  congr 1
  ext t s
  exact adjMatrix_mul_transpose E (I t) (J s)

variable {e : ℝ} (H : GVFHeight e K) [Finite M]

/-- The Plücker height of the adjugate matrix is at most `r - 1` times the one of the matrix,
up to `ρ log r!`. -/
theorem plucker_adjMatrix_le {E : Matrix M (Fin r) K} (hE : LinearIndependent K E.col) :
    H.plucker (adjMatrix E) ≤
      ((r : ℝ) - 1) * H.plucker E + H.rho * Real.log r.factorial := by
  have hE' := GVFHeight.minors_ne_zero hE
  have h : H.height (fun p : (Fin r → (Fin r → M) × Fin r) × (Fin r → M) =>
      minors (adjMatrix E) p.1 * minors E p.2) ≤
      H.height (fun g : Fin r → Fin r → M => ∏ s, minors E (g s)) +
        H.rho * Real.log r.factorial := by
    refine H.height_le_of_forall_sum_rho fun p =>
      ⟨Finset.univ.toList.map fun σ : Equiv.Perm (Fin r) => ((Equiv.Perm.sign σ : ℤ) : K) *
        ∏ s, minors E (Function.update (p.1 (σ s)).1 (p.1 (σ s)).2 (p.2 s)), ?_,
        fun a ha => ?_, ?_⟩
    · rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]
    · obtain ⟨σ, -, rfl⟩ := List.mem_map.1 ha
      refine .inr ⟨fun s => Function.update (p.1 (σ s)).1 (p.1 (σ s)).2 (p.2 s), ?_⟩
      obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign σ)
      · exact .inl (by simp [h])
      · exact .inr (by simp [h])
    · rw [Finset.sum_map_toList, minors_adjMatrix_mul_minors, Matrix.det_apply']
      rfl
  rw [H.height_prod (GVFHeight.minors_ne_zero (linearIndependent_col_adjMatrix hE)) hE',
    H.height_prod_pi hE'] at h
  rw [GVFHeight.plucker, GVFHeight.plucker]
  linarith

/-- A basis of linear forms whose weights add up to the Plücker height, up to the defect. -/
theorem exists_basis_adjRow_le {c₀ : ℝ} (hΔ : H.DefectLE r c₀) {E : Matrix M (Fin r) K}
    (hE : LinearIndependent K E.col) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Matrix (Fin r) (Fin r) K, C.det ≠ 0 ∧
      ∑ i, H.height (adjRow E fun j => C j i) ≤
        ((r : ℝ) - 1) * H.plucker E + H.rho * Real.log r.factorial + c₀ + ε := by
  obtain ⟨C, hC, h⟩ := hΔ.exists_colSum_le (linearIndependent_col_adjMatrix hE) hε
  have h1 : H.colSum (adjMatrix E * C) = ∑ i, H.height (adjRow E fun j => C j i) :=
    Finset.sum_congr rfl fun i _ => by rw [← adjMatrix_mulVec]; rfl
  exact ⟨C, hC, by linarith [plucker_adjMatrix_le H hE]⟩

end P0102.Reembed
