module

public import Formalized.P0102.PropertyU.Tuples
public import Formalized.P0102.PropertyU.Step

/-!
# A lower bound for the arithmetic Hilbert function by independent sections

Let `p` be a tuple of elements of an extension `F` of `K` and `l` a number. Let `s_σ`, for `σ` in
a finite set `S`, be elements of `F` that are linearly independent over `K`, and suppose that for
every `σ` there are monomials of degree `l` in `p` with the values `v_σ(t) s_σ`, for a nonzero
family `v_σ` of elements of `K`. Then

`∑_σ h(v_σ) ≤ h_p(l)`.

In the words of the paper: `s_σ` is a section of weight at least `h(v_σ)`, and the arithmetic
Hilbert function is at least the sum of the weights of independent sections.

* `P0102.Reembed.subHeight_diag`: the space of the families `(y_σ v_σ(t))_{σ, t}`, for `y` in
  `K ^ S`, has the Plücker height `∑ h(v_σ)`. Proof: a minor of its basis is zero or, up to the
  sign, a product of one entry of every `v_σ` (`P0102.Reembed.minors_diagMatrix_eq`), and every
  such product is a minor (`P0102.Reembed.minors_diagMatrix`).
* `P0102.Reembed.sum_height_le_secHeight`: the bound. Proof: restrict the families `(φ(m))_m`, for
  the linear forms `φ`, to the chosen monomials. The restriction does not raise the Plücker height
  (`P0102.GVFHeight.subHeight_formValues_le`), and its image is the space above, because the
  values `φ(s_σ)` are arbitrary (`P0102.Reembed.formValues_smul`).
-/

@[expose] public noncomputable section

universe w

namespace P0102.Reembed

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K)

/-- The linear map `y ↦ (y_σ v_σ(t))_{σ, t}`. -/
def diagMap {S T : Type*} (v : S → T → K) : (S → K) →ₗ[K] (S × T → K) where
  toFun y p := y p.1 * v p.1 p.2
  map_add' y y' := funext fun p => add_mul (y p.1) (y' p.1) (v p.1 p.2)
  map_smul' c y := funext fun p => mul_assoc c (y p.1) (v p.1 p.2)

/-- The map `y ↦ (y_σ v_σ(t))_{σ, t}` is injective if no family `v_σ` is zero. -/
theorem diagMap_injective {S T : Type*} {v : S → T → K} (hv : ∀ σ, v σ ≠ 0) :
    Function.Injective (diagMap v) := by
  intro y y' h
  funext σ
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (hv σ)
  exact mul_right_cancel₀ ht (congrFun h (σ, t))

/-- The matrix of `diagMap v`, with the columns numbered by `b`: in the row `(σ, t)` there is the
entry `v_σ(t)` in the column of `σ`, and the other entries are zero. -/
def diagMatrix {S T : Type*} {r : ℕ} (b : Fin r ≃ S) (v : S → T → K) :
    Matrix (S × T) (Fin r) K :=
  Matrix.of fun q j => if b.symm q.1 = j then v q.1 q.2 else 0

/-- The columns of `diagMatrix b v` are the images of the standard basis under `diagMap v`. -/
theorem col_diagMatrix {S T : Type*} [Finite S] {r : ℕ} (b : Fin r ≃ S) (v : S → T → K) :
    (diagMatrix b v).col = diagMap v ∘ (Pi.basisFun K S).reindex b.symm := by
  classical
  funext j q
  simp [diagMatrix, diagMap, Matrix.col, Pi.single_apply, Equiv.symm_apply_eq]

/-- The minor of `diagMatrix b v` for one row `(σ, t_σ)` for every `σ` is the product of the
entries `v_σ(t_σ)`. -/
theorem minors_diagMatrix {S T : Type*} {r : ℕ} (b : Fin r ≃ S) (v : S → T → K)
    (t : Fin r → T) : minors (diagMatrix b v) (fun j => (b j, t j)) = ∏ j, v (b j) (t j) := by
  rw [← Matrix.det_diagonal, minors]
  congr 1
  ext i j
  simp [diagMatrix, Matrix.diagonal_apply]

/-- Every minor of `diagMatrix b v` is zero or, up to the sign, a product of one entry of every
`v_σ`. -/
theorem minors_diagMatrix_eq {S T : Type*} {r : ℕ} (b : Fin r ≃ S) (v : S → T → K)
    (f : Fin r → S × T) : minors (diagMatrix b v) f = 0 ∨ ∃ t : Fin r → T,
      minors (diagMatrix b v) f = ∏ j, v (b j) (t j) ∨
        minors (diagMatrix b v) f = -∏ j, v (b j) (t j) := by
  by_cases h : Function.Bijective fun i => b.symm (f i).1
  · set π : Equiv.Perm (Fin r) := Equiv.ofBijective _ h with hπ
    have h1 (i : Fin r) : f i = (b (π i), (f i).2) := by simp [hπ]
    have h2 : (diagMatrix b v).submatrix f id =
        ((diagMatrix b v).submatrix (fun j => (b j, (f (π.symm j)).2)) id).submatrix π id := by
      ext i j
      rw [Matrix.submatrix_submatrix, Matrix.submatrix_apply, Matrix.submatrix_apply]
      simp [← h1]
    refine .inr ⟨fun j => (f (π.symm j)).2, ?_⟩
    rw [← minors_diagMatrix b v fun j => (f (π.symm j)).2, minors, minors, h2,
      Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h3 | h3 <;> simp [h3]
  · have h1 : ¬Function.Surjective fun i => b.symm (f i).1 := fun h2 =>
      h ⟨Finite.injective_iff_surjective.2 h2, h2⟩
    obtain ⟨j, hj⟩ := not_forall.1 h1
    exact .inl (Matrix.det_eq_zero_of_column_eq_zero j fun i =>
      ite_eq_right fun h2 => hj ⟨i, h2⟩)

/-- The Plücker height of the space of the families `(y_σ v_σ(t))`. -/
theorem subHeight_diag {S T : Type*} [Fintype S] [Finite T] {v : S → T → K}
    (hv : ∀ σ, v σ ≠ 0) :
    H.subHeight (LinearMap.range (diagMap v)) = ∑ σ, H.height (v σ) := by
  set b := (Fintype.equivFin S).symm
  have h1 : LinearIndependent K (diagMatrix b v).col := by
    rw [col_diagMatrix]
    exact ((Pi.basisFun K S).reindex b.symm).linearIndependent.map' _
      (LinearMap.ker_eq_bot.2 (diagMap_injective hv))
  have h2 : Submodule.span K (Set.range (diagMatrix b v).col) = LinearMap.range (diagMap v) := by
    rw [col_diagMatrix, Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq,
      Submodule.map_top]
  rw [← h2, H.subHeight_eq_plucker _ h1, ← Equiv.sum_comp b,
    ← H.height_pi_prod (x := fun j => v (b j)) fun j => hv (b j)]
  refine le_antisymm (H.height_le_of_forall (minors_diagMatrix_eq b v)) ?_
  rw [← funext (minors_diagMatrix b v)]
  exact H.height_comp_le (fun (t : Fin (Fintype.card S) → T) j => (b j, t j))
    (minors (diagMatrix b v))

variable {F : Type*} [Field F] [Algebra K F]

/-- Let the elements `s_σ` be linearly independent. The families `(φ(v_σ(t) s_σ))_{σ, t}`, for
the linear forms `φ`, are all families `(y_σ v_σ(t))_{σ, t}`, because the values `φ(s_σ)` are
arbitrary. -/
theorem formValues_smul {S T : Type*} {s : S → F} (hs : LinearIndependent K s) (v : S → T → K) :
    formValues K (fun q : S × T => v q.1 q.2 • s q.1) = LinearMap.range (diagMap v) := by
  ext c
  rw [mem_formValues, LinearMap.mem_range]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ ∘ s, funext fun q => ?_⟩
    rw [hφ, map_smul, smul_eq_mul, mul_comm]
    rfl
  · rintro ⟨y, rfl⟩
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Module.Basis.span hs).constr K y)
    refine ⟨φ, fun q => ?_⟩
    have h1 : φ (s q.1) = y q.1 := by
      rw [← (Module.Basis.span hs).constr_basis K y q.1, ← hφ]
      simp [Module.Basis.span_apply]
    rw [map_smul, h1, smul_eq_mul, mul_comm]
    rfl

variable {τ : Type*} [Finite τ]

/-- The arithmetic Hilbert function is at least the sum of the weights of independent
sections. -/
theorem sum_height_le_secHeight (p : τ → F) (l : ℕ) {S T : Type*} [Fintype S] [Finite T]
    (word : S → T → Fin l → τ) {s : S → F} (hs : LinearIndependent K s) {v : S → T → K}
    (hv : ∀ σ, v σ ≠ 0) (h : ∀ σ t, tpow p l (word σ t) = v σ t • s σ) :
    ∑ σ, H.height (v σ) ≤ secHeight H p l := by
  rw [secHeight_eq_subHeight, ← subHeight_diag H hv, ← formValues_smul hs]
  refine H.subHeight_formValues_le ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨word q.1 q.2, h q.1 q.2⟩

end P0102.Reembed
