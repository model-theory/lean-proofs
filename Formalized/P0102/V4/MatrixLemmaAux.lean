module

public import Formalized.P0102.V4.Kernel

/-!
# Linear algebra for the matrix lemma

This file contains the linear algebra that the proof of the matrix lemma uses. It does not mention
monomials.

* The kernel of a matrix `E` with `p` linearly independent rows and `p + r` columns has the
  dimension `r`. So it is the column space of a matrix with `r` linearly independent columns, it
  is the column space of every such matrix `Y` with `E * Y = 0`, and it does not contain `r + 1`
  linearly independent vectors.
* A linearly independent family in a subspace is extended to a family of a given length by
  vectors of a second linearly independent family in the subspace
  (`P0102.exists_linearIndependent_sum_le`). The lemma bounds a sum of real numbers over the new
  family.
* For a matrix `G` with `p` rows and a vector `b`, the matrix `P0102.tensorRows G b` has the rows
  `G_l ⊗ b`. Its kernel consists of the matrices `M` with `G (M b) = 0`. If the rows of `G` are
  linearly independent, then the Plücker height of this kernel is the height of the tuple of the
  maximal minors of `G` plus `p h(b)`.
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w

namespace P0102

variable {K : Type w} [Field K] {ι : Type*} [Fintype ι]

/-- The kernel of a matrix with `p` linearly independent rows has the codimension `p`. -/
theorem finrank_ker_mulVecLin_add {p : ℕ} {E : Matrix (Fin p) ι K}
    (hE : LinearIndependent K E.row) :
    Module.finrank K (LinearMap.ker E.mulVecLin) + p = Fintype.card ι := by
  classical
  obtain ⟨X, hX⟩ := GVFHeight.exists_mul_eq_one_of_row hE
  have hs : LinearMap.range E.mulVecLin = ⊤ := by
    refine LinearMap.range_eq_top.2 fun w => ⟨X.mulVec w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hX, Matrix.one_mulVec]
  have h := E.mulVecLin.finrank_range_add_finrank_ker
  rw [hs, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at h
  omega

/-- The kernel of a matrix with linearly independent rows is the column space of a matrix with
linearly independent columns. -/
theorem exists_col_of_row {p r : ℕ} {E : Matrix (Fin p) ι K} (hE : LinearIndependent K E.row)
    (hd : p + r = Fintype.card ι) :
    ∃ Y : Matrix ι (Fin r) K, LinearIndependent K Y.col ∧ E * Y = 0 := by
  have hk : Module.finrank K (LinearMap.ker E.mulVecLin) = r := by
    have := finrank_ker_mulVecLin_add hE
    omega
  let bas := Module.finBasisOfFinrankEq K _ hk
  refine ⟨Matrix.of fun i j => (bas j : ι → K) i, ?_, ?_⟩
  · exact bas.linearIndependent.map' (LinearMap.ker E.mulVecLin).subtype
      (Submodule.ker_subtype _)
  · ext l j
    have h : E.mulVec (bas j : ι → K) = 0 := (bas j).2
    exact congrFun h l

/-- A matrix with linearly independent columns is annihilated by a matrix with linearly
independent rows and the complementary number of rows. -/
theorem exists_row_of_col {p r : ℕ} {Y : Matrix ι (Fin r) K} (hY : LinearIndependent K Y.col)
    (hd : p + r = Fintype.card ι) :
    ∃ E : Matrix (Fin p) ι K, LinearIndependent K E.row ∧ E * Y = 0 := by
  obtain ⟨Z, hZ, h⟩ := exists_col_of_row (E := Y.transpose) (r := p) hY (by omega)
  refine ⟨Z.transpose, hZ, ?_⟩
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose, h,
    Matrix.transpose_zero]

/-- If `E * Y = 0` and the ranks fit, then every vector of the kernel of `E` is a combination of
the columns of `Y`. -/
theorem exists_mulVec_eq_of_mulVec_eq_zero {p r : ℕ} {E : Matrix (Fin p) ι K}
    {Y : Matrix ι (Fin r) K} (hE : LinearIndependent K E.row) (hY : LinearIndependent K Y.col)
    (h : E * Y = 0) (hd : p + r = Fintype.card ι) {v : ι → K} (hv : E.mulVec v = 0) :
    ∃ c : Fin r → K, v = Y.mulVec c := by
  have hle : LinearMap.range Y.mulVecLin ≤ LinearMap.ker E.mulVecLin := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      h, Matrix.zero_mulVec]
  have h1 : Module.finrank K (LinearMap.range Y.mulVecLin) = r := by
    rw [LinearMap.finrank_range_of_inj (Matrix.mulVec_injective_iff.2 hY),
      Module.finrank_fin_fun]
  have h2 := finrank_ker_mulVecLin_add hE
  have h3 := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have h4 : v ∈ LinearMap.range Y.mulVecLin := by
    rw [h3]
    exact hv
  obtain ⟨c, hc⟩ := h4
  exact ⟨c, hc.symm⟩

/-- The kernel of a matrix with `p` linearly independent rows and `p + r` columns does not
contain `r + 1` linearly independent vectors. -/
theorem exists_mulVec_col_ne_zero {p r : ℕ} {E : Matrix (Fin p) ι K}
    (hE : LinearIndependent K E.row) (hd : p + r = Fintype.card ι)
    {Y : Matrix ι (Fin (r + 1)) K} (hY : LinearIndependent K Y.col) :
    ∃ j, E.mulVec (Y.col j) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let u : Fin (r + 1) → LinearMap.ker E.mulVecLin := fun j => ⟨Y.col j, hcon j⟩
  have hu : LinearIndependent K u :=
    LinearIndependent.of_comp (LinearMap.ker E.mulVecLin).subtype hY
  have h1 := hu.fintype_card_le_finrank
  have h2 := finrank_ker_mulVecLin_add hE
  rw [Fintype.card_fin] at h1
  omega

/-- The exchange lemma with a bound. Let `ω` be `d` linearly independent vectors of a subspace `V`
on which a function `φ` is at most `B`. Then every linearly independent family `u` of `j` vectors
of `V` extends to one of `d` vectors of `V`, and the sum of the values of `φ` grows by at most
`(d - j) B`. -/
theorem exists_linearIndependent_sum_le {X : Type*} [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (V : Submodule K X) (φ : X → ℝ) {B : ℝ} {d : ℕ} {Ω : Type*}
    [Fintype Ω] (hΩ : Fintype.card Ω = d) {ω : Ω → X} (hω : LinearIndependent K ω)
    (hV : ∀ l, ω l ∈ V) (hB : ∀ l, φ (ω l) ≤ B) (n : ℕ) :
    ∀ (j : ℕ) (_ : j + n = d) (u : Fin j → X), LinearIndependent K u → (∀ i, u i ∈ V) →
      ∃ w : Fin d → X, LinearIndependent K w ∧ (∀ i, w i ∈ V) ∧
        ∑ i, φ (w i) ≤ ∑ i, φ (u i) + n * B := by
  induction n with
  | zero =>
    intro j hj u hu huV
    obtain rfl : j = d := by omega
    exact ⟨u, hu, huV, by simp⟩
  | succ n ih =>
    intro j hj u hu huV
    obtain ⟨l, hl⟩ : ∃ l, ω l ∉ Submodule.span K (Set.range u) := by
      by_contra hcon
      push Not at hcon
      have h1 : Submodule.span K (Set.range ω) ≤ Submodule.span K (Set.range u) :=
        Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hcon l)
      have h2 := Submodule.finrank_mono h1
      rw [finrank_span_eq_card hω, finrank_span_eq_card hu, Fintype.card_fin, hΩ] at h2
      omega
    obtain ⟨w, hw, hwV, hsum⟩ := ih (j + 1) (by omega) (Fin.cons (ω l) u)
      (linearIndependent_finCons.2 ⟨hu, hl⟩) (Fin.cases (hV l) huV)
    refine ⟨w, hw, hwV, hsum.trans ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    push_cast
    linarith [hB l]

/-! ### The rows `G_l ⊗ b` -/

variable {σ R : Type*} [Fintype σ] [Fintype R]

/-- The matrix with the rows `G_l ⊗ b`: its entry in the row `l` and in the column `(i, q)` is
`G l i * b q`. -/
def tensorRows {p : ℕ} (G : Matrix (Fin p) σ K) (b : R → K) : Matrix (Fin p) (σ × R) K :=
  Matrix.of fun l q => G l q.1 * b q.2

/-- The matrix `tensorRows G b` maps a matrix `M`, written as a vector, to `G (M b)`. -/
theorem tensorRows_mulVec {p : ℕ} (G : Matrix (Fin p) σ K) (b : R → K) (v : σ × R → K) :
    (tensorRows G b).mulVec v = G.mulVec ((Matrix.of fun i q => v (i, q)).mulVec b) := by
  ext l
  simp only [Matrix.mulVec, dotProduct, tensorRows, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => by ring

omit [Fintype σ] [Fintype R] in
/-- If the rows of `G` are linearly independent and `b` is not zero, then the rows of
`tensorRows G b` are linearly independent. -/
theorem linearIndependent_row_tensorRows {p : ℕ} {G : Matrix (Fin p) σ K}
    (hG : LinearIndependent K G.row) {b : R → K} (hb : b ≠ 0) :
    LinearIndependent K (tensorRows G b).row := by
  obtain ⟨q₀, hq₀⟩ := Function.ne_iff.1 hb
  let φ : (σ × R → K) →ₗ[K] (σ → K) :=
    (b q₀)⁻¹ • LinearMap.funLeft K K fun i : σ => (i, q₀)
  refine LinearIndependent.of_comp φ ?_
  have h : φ ∘ (tensorRows G b).row = G.row := by
    funext l
    ext i
    simp only [Function.comp_apply, φ, LinearMap.smul_apply, LinearMap.funLeft_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.row_apply, tensorRows, Matrix.of_apply]
    field_simp [show b q₀ ≠ 0 from hq₀]
  rw [h]
  exact hG

omit [Fintype σ] [Fintype R] in
/-- A maximal minor of `tensorRows G b` is a maximal minor of `G` times a product of entries of
`b`. -/
theorem minors_transpose_tensorRows {p : ℕ} (G : Matrix (Fin p) σ K) (b : R → K)
    (f : Fin p → σ × R) :
    minors (tensorRows G b).transpose f =
      minors G.transpose (fun j => (f j).1) * ∏ j, b (f j).2 := by
  rw [minors, minors, mul_comm, ← Matrix.det_mul_column]
  refine congrArg Matrix.det ?_
  ext i j
  simp [tensorRows, mul_comm]

/-- The rows of the identity matrix are linearly independent. -/
theorem linearIndependent_row_one (s : ℕ) :
    LinearIndependent K (1 : Matrix (Fin s) (Fin s) K).row := by
  have h : (1 : Matrix (Fin s) (Fin s) K).row = Pi.basisFun K (Fin s) := by
    funext i
    ext j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [h]
  exact (Pi.basisFun K (Fin s)).linearIndependent

omit [Fintype ι] in
/-- The columns of `Y * C` are linearly independent, if those of `Y` are and `C` is
invertible. -/
theorem linearIndependent_col_mul {r : ℕ} {Y : Matrix ι (Fin r) K}
    (hY : LinearIndependent K Y.col) {C : Matrix (Fin r) (Fin r) K} (hC : C.det ≠ 0) :
    LinearIndependent K (Y * C).col := by
  refine Matrix.mulVec_injective_iff.1 ?_
  have h : (Y * C).mulVec = Y.mulVec ∘ C.mulVec :=
    funext fun v => (Matrix.mulVec_mulVec v Y C).symm
  rw [h]
  exact (Matrix.mulVec_injective_iff.2 hY).comp
    (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det C).2 (IsUnit.mk0 _ hC)))

namespace GVFHeight

variable {e : ℝ} (H : GVFHeight e K)

/-- The height of the tuple of the maximal minors of `tensorRows G b`. -/
theorem height_minors_tensorRows {p : ℕ} {G : Matrix (Fin p) σ K}
    (hG : LinearIndependent K G.row) {b : R → K} (hb : b ≠ 0) :
    H.height (minors (tensorRows G b).transpose) =
      H.height (minors G.transpose) + p * H.height b := by
  have h1 : minors (tensorRows G b).transpose =
      (fun P : (Fin p → σ) × (Fin p → R) => minors G.transpose P.1 * ∏ j, b (P.2 j)) ∘
        Equiv.arrowProdEquivProdArrow (Fin p) (fun _ => σ) fun _ => R := by
    funext f
    exact minors_transpose_tensorRows G b f
  have h2 : (fun g : Fin p → R => ∏ j, b (g j)) ≠ 0 := by
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.1 hb
    refine Function.ne_iff.2 ⟨fun _ => q₀, ?_⟩
    simp only [Pi.zero_apply, Finset.prod_const]
    exact pow_ne_zero _ hq₀
  rw [h1, H.height_comp_equiv, H.height_prod (minors_ne_zero (Y := G.transpose) hG) h2,
    H.height_prod_pi hb]

/-- The Plücker height of the space of the matrices `M` with `G (M b) = 0`. -/
theorem plucker_eq_of_tensorRows_mul_eq_zero {p r : ℕ} {G : Matrix (Fin p) σ K}
    (hG : LinearIndependent K G.row) {b : R → K} (hb : b ≠ 0) {Y : Matrix (σ × R) (Fin r) K}
    (hY : LinearIndependent K Y.col) (h : tensorRows G b * Y = 0)
    (hd : p + r = Fintype.card σ * Fintype.card R) :
    H.plucker Y = H.height (minors G.transpose) + p * H.height b := by
  rw [H.plucker_eq_height_minors_of_mul_eq_zero (linearIndependent_row_tensorRows hG hb) hY h
    (by rw [Fintype.card_prod, hd]), H.height_minors_tensorRows hG hb]

/-- The tuple of the minors of size `s` of the identity matrix of size `s` has the height `0`. -/
theorem height_minors_one (s : ℕ) :
    H.height (minors (1 : Matrix (Fin s) (Fin s) K).transpose) = 0 := by
  have hE := linearIndependent_row_one (K := K) s
  have hY : LinearIndependent K (0 : Matrix (Fin s) (Fin 0) K).col := linearIndependent_empty_type
  rw [← H.plucker_eq_height_minors_of_mul_eq_zero hE hY (by ext i j; exact j.elim0) (by simp),
    plucker]
  exact H.height_of_unique (by simp [minors])

/-- If the kernel of a matrix `G` with `s` columns and `s - 1` linearly independent rows contains
a nonzero vector `g`, then the tuple of the maximal minors of `G` has the height of `g`. -/
theorem height_minors_of_mulVec_eq_zero {p s : ℕ} {G : Matrix (Fin p) (Fin s) K}
    (hG : LinearIndependent K G.row) {g : Fin s → K} (hg : g ≠ 0) (h : G.mulVec g = 0)
    (hd : p + 1 = s) : H.height (minors G.transpose) = H.height g := by
  let Y : Matrix (Fin s) (Fin 1) K := Matrix.of fun i _ => g i
  have hY : LinearIndependent K Y.col := by
    have h1 : Y.col = fun _ => g := rfl
    rw [h1]
    exact LinearIndependent.of_subsingleton 0 hg
  have h0 : G * Y = 0 := by
    ext l j
    exact congrFun h l
  rw [← H.plucker_eq_height_minors_of_mul_eq_zero hG hY h0 (by simp [hd]), plucker]
  have h2 : g = minors Y ∘ fun i (_ : Fin 1) => i := by
    funext i
    simp [minors, Y]
  rw [h2]
  exact (H.height_comp_equiv (Equiv.funUnique (Fin 1) (Fin s)).symm _).symm

end GVFHeight

end P0102
