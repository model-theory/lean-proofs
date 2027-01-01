module

public import Formalized.P0102.FunctionField.Main
public import Formalized.P0102.NumberField.Minima
public import Formalized.P0102.NumberField.Dominate

/-!
# Small bases over the algebraic numbers, from the first absolute minimum

Let `K` be a number field and let `A` be an invertible matrix of size `r` over the adeles of `K`.
For a vector `y` with coordinates in a finite extension of `K` the height `Matrix.adelicHeight A y`
is the product over all places of the norms of `A y`, with the Euclidean norm at the infinite places
and the maximum norm at the finite places. The pair `(K ^ r, A)` is a Hermitian adelic bundle, and
its height is the idele norm of `det A` to the power `1 / [K : ℚ]`.

`P0102.FirstMinimum` is the following statement: every such bundle has a nonzero vector over a
finite extension of `K` whose height is at most `√r` times the `r`-th root of the height of the
bundle, up to a factor that is arbitrarily close to `1`. This is the absolute Siegel lemma in the
form of É. Gaudron and G. Rémond, who deduce it from a theorem of S. Zhang; the references are in
the file `Formalized.P0102.NumberField.Minima`. It is not proved here. It is the hypothesis of the
main theorems.

From `P0102.FirstMinimum` it follows that in the field `ℚ^alg[a]` every subspace of dimension `r`
has bases whose heights have a sum that is at most the Plücker height of the subspace plus
`ρ r log r`, up to any `ε > 0` (`P0102.standard_defect_rat_of_firstMinimum`). This is the half of
Proposition 2.8 of the paper on P0102 that concerns the algebraic numbers.

The proof has three steps. A twist of the norms at the infinite places gives, from the bound for
the first minimum, a basis whose heights have a product of at most `√r ^ r` times the height of the
bundle. For a subspace of `K ^ m` with a basis matrix `U` one chooses at every place `r` rows of `U`
whose minor is the largest; these submatrices form the matrix `A`, the height of the bundle is the
Plücker height of the subspace, and the height of `U y` is at most `√r` times the height of `y`.
-/

@[expose] public section

open IsDedekindDomain Module NumberField TauCeti
open scoped Matrix

namespace P0102

open GVFHeight

/-- The Weil height of the image in `ℚ^alg` of a nonzero tuple over a number field `L` is the
logarithmic height over `L` divided by the degree of `L`. -/
theorem weilHeight_height_comp {L : Type*} [Field L] [NumberField L] {ι : Type*} [Finite ι]
    (σ : L →+* Qbar) {x : ι → L} (hx : x ≠ 0) :
    weilHeight.height (σ ∘ x) = Height.logHeight x / finrank ℚ L := by
  have h : (σ ∘ x) ∘ (Finite.equivFin ι).symm ≠ 0 := fun h0 => hx <| funext fun i => by
    have h1 := congrFun h0 (Finite.equivFin ι i)
    simpa using h1
  rw [weilHeight.height_eq (Finite.equivFin ι).symm, weilHeight_toFun h, Function.comp_assoc,
    absLogHeight_comp_ringHom, Height.logHeight_comp_equiv]

/-- The columns of a basis matrix of a subspace are not zero. -/
theorem col_mul_ne_zero {K : Type*} [Field K] {m r : ℕ} {Y : Matrix (Fin m) (Fin r) K}
    (hY : LinearIndependent K Y.col) {C : Matrix (Fin r) (Fin r) K} (hC : C.det ≠ 0)
    (j : Fin r) : (fun i => (Y * C) i j) ≠ 0 := by
  have h1 : minors (Y * C) ≠ 0 := by
    obtain ⟨f, hf⟩ := Function.ne_iff.1 (minors_ne_zero hY)
    rw [minors_mul_right]
    exact Function.ne_iff.2 ⟨f, mul_ne_zero hC hf⟩
  exact (linearIndependent_col_iff.2 h1).ne_zero j

/-- If the first absolute minimum satisfies the bound of Zhang, then the defect of the algebraic
numbers with the Weil height in rank `r` is at most `r log r`. -/
theorem weilHeight_defectLE (hFM : FirstMinimum) (r : ℕ) (hr : 1 ≤ r) :
    weilHeight.DefectLE r (r * Real.log r) := by
  intro m Y hY ε hε
  obtain ⟨F, _, U, hU⟩ := exists_numberField (fun p : Fin m × Fin r => Y p.1 p.2)
  let V : Matrix (Fin m) (Fin r) F := Matrix.of fun i j => U (i, j)
  have hYV : Y = V.map (algebraMap F Qbar) := Matrix.ext fun i j => congrFun hU (i, j)
  have hminY : minors Y = algebraMap F Qbar ∘ minors V := by
    rw [hYV]
    exact minors_map _ V
  have hV : minors V ≠ 0 := fun h => minors_ne_zero hY <| by
    rw [hminY, h]
    funext f
    simp
  obtain ⟨A, hA1, hA2⟩ := exists_dominating V hV
  obtain ⟨c, hc, hcA⟩ := exists_pos_le_adelicHeight A
  obtain ⟨L, _, _, _, y, hy, hprod⟩ := hFM.exists_basis hr A hε
  have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
  let σ : L →ₐ[F] Qbar := IsAlgClosed.lift
  let C : Matrix (Fin r) (Fin r) Qbar := Matrix.of fun i j => σ (y j i)
  have hdet : C.det ≠ 0 := by
    have h1 : (Matrix.of y).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hy)).ne_zero
    have h2 : C = (σ : L →+* Qbar).mapMatrix (Matrix.of y).transpose := rfl
    rw [h2, ← RingHom.map_det, Matrix.det_transpose]
    exact (map_ne_zero _).2 h1
  have hcol (j : Fin r) : (fun i => (Y * C) i j) = (σ : L →+* Qbar) ∘
      (V.map (algebraMap F L) *ᵥ y j) := by
    funext i
    simp [hYV, Matrix.mul_apply, Matrix.mulVec, dotProduct, C]
  have hne (j : Fin r) : V.map (algebraMap F L) *ᵥ y j ≠ 0 := fun h0 =>
    col_mul_ne_zero hY hdet j <| by
      rw [hcol, h0]
      funext i
      simp
  have hpos (j : Fin r) : 0 < Matrix.adelicHeight
      (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 F) F)) (y j) :=
    hc.trans_le (hcA L (y j) (hy.ne_zero j))
  have hH : (0 : ℝ) < (GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det A) : ℝ) ^
      ((finrank ℚ F : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))) _
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine ⟨C, hdet, ?_⟩
  have h1 : weilHeight.colSum (Y * C) ≤ ∑ j : Fin r, (Real.log (Matrix.adelicHeight
      (A : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 F) F)) (y j)) + Real.log r / 2) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hcol, weilHeight_height_comp _ (hne j)]
    exact hA2 L (y j) (hy.ne_zero j)
  have h2 : weilHeight.plucker Y = Height.logHeight (minors V) / finrank ℚ F := by
    rw [plucker, hminY]
    exact weilHeight_height_comp _ hV
  have h3 := Real.log_le_log (Finset.prod_pos fun j _ => hpos j) hprod
  rw [Real.log_prod (fun j _ => (hpos j).ne'), Real.log_mul (by positivity) hH.ne',
    Real.log_mul (Real.exp_pos ε).ne' (by positivity), Real.log_exp, Real.log_pow,
    Real.log_sqrt hr0.le, hA1, ← h2] at h3
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  linarith

/-- If the first absolute minimum satisfies the bound of Zhang, then the defect of the field
`ℚ^alg[a]` in rank `r` is at most `ρ r log r`. -/
theorem heightStdQ_defectLE (hFM : FirstMinimum) {a e : ℝ} (ha : 0 < a)
    (hae : a * Real.log 2 ≤ e) (r : ℕ) (hr : 1 ≤ r) :
    (heightStdQ ha hae).DefectLE r ((heightStdQ ha hae).rho * r * Real.log r) := by
  have hh {ι : Type} [Finite ι] {x : ι → Qbar} (hx : x ≠ 0) :
      (heightStdQ ha hae).height x = a * weilHeight.height x :=
    weilHeight.smul_toFun ha fun h0 => hx <| funext fun i => by
      have h1 := congrFun h0 (Finite.equivFin ι i)
      simpa using h1
  have hrho : (heightStdQ ha hae).rho = a := by
    rw [rho, heightStdQ_ht, weilHeight_ht_two,
      mul_div_assoc, div_self (Real.log_pos one_lt_two).ne', mul_one]
  intro m Y hY ε hε
  obtain ⟨C, hC, hle⟩ := weilHeight_defectLE hFM r hr m Y hY (ε / a) (div_pos hε ha)
  refine ⟨C, hC, ?_⟩
  have h1 : (heightStdQ ha hae).colSum (Y * C) = a * weilHeight.colSum (Y * C) := by
    rw [colSum, colSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hh (col_mul_ne_zero hY hC j)
  rw [h1, plucker, hh (minors_ne_zero hY), hrho]
  have h2 := mul_le_mul_of_nonneg_left hle ha.le
  rw [mul_add, mul_add, mul_div_cancel₀ _ ha.ne'] at h2
  exact h2.trans_eq (by rw [plucker]; ring)

/-- If the first absolute minimum satisfies the bound of Zhang, then every field with a global
height that gives the structure `ℚ^alg[a]` has a defect of at most `ρ r log r` in rank `r`. -/
theorem standard_defect_rat_of_firstMinimum (hFM : FirstMinimum) {e : ℝ} {k : Type} [Field k]
    (h : GVFHeight e k) {a : ℝ} (ha : 0 < a) (hae : a * Real.log 2 ≤ e)
    (hS : h.toStr = stdQ ha hae) (r : ℕ) (hr : 1 ≤ r) :
    h.DefectLE r (h.rho * r * Real.log r) := by
  have h1 := heightStdQ_defectLE hFM ha hae r hr
  have h2 : h.rho = (heightStdQ ha hae).rho := by
    obtain ⟨f, -⟩ := exists_emb_surjective hS
    exact (rho_eq_of_ringHom h (f := ringHomOfEmb f) fun x => toFun_ringHomOfEmb f x).symm
  rw [h2]
  exact h1.of_toStr_eq hS

end P0102
