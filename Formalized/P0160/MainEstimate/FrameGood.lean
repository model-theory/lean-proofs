module

public import Formalized.P0160.MainEstimate.FramePlaces
public import Formalized.P0160.MainEstimate.CurveFrame
public import Formalized.P0160.MainEstimate.StageExists

/-!
# From an integral frame to a good matrix

Clear the denominators of the frame with a common factor `d`. For its left inverse divided by `d`,
take a tuple over the coefficient field that bounds its entries at all Gauss places. The product
of this tuple with the rows of the scaled frame is the value of a good matrix.
-/

@[expose] public section

open MeasureTheory Matrix Polynomial

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T E : Subfield S.L}
  {Γ : CurvePoint S a b T} {R : S.H.Repr} {P : Finset ℚ} {ι : Type*} [Fintype ι] {r : ℕ}

/-- Build a good matrix once the bounding tuple and the polynomial entries are given. -/
theorem CurvePoint.exists_goodMatrix [Countable S.L] (R : S.H.Repr)
    (hT : IsBase S a b T) (h0 : a < 0 ∧ 0 < b) (hr : 0 < r)
    (hP : ∀ p ∈ P, 0 < p ∧ p < b) (Γ : CurvePoint S a b T)
    {X : Matrix ι (Fin r) S.L} {Z : Matrix (Fin r) ι S.L} (hZX : Z * X = 1)
    (hX : ∀ s i, IsIntegral (Algebra.adjoin (T ⊔ S.sector a b P : Subfield S.L) {Γ.t}) (X s i))
    (hZ : ∀ i s, IsIntegral (Algebra.adjoin (T ⊔ S.sector a b P : Subfield S.L) {Γ.t}) (Z i s))
    {d : S.L} (hd : d ≠ 0)
    (hdV : d ∈ Subfield.closure
      (((T ⊔ S.sector a b P : Subfield S.L) : Set S.L) ∪ {Γ.t, Γ.z}))
    {U : ι × Fin r → Polynomial (Polynomial S.L)}
    (hU : ∀ p, U p ∈ polyRing (T ⊔ S.sector a b P).toSubring ∧
      aevalAeval Γ.t Γ.z (U p) = d * X p.1 p.2)
    {n : ℕ} {c : Option (Fin n) → S.L} (hc : c none = 1)
    (hcF : ∀ j, c j ∈ T ⊔ S.sector a b P)
    (hbound : ∀ (v : AbsoluteValue S.L ℝ), GaussPlace v (T ⊔ S.sector a b P) Γ.t Γ.z Γ.G →
      ∀ i s, v ((d⁻¹ • Z) i s) ≤ ⨆ q, v (c q))
    {m : ℕ} (u : ι × Option (Fin n) ≃ Fin m) :
    ∃ M : GoodMatrix Γ R P m r, M.val = expandRows u c (d • X) := by
  let Y : Matrix (Fin m) (Fin r) (Polynomial (Polynomial S.L)) :=
    Matrix.of fun s i => C (C (c (u.symm s).2)) * U ((u.symm s).1, i)
  have hY (s i) : Y s i ∈ polyRing (T ⊔ S.sector a b P).toSubring :=
    mul_mem (C_mem_polyRing (hcF _)) (hU _).1
  have heq : (Matrix.of fun s i => aevalAeval Γ.t Γ.z (Y s i)) =
      expandRows u c (d • X) := by
    ext s i
    change aevalAeval Γ.t Γ.z (C (C (c (u.symm s).2)) * U ((u.symm s).1, i)) =
      c (u.symm s).2 * (d * X (u.symm s).1 i)
    rw [map_mul, aevalAeval_C, Polynomial.aeval_C, (hU _).2]
    rfl
  have hZX' : d⁻¹ • Z * (d • X) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hd, hZX]
  have hdet := exists_minor_expandRows u hc (exists_minor_of_left_inverse hZX')
  obtain ⟨f, hf⟩ := exists_minor_of_left_inverse hZX
  have : Nonempty ι := ⟨f ⟨0, hr⟩⟩
  refine ⟨⟨Y, d, hY, hdV, hd, ?_, ?_, ?_⟩, heq⟩
  · rw [← heq] at hdet
    exact hdet
  · refine Filter.Eventually.of_forall fun w hw hF => ?_
    have hv := hw.isNonarchimedean
    have h1 (s i) := abv_le_one_of_integral hv hF (hw.abv_le_one Γ.t_mem) (hX s i)
    have h2 (i s) := abv_le_one_of_integral hv hF (hw.abv_le_one Γ.t_mem) (hZ i s)
    refine ⟨fun s i => ?_, ?_⟩
    · have h3 : R.abv w (c (u.symm s).2) ≤ 1 :=
        TrivOn.abv_le_one (v := R.abv w) (E := T ⊔ S.sector a b P) hF (hcF _)
      rw [show aevalAeval Γ.t Γ.z (Y s i) = c (u.symm s).2 * (d * X (u.symm s).1 i)
        from congrArg (fun A => A s i) heq, map_mul, map_mul]
      exact (mul_le_of_le_one_left (mul_nonneg ((R.abv w).nonneg _) ((R.abv w).nonneg _))
        h3).trans (mul_le_of_le_one_right ((R.abv w).nonneg _) (h1 _ _))
    · rw [heq]
      simpa only [Fintype.card_fin] using le_maxMinor_expandRows u hc d hv hZX h2
  · filter_upwards [Γ.ae_gaussPlace hT R h0 hP] with w hgauss hw hF
    rw [heq]
    exact norm_expandRows u c hw.isNonarchimedean hZX'
      (hbound (R.abv w) ((hgauss hw).resolve_left hF))

variable [Countable S.L] {C₀ : ℝ}

/-- Apply the estimate for good matrices and remove the common scalar and tuple. -/
theorem CurvePoint.hasSmall_of_integral_fin (hS : S.IsClosed) (hsb : S.HasSmallBases)
    (hT : IsBase S a b T) (h0 : a < 0 ∧ 0 < b) (hP : ∀ p ∈ P, 0 < p ∧ p < b)
    (hC₀ : 0 ≤ C₀) (hC : SmallVectors R a b T C₀) (hTE : T ≤ E) (hE : E ≤ S.sector a b {0})
    (Γ : CurvePoint S a b T) (htE : Γ.t ∈ E) (hzE : Γ.z ∈ E) (hr : 0 < r)
    (X : Matrix ι (Fin r) S.L) (Z : Matrix (Fin r) ι S.L) (hZX : Z * X = 1)
    (hX : ∀ s i, X s i ∈ Subfield.closure
      (((T ⊔ S.sector a b P : Subfield S.L) : Set S.L) ∪ {Γ.t, Γ.z}))
    (hZ : ∀ i s, Z i s ∈ Subfield.closure
      (((T ⊔ S.sector a b P : Subfield S.L) : Set S.L) ∪ {Γ.t, Γ.z}))
    (hXi : ∀ s i, IsIntegral (Algebra.adjoin (T ⊔ S.sector a b P : Subfield S.L) {Γ.t}) (X s i))
    (hZi : ∀ i s, IsIntegral (Algebra.adjoin (T ⊔ S.sector a b P : Subfield S.L) {Γ.t}) (Z i s)) :
    HasSmall R a b E P (C₀ + 15 * S.H.rho) X fun _ _ => 0 := by
  classical
  let F := T ⊔ S.sector a b P
  let V := Subfield.closure ((F : Set S.L) ∪ {Γ.t, Γ.z})
  have hFV : F ≤ V := fun _ hc => Subfield.subset_closure (.inl hc)
  have hGF : Γ.G ∈ polyRing F.toSubring :=
    fun i j => (le_sup_left : T ≤ F) (Γ.coeff_mem i j)
  obtain ⟨Q, hQ, hd, U, hU⟩ := exists_poly_denominator (F := F) (t := Γ.t) (z := Γ.z)
    (g := fun p : ι × Fin r => X p.1 p.2) fun p => hX _ _
  let d := aevalAeval Γ.t Γ.z Q
  have hdV : d ∈ V :=
    aevalAeval_mem (V := V.toSubring) (Subfield.subset_closure (.inr (.inl rfl)))
      (Subfield.subset_closure (.inr (.inr rfl))) fun i j => hFV (hQ i j)
  have hZ' (p : Fin r × ι) : (d⁻¹ • Z) p.1 p.2 ∈ V :=
    mul_mem (inv_mem hdV) (hZ _ _)
  obtain ⟨n, c, hc, hcF, hbound⟩ := exists_gauss_tuple Γ.monic hGF Γ.root hZ'
  let u := Fintype.equivFin (ι × Option (Fin n))
  obtain ⟨M, hM⟩ := Γ.exists_goodMatrix R hT h0 hr hP hZX hXi hZi hd hdV hU hc hcF
    (fun v hv i s => hbound v hv (i, s)) u
  have h := GoodMatrix.hasSmall hS hsb hT h0 hr hP M hC₀ hC hTE hE htE hzE
  rw [hM] at h
  have hc0 : c ≠ 0 := Function.ne_iff.2 ⟨none, by simp [hc]⟩
  have hZX' : d⁻¹ • Z * (d • X) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hd, hZX]
  have := Fin.pos_iff_nonempty.1 hr
  refine HasSmall.of_smul (exists_minor_of_left_inverse hZX) hd ?_
  exact HasSmall.of_tuple (exists_minor_of_left_inverse hZX') u (Equiv.refl _) hc0 h

/-- **Small vectors for an integral frame** over the function field of a curve. -/
theorem CurvePoint.hasSmall_of_integral (hS : S.IsClosed) (hsb : S.HasSmallBases)
    (hT : IsBase S a b T) (h0 : a < 0 ∧ 0 < b) (hP : ∀ p ∈ P, 0 < p ∧ p < b)
    (hC₀ : 0 ≤ C₀) (hC : SmallVectors R a b T C₀) (hTE : T ≤ E) (hE : E ≤ S.sector a b {0})
    (Γ : CurvePoint S a b T) (htE : Γ.t ∈ E) (hzE : Γ.z ∈ E)
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (X : Matrix ι κ S.L) (Z : Matrix κ ι S.L) (hZX : Z * X = 1)
    (hX : ∀ s i, X s i ∈ Subfield.closure
      (((T ⊔ S.sector a b P : Subfield S.L) : Set S.L) ∪ {Γ.t, Γ.z}))
    (hZ : ∀ i s, Z i s ∈ Subfield.closure
      (((T ⊔ S.sector a b P : Subfield S.L) : Set S.L) ∪ {Γ.t, Γ.z}))
    (hXi : ∀ s i, IsIntegral (Algebra.adjoin (T ⊔ S.sector a b P : Subfield S.L) {Γ.t}) (X s i))
    (hZi : ∀ i s, IsIntegral (Algebra.adjoin (T ⊔ S.sector a b P : Subfield S.L) {Γ.t}) (Z i s)) :
    HasSmall R a b E P (C₀ + 15 * S.H.rho) X fun _ _ => 0 := by
  let u := Fintype.equivFin κ
  have h : Z.submatrix u.symm id * X.submatrix id u.symm = 1 := by
    rw [show Z.submatrix u.symm id * X.submatrix id u.symm = (Z * X).submatrix u.symm u.symm
      from Matrix.submatrix_mul_equiv Z X u.symm (Equiv.refl _) u.symm,
      hZX, Matrix.submatrix_one_equiv]
  refine HasSmall.of_reindex (exists_minor_of_left_inverse hZX) (Equiv.refl _) u ?_
  exact Γ.hasSmall_of_integral_fin hS hsb hT h0 hP hC₀ hC hTE hE htE hzE Fintype.card_pos
    _ _ h (fun _ _ => hX _ _) (fun _ _ => hZ _ _) (fun _ _ => hXi _ _) (fun _ _ => hZi _ _)

end P0160.System
