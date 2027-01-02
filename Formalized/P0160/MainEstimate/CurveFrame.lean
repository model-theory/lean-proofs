module

public import Formalized.P0160.MainEstimate.CurveField
public import Formalized.P0160.MainEstimate.Frame

/-!
# Free lattices in the function field of a curve

Given a matrix `Y` over `F(t,z)` with independent columns, apply the free lattice theorem to
the integral closure of `F[t]` in `F(t,z)`. This gives a matrix `X` and a left inverse `Z` with
entries integral over `F[t]`. We record the matrices over the ambient field, so that we can
evaluate all their entries at the places of that field.
-/

@[expose] public section

open Matrix IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

universe w

namespace P0160

/-- Matrices in the subfield `V`, with the entries of the frame and of its left inverse integral
over `A`. The rows of the frame are obtained from the rows of `Y` by tensoring with tuples,
taking a direct sum, and changing the basis of the columns. -/
structure IntegralFrame (A : Type*) [CommRing A] {L : Type*} [Field L] [Algebra A L]
    (V : Subfield L) {m : Type*} [Fintype m] {r : ℕ} (Y : Matrix m (Fin r) L) where
  /-- The tuples of multipliers. -/
  w : Fin r → m → L
  /-- The change of basis. -/
  γ : Matrix (Fin r × Fin r) (Fin r × Fin r) L
  /-- Its inverse. -/
  γ' : Matrix (Fin r × Fin r) (Fin r × Fin r) L
  /-- The frame. -/
  X : Matrix (Fin r × m × m) (Fin r × Fin r) L
  /-- A left inverse of the frame. -/
  Z : Matrix (Fin r × Fin r) (Fin r × m × m) L
  w_ne : ∀ i, w i ≠ 0
  γ_mul : γ * γ' = 1
  Z_mul : Z * X = 1
  w_mem : ∀ i s, w i s ∈ V
  γ_mem : ∀ i j, γ i j ∈ V
  γ'_mem : ∀ i j, γ' i j ∈ V
  X_mem : ∀ i j, X i j ∈ V
  Z_mem : ∀ i j, Z i j ∈ V
  X_integral : ∀ i j, IsIntegral A (X i j)
  Z_integral : ∀ i j, IsIntegral A (Z i j)
  X_eq : X = (Matrix.of fun (x : Fin r × m × m) (y : Fin r × Fin r) =>
    if x.1 = y.1 then w x.1 x.2.1 * Y x.2.2 y.2 else 0) * γ

section Field

variable {L : Type*} [Field L] {m : Type*} {r : ℕ}

/-- A matrix with a left inverse has a nonzero maximal minor. -/
theorem exists_minor_of_left_inverse {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ L} {Z : Matrix κ ι L} (h : Z * X = 1) :
    ∃ f, (X.submatrix f id).det ≠ 0 := by
  have hX : LinearIndependent L X.col := Matrix.mulVec_injective_iff.1 fun x y hxy => by
    have h1 := congrArg Z.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using h1
  let e := Fintype.equivFin κ
  have hX' : LinearIndependent L (X.submatrix id e.symm).col := hX.comp _ e.symm.injective
  obtain ⟨f, hf⟩ := Function.ne_iff.1 (P0102.linearIndependent_col_iff.1 hX')
  refine ⟨f ∘ e, ?_⟩
  rw [← det_minor_reindex X (Equiv.refl _) e (f ∘ e)]
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp, Function.comp_assoc,
    Equiv.self_comp_symm, Function.comp_id, P0102.minors, Pi.zero_apply] using hf

namespace IntegralFrame

variable {A : Type*} [CommRing A] [Algebra A L] {V : Subfield L} [Fintype m]
  {Y : Matrix m (Fin r) L} (B : IntegralFrame A V Y)

/-- The change of basis has nonzero determinant. -/
theorem γ_det : B.γ.det ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← det_mul, B.γ_mul, det_one] : B.γ.det * B.γ'.det = 1)

/-- The frame has a nonzero maximal minor. -/
theorem X_det : ∃ f, (B.X.submatrix f id).det ≠ 0 := exists_minor_of_left_inverse B.Z_mul

end IntegralFrame

/-- A minor that does not vanish after extension of the field gives independent columns. -/
theorem linearIndependent_of_minor_map {K : Type*} [Field K] [Algebra K L]
    {Y : Matrix m (Fin r) K} {f : Fin r → m}
    (hf : ((Y.map (algebraMap K L)).submatrix f id).det ≠ 0) :
    LinearIndependent K Y.col := by
  have h : (Y.submatrix f id).det ≠ 0 := by
    intro h0
    apply hf
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  exact LinearIndependent.of_comp (LinearMap.funLeft K K f)
    (Matrix.linearIndependent_cols_of_det_ne_zero h)

/-- Transfer the frame over the integral closure of `A` in `K` to the ambient field `L`. -/
theorem exists_integralFrame_map (A K : Type*) [CommRing A] [Field K] [Algebra A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsDedekindDomain (integralClosure A K)] [IsFractionRing (integralClosure A K) K]
    [Fintype m] {V : Subfield L} (hV : (algebraMap K L).fieldRange = V) {Y : Matrix m (Fin r) L}
    (hY : ∀ s i, Y s i ∈ V) (hdet : ∃ f, (Y.submatrix f id).det ≠ 0) :
    Nonempty (IntegralFrame A V Y) := by
  classical
  subst V
  let φ := algebraMap K L
  choose y hy using fun s i => RingHom.mem_fieldRange.1 (hY s i)
  let Y₀ := Matrix.of y
  have hY₀ : Y₀.map φ = Y := by ext s i; exact hy s i
  obtain ⟨f, hf⟩ := hdet
  rw [← hY₀] at hf
  obtain ⟨w, γ, γ', X, Z, hw, hγ, hZ, hX, hZ', hX'⟩ :=
    exists_frame (integralClosure A K) (linearIndependent_of_minor_map hf)
  have hmem (x : K) : φ x ∈ φ.fieldRange := RingHom.mem_fieldRange.2 ⟨x, rfl⟩
  have hint (x : K) (hx : x ∈ (algebraMap (integralClosure A K) K).range) :
      IsIntegral A (φ x) := by
    apply (isIntegral_algebraMap_iff (A := K)).2
    exact (IsIntegralClosure.isIntegral_iff (A := integralClosure A K)).2 (RingHom.mem_range.1 hx)
  refine ⟨{ w := fun i s => φ (w i s)
            γ := γ.map φ
            γ' := γ'.map φ
            X := X.map φ
            Z := Z.map φ
            w_ne := ?_
            γ_mul := ?_
            Z_mul := ?_
            w_mem := fun _ _ => hmem _
            γ_mem := fun _ _ => hmem _
            γ'_mem := fun _ _ => hmem _
            X_mem := fun _ _ => hmem _
            Z_mem := fun _ _ => hmem _
            X_integral := fun i j => hint _ (hX i j)
            Z_integral := fun i j => hint _ (hZ' i j)
            X_eq := ?_ }⟩
  · intro i
    obtain ⟨s, hs⟩ := Function.ne_iff.1 (hw i)
    exact Function.ne_iff.2 ⟨s, (map_ne_zero φ).2 hs⟩
  · rw [← Matrix.map_mul, hγ, Matrix.map_one φ (map_zero φ) (map_one φ)]
  · rw [← Matrix.map_mul, hZ, Matrix.map_one φ (map_zero φ) (map_one φ)]
  · rw [hX', Matrix.map_mul, ← hY₀]
    congr 1
    ext i j
    simp [apply_ite φ]

/-- Transfer a frame for the particular extension generated by a simple zero. -/
theorem exists_integralFrame_of_separable {F : Subfield L} {t z : L}
    (hz : IsSeparable F⟮t⟯ z) [Fintype m] {Y : Matrix m (Fin r) L}
    (hY : ∀ s i, Y s i ∈ Subfield.closure ((F : Set L) ∪ {t, z}))
    (hdet : ∃ f, (Y.submatrix f id).det ≠ 0) :
    Nonempty (IntegralFrame (Algebra.adjoin F {t})
      (Subfield.closure ((F : Set L) ∪ {t, z})) Y) := by
  obtain ⟨hD, hK⟩ := dedekind_of_separable hz
  have htower : IsScalarTower (Algebra.adjoin F {t}) F⟮t⟯⟮z⟯ L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine exists_integralFrame_map (Algebra.adjoin F {t}) F⟮t⟯⟮z⟯ ?_ hY hdet
  rw [← adjoin_adjoin_toSubfield]
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; exact y.prop, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

end Field

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T F : Subfield S.L}

/-- **The frame over the function field of the curve.** The frame and its left inverse have
entries integral over the ring generated by `F` and the first coordinate. -/
theorem CurvePoint.exists_frame (Γ : CurvePoint S a b T) (hTF : T ≤ F)
    {m : Type*} [Fintype m] {r : ℕ} {Y : Matrix m (Fin r) S.L}
    (hY : ∀ s i, Y s i ∈ Subfield.closure ((F : Set S.L) ∪ {Γ.t, Γ.z}))
    (hdet : ∃ f, (Y.submatrix f id).det ≠ 0) :
    Nonempty (IntegralFrame (Algebra.adjoin F {Γ.t})
      (Subfield.closure ((F : Set S.L) ∪ {Γ.t, Γ.z})) Y) :=
  exists_integralFrame_of_separable (Γ.isSeparable hTF) hY hdet

end System

end P0160
