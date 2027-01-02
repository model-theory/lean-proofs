module

public import Formalized.P0096.Additivity.LocalFrame
public import Mathlib.LinearAlgebra.Determinant

/-!
# The ordinary and logarithmic bases of field derivations

A coordinate system determines a basis of derivations by evaluation
on its coordinates. Rescaling each partial by its corresponding coordinate
gives the basis dual to the logarithmic differentials.
-/

@[expose] public section

noncomputable section

namespace P0096.ArcCover

open Module

variable {Ω : Type} [Field Ω] {F : Subfield Ω} {d : ℕ}
    {t y : Fin d → Ω} {δ D : Fin d → Ω → Ω}

/-- A derivation in the ambient field, expressed using the subfield API. -/
theorem isDer_top_of_derivation (v : Derivation F Ω Ω) : IsDer F ⊤ v :=
  ⟨fun x _ y _ ↦ map_add v x y, fun x _ y _ ↦ v.leibniz x y,
    fun x hx ↦ v.map_algebraMap (⟨x, hx⟩ : F)⟩

/-- Bundle a derivation expressed using the subfield API. -/
def asDerivation {v : Ω → Ω} (h : IsDer F ⊤ v) : Derivation F Ω Ω :=
  Derivation.mk'
    { toFun := v
      map_add' := fun x y ↦ h.add x trivial y trivial
      map_smul' := fun a x ↦ by
        rw [Algebra.smul_def, h.mul _ trivial _ trivial, h.const (algebraMap F Ω a) a.2,
          mul_zero, add_zero, RingHom.id_apply, Algebra.smul_def] }
    fun x y ↦ h.mul x trivial y trivial

variable [CharZero Ω]

/-- Coordinates of a derivation are its values on the coordinate functions. -/
def derivEquiv (hC : Coord F ⊤ t δ) : Derivation F Ω Ω ≃ₗ[Ω] (Fin d → Ω) where
  toFun v i := v (t i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := asDerivation (IsDer.sum_smul hC.der a)
  left_inv v := by
    ext x
    exact (hC.chain (isDer_top_of_derivation v) (Subfield.mem_top x)).symm
  right_inv a := by
    funext j
    change ∑ i, δ i (t j) * a i = a j
    simp [hC.dual]

/-- Basis of the ordinary partial derivatives. -/
def derivBasis (hC : Coord F ⊤ t δ) : Basis (Fin d) Ω (Derivation F Ω Ω) :=
  Basis.ofEquivFun (derivEquiv hC)

@[simp] theorem derivBasis_repr (hC : Coord F ⊤ t δ) (v : Derivation F Ω Ω) (i : Fin d) :
    (derivBasis hC).repr v i = v (t i) := rfl

@[simp] theorem derivBasis_apply (hC : Coord F ⊤ t δ) (i : Fin d) (x : Ω) :
    derivBasis hC i x = δ i x := by
  rw [derivBasis, Basis.coe_ofEquivFun]
  change ∑ j, δ j x * ((Pi.single i 1 : Fin d → Ω) j) = δ i x
  simp [Pi.single_apply]

/-- Basis of derivations dual to the logarithmic differentials. -/
def logDerivBasis (hY : Coord F ⊤ y D) (hy : ∀ i, y i ≠ 0) :
    Basis (Fin d) Ω (Derivation F Ω Ω) :=
  (derivBasis hY).unitsSMul fun i ↦ Units.mk0 (y i) (hy i)

@[simp] theorem logDerivBasis_apply (hY : Coord F ⊤ y D) (hy : ∀ i, y i ≠ 0)
    (i : Fin d) (x : Ω) : logDerivBasis hY hy i x = y i * D i x := by
  rw [logDerivBasis, Basis.unitsSMul_apply]
  change y i * derivBasis hY i x = _
  rw [derivBasis_apply]

theorem dlog_y (hY : Coord F ⊤ y D) (hy : ∀ i, y i ≠ 0) (i j : Fin d) :
    logDerivBasis hY hy i (y j) / y j = if i = j then 1 else 0 := by
  rw [logDerivBasis_apply, hY.dual]
  by_cases h : i = j
  · subst j
    simp [hy]
  · simp [h]

/-- The basis determinant agrees with our Jacobian convention, after transpose. -/
theorem det_derivBasis (hC : Coord F ⊤ t δ) (v : Fin d → Derivation F Ω Ω) :
    (derivBasis hC).det v = jac (fun i x ↦ v i x) t := by
  rw [Basis.det_apply, ← Matrix.det_transpose]
  rfl

/-- The logarithmic normalization contributes exactly one factor of each coordinate. -/
theorem det_logDerivBasis (hC : Coord F ⊤ t δ) (hY : Coord F ⊤ y D) (hy : ∀ i, y i ≠ 0) :
    (derivBasis hC).det (logDerivBasis hY hy) = (∏ i, y i) * jac D t := by
  rw [det_derivBasis, jac]
  simp only [logDerivBasis_apply]
  exact Matrix.det_mul_column y (Matrix.of fun i j ↦ D i (t j))

end P0096.ArcCover
