module

public import Formalized.P0096.Lang.ProperCenters
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.Normal

/-!
# Producing the framed charts directly on a smooth variety
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace P0096.RatioCriterion

variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ}

/-- Retain the exact basis so that the local generator of the determinant
can subsequently be identified with the wedge of the coordinate forms. -/
def Chart.ExactDifferentials (C : Chart k K d) : Prop :=
  letI := C.algebra
  ∃ (x : Fin d → C.ring) (B : Module.Basis (Fin d) C.ring (KaehlerDifferential k C.ring)),
    C.frame.x = algebraMap C.ring K ∘ x ∧ ∀ i, KaehlerDifferential.D k C.ring (x i) = B i

theorem exists_chart_range [CharZero K] (c : Coordinates k K d)
    (A : Type) [CommRing A] [Algebra k A] [Algebra A K] [IsScalarTower k A K]
    [IsIntegrallyClosed A] [IsFractionRing A K]
    [Algebra.IsStandardSmoothOfRelativeDimension d k A] :
    ∃ C : Chart k K d, C.ring = (algebraMap A K).range ∧ C.ExactDifferentials := by
  let f := IsScalarTower.toAlgHom k A K
  let B := f.range.toSubring
  let : Algebra k B := inferInstanceAs (Algebra k f.range)
  let : IsScalarTower k B K := .of_algebraMap_eq fun _ ↦ rfl
  let e : A ≃ₐ[k] B := AlgEquiv.ofInjective f (IsFractionRing.injective A K)
  have : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : IsFractionRing B K := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨x, y, -, h⟩ := IsFractionRing.div_surjective A z
    exact ⟨e x, e y, h.symm⟩
  have : Algebra.IsStandardSmoothOfRelativeDimension d k B :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv d e
  have : Algebra.IsStandardSmooth k B :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  obtain ⟨u, x, b, hx, hb⟩ := exists_frame_standard_smooth (A := B) c
  exact ⟨⟨B, u⟩, rfl, x, b, hx, hb⟩

variable {X : Scheme.{0}} [IsIntegral X] [X.Over (Spec (.of k))]
  [CharZero X.functionField] [IsNormalScheme X]
  [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]

theorem exists_chart_at (c : Coordinates k X.functionField d) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U) (_ : Nonempty U)
      (C : Chart k X.functionField d),
      C.ring = (X.germToFunctionField U).hom.range ∧ C.ExactDifferentials := by
  let π := X ↘ Spec (.of k)
  obtain ⟨T, _, U, hU, hx, h, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := π) x
  have hT : T = ⊤ := top_unique fun y _ ↦ by
    rw [Subsingleton.elim y (π x)]
    exact h hx
  subst T
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  let φ : k →+* Γ(X, U) :=
    (π.appLE ⊤ U h).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  let : Algebra k Γ(X, U) := φ.toAlgebra
  have : IsScalarTower k Γ(X, U) X.functionField :=
    .of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE k X U)
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsIntegrallyClosed Γ(X, U) := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hU
  have : Algebra.IsStandardSmoothOfRelativeDimension d k Γ(X, U) :=
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv hs
  exact ⟨U, hx, hU, inferInstance, exists_chart_range c Γ(X, U)⟩

end P0096.RatioCriterion
