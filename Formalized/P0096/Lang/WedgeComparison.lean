module

public import Formalized.P0096.Lang.StalkCriterion
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Determinant

/-!
# The Jacobian is the change of basis on the top wedge of differentials
-/

@[expose] public section
noncomputable section

open KaehlerDifferential

namespace P0096.RatioCriterion

variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ} (c : Coordinates k K d)

theorem differentials_independent :
    LinearIndependent K (D k K ∘ c.x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f h i
  have ht := congrArg (c.partialDeriv i).liftKaehlerDifferential h
  simpa [map_sum, map_smul, c.partialDeriv_apply] using ht

variable [CharZero K]

theorem differential_expansion (a : K) :
    D k K a = ∑ i, c.partialDeriv i a • D k K (c.x i) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  rw [map_sub, map_sum, sub_eq_zero]
  simp only [map_smul, smul_eq_mul]
  exact c.coord.chain (isDer_derivation (φ.compDer (D k K))) trivial

theorem differentials_span : ⊤ ≤ Submodule.span K (Set.range (D k K ∘ c.x)) := by
  rw [← span_range_derivation k K, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  rw [differential_expansion c]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

def differentialBasis : Module.Basis (Fin d) K Ω[K⁄k] :=
  .mk (differentials_independent c) (differentials_span c)

@[simp] theorem differentialBasis_apply (i : Fin d) :
    differentialBasis c i = D k K (c.x i) :=
  Module.Basis.mk_apply _ _ i

theorem differentialBasis_coord (i : Fin d) :
    (differentialBasis c).coord i = (c.partialDeriv i).liftKaehlerDifferential := by
  apply (differentialBasis c).ext
  intro j
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    differentialBasis_apply, Derivation.liftKaehlerDifferential_comp_D,
    c.partialDeriv_apply]

theorem differentialBasis_det (y : Fin d → K) :
    (differentialBasis c).det (D k K ∘ y) = c.jacobian y := by
  rw [Module.Basis.det_apply, Coordinates.jacobian]
  congr 1
  ext i j
  rw [Module.Basis.toMatrix_apply, ← Module.Basis.coord_apply, differentialBasis_coord,
    Function.comp_apply, Derivation.liftKaehlerDifferential_comp_D, Matrix.of_apply]

/-- Any generic linear trivialization of the canonical line evaluates on a
tuple of exact forms by multiplying the Jacobian with one fixed scalar. -/
theorem wedge_jacobian (w : Ω[K⁄k] [⋀^Fin d]→ₗ[K] K) (y : Fin d → K) :
    w (D k K ∘ y) = w (D k K ∘ c.x) * c.jacobian y := by
  have h := congrArg (fun φ : Ω[K⁄k] [⋀^Fin d]→ₗ[K] K ↦ φ (D k K ∘ y))
    (w.eq_smul_basis_det (differentialBasis c))
  have hb : ⇑(differentialBasis c) = D k K ∘ c.x :=
    funext (differentialBasis_apply c)
  simpa only [smul_apply, smul_eq_mul, differentialBasis_det, hb] using h

end P0096.RatioCriterion
