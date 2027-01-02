module

public import Formalized.P0096.Lang.AffineProjective
public import Formalized.P0096.Lang.AffineLang
public import Formalized.P0096.Lang.ZeroDimLang

/-!
# Geometric Lang on a projective model and on its affine chart

Use the function field formulation on projective schemes, with the
positive dimension hypothesis on closed subvarieties. The dimension zero
case follows from the definition of pluricanonical regularity.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace P0096.ProjectiveModel

open P0096.RatioCriterion

/-- Geometric Lang for projective integral schemes, stated in terms of
the function fields of the scheme and its closed subvarieties. -/
def ProjectiveGeometricLang : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{0})
    [IsIntegral X] [X.Over (Spec (.of k))] [X.IsProjectiveOver k],
    GeneralType k X.functionField →
    ∃ U : X.Opens, (U : Set X).Nonempty ∧
      ∀ (Y : Scheme.{0}) [IsIntegral Y] [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k]
        (i : Y ⟶ X) [i.IsOver (Spec (.of k))] [IsClosedImmersion i],
        (Set.range i ∩ (U : Set X)).Nonempty → GeneralType k Y.functionField

/-- The same statement restricted to positive-dimensional subvarieties. -/
def PositiveProjectiveGeometricLang : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{0})
    [IsIntegral X] [X.Over (Spec (.of k))] [X.IsProjectiveOver k],
    GeneralType k X.functionField →
    ∃ U : X.Opens, (U : Set X).Nonempty ∧
      ∀ (Y : Scheme.{0}) [IsIntegral Y] [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k]
        (i : Y ⟶ X) [i.IsOver (Spec (.of k))] [IsClosedImmersion i],
        0 < topologicalKrullDim Y → (Set.range i ∩ (U : Set X)).Nonempty →
          GeneralType k Y.functionField

theorem projectiveGeometricLang_of_positive (gl : PositiveProjectiveGeometricLang) :
    ProjectiveGeometricLang := by
  intro k _ _ _ X _ _ _ hX
  obtain ⟨U, hU, hgt⟩ := gl k X hX
  refine ⟨U, hU, ?_⟩
  intro Y _ _ _ i _ _ hi
  by_cases hd : 0 < topologicalKrullDim Y
  · exact hgt Y i hd hi
  · exact generalType_of_not_pos_dim k Y hd

/-- Restrict the nonempty open to the dense affine chart. For any prime
of this chart, apply the projective theorem to its reduced closure. -/
theorem affineGeometricLang_of_projective (gl : ProjectiveGeometricLang) :
    AffineGeometricLang := by
  intro k A _ _ _ _ _ _ _ hA
  obtain ⟨X, _, _, _, j, _, _, hj, ⟨e⟩⟩ := exists_projectiveModel k A
  obtain ⟨U, hU, hgt⟩ := gl k X ((generalType_algEquiv e).mpr hA)
  obtain ⟨x₀, hx₀⟩ := j.denseRange.exists_mem_open U.isOpen hU
  refine ⟨j ⁻¹' (U : Set X), U.isOpen.preimage j.continuous, ⟨x₀, hx₀⟩, ?_⟩
  intro x hx
  obtain ⟨Z, _, _, _, i, _, _, _, hi, ⟨ez⟩⟩ := exists_affinePointClosure k j hj x
  exact (generalType_algEquiv ez).mp (hgt Z i ⟨j x, ⟨genericPoint Z, hi⟩, hx⟩)

/-- The projective formulation implies P0096's polynomial-specialization
statement, including every specialization field and dimension zero. -/
theorem geometricLang_of_projective (gl : ProjectiveGeometricLang) : GeometricLang :=
  geometricLang_of_affine (affineGeometricLang_of_projective gl)

theorem geometricLang_of_positive_projective (gl : PositiveProjectiveGeometricLang) :
    GeometricLang :=
  geometricLang_of_projective (projectiveGeometricLang_of_positive gl)

end P0096.ProjectiveModel
