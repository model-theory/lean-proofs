module

public import Formalized.P0096.Lang.IntrinsicCriterion
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField

/-!
# Dimension zero in the affine Lang reduction

The valuative condition is vacuous in dimension zero. The argument needs
neither properness nor algebraic closedness of the base.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace P0096.RatioCriterion

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem generalType_of_zero_coordinates [Algebra.EssFiniteType k K]
    (c : Coordinates k K 0) : GeneralType k K := by
  have reg : ∀ g, c.IsRegular 1 g := by
    intro g V hV
    obtain ⟨n, _, e, _⟩ := hV.exists_residues
    exact (Nat.succ_ne_zero n e).elim
  refine ⟨IntermediateField.fg_top k K, 0, c, 1, one_pos, top_unique ?_⟩
  intro x _
  exact IntermediateField.subset_adjoin k _ ⟨x, 1, reg x, reg 1, one_ne_zero, (div_one x).symm⟩

theorem generalType_of_not_pos_dim (k : Type) [Field k] [CharZero k]
    (X : Scheme.{0}) [IsIntegral X] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (h : ¬ 0 < topologicalKrullDim X) :
    GeneralType k X.functionField := by
  obtain ⟨d, ⟨c⟩⟩ := exists_coordinates_model k X
  have hd : (Algebra.trdeg k X.functionField).toNat = d := by
    rw [← c.isTranscendenceBasis.cardinalMk_eq_trdeg]
    simp
  rw [topologicalKrullDim_eq_toNat_trdeg_functionField k, hd] at h
  have hz : d = 0 := by simpa using h
  rw [hz] at c
  exact generalType_of_zero_coordinates c

end P0096.RatioCriterion
