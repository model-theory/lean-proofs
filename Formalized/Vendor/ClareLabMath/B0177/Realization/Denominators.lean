/-
Copyright (c) 2026 clareLab. Released under the MIT licence as described in the file LICENSE of
the folder Formalized/Vendor/ClareLabMath.

Copied from math (https://github.com/clareLab/math), commit 5b9b74b10407,
file batches/B0177/B0177/Realization/Denominators.lean.
Changed: the names of the imports; only the theorem `exists_algebra_denominators` is kept.
-/
module

public import Formalized.Vendor.ClareLabMath.B0177.Discrete.Tower

@[expose] public noncomputable section

namespace B0177

universe u v

open Discrete

theorem exists_algebra_denominators (K : Type u) [Field K] (A : Type u) [Ring A]
    [Algebra K A] (r : SylvesterRank A) :
    ∃ (U : Type u) (_ : Ring U) (_ : Algebra K U) (s : SylvesterRank U) (f : A →ₐ[K] U),
      IsVonNeumannRegular U ∧ s.IsFaithful ∧ r.InducedBy f.toRingHom s ∧
        ∀ d, r.HasDenominator d → s.HasDenominator d := by
  let R : RankedAlgebra K := ⟨A, r⟩
  refine ⟨NullQuotient (limitRank R), inferInstance, inferInstance, nullRank (limitRank R),
    (RingCon.mkₐ K (nullCon (limitRank R))).comp (limitHom R), ?_, nullRank_isFaithful _,
    RankedAlgebra.inducedBy_comp (limitHom_inducedBy R) (nullRank_inducedBy _),
    fun _ h => SylvesterRank.HasDenominator.nullRank (limit_hasDenominator R h)⟩
  intro q
  obtain ⟨x, rfl⟩ := RingCon.mkₐ_surjective (α := K) (nullCon (limitRank R)) q
  obtain ⟨y, hy⟩ := limit_inner_inverse R x
  exact ⟨(nullCon (limitRank R)).mk' y, mk_inner_inverse _ hy⟩

end B0177
