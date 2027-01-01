module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Nonzero determinants of values of linearly independent functions

Let `X` be a set and `L` a field. For finitely many linearly independent functions `X → L` there are
equally many points of `X` such that the determinant of the values is not zero
(`P0160.exists_det_ne_zero`).
-/

@[expose] public section

open Matrix Function

namespace P0160

variable {L X : Type*} [Field L]

theorem exists_det_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ] {φ : κ → X → L}
    (h : LinearIndependent L φ) :
    ∃ x : κ → X, (Matrix.of fun k k' => φ k (x k')).det ≠ 0 := by
  -- the vectors of the values at the points span the whole space
  have hspan : Submodule.span L (Set.range fun x k => φ k x) = ⊤ := by
    by_contra hne
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
      inferInstance
    refine hg ?_
    have h1 : ∀ x, ∑ k, g (Pi.single k 1) * φ k x = 0 := fun x => by
      have h2 : g (fun k => φ k x) = 0 := by
        have h3 := Submodule.mem_map_of_mem (f := g)
          (Submodule.subset_span (Set.mem_range_self (f := fun x k => φ k x) x))
        rwa [hg0, Submodule.mem_bot] at h3
      rw [← h2]
      conv_rhs => rw [pi_eq_sum_univ' (fun k => φ k x)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have h4 := Fintype.linearIndependent_iff.1 h (fun k => g (Pi.single k 1)) (funext fun x => by
      simpa [Finset.sum_apply] using h1 x)
    refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
    simpa using h4 k
  obtain ⟨κ', c, hc, hs, hli⟩ := exists_linearIndependent' L fun x k => φ k x
  rw [hspan] at hs
  have hb := Module.Basis.mk hli hs.ge
  have : Fintype κ' := FiniteDimensional.fintypeBasisIndex hb
  have hcard : Fintype.card κ = Fintype.card κ' := by
    rw [← Module.finrank_eq_card_basis hb, Module.finrank_fintype_fun_eq_card]
  let E := Fintype.equivOfCardEq hcard
  refine ⟨c ∘ E, ?_⟩
  have h5 : LinearIndependent L (Matrix.of fun k k' => φ k ((c ∘ E) k')).col :=
    hli.comp E E.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_col_iff_isUnit.1 h5)).ne_zero

end P0160
