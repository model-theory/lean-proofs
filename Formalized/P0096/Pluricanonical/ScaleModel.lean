module

public import Formalized.Vendor.ABC.Lib.Resolution.LocalUniformization
public import Formalized.Vendor.ABC.Lib.Elimination.Coordinates.Small

@[expose] public section

/-!
# A finite model at some level

The effective fibre power theorem takes a bounded presentation as an input.
For a single function field the bound may depend on the presentation and on
the initial pluricanonical system.
-/

open Filter Set Size FunctionField

namespace P0096.AbcBridge

theorem exists_scale_model (K R : Type) [Field K] [Field R] [Algebra K R]
    (hfg : Algebra.EssFiniteType K R) (σ : GrowthScale) (l : ℕ) :
    ∃ (Y : Finset R) (b : Finset K) (X : AffineModel K R Y b) (s : ℕ),
      X.IsSmallModel σ s ∧ l ≤ σ s := by
  classical
  obtain ⟨Y,hY⟩ := IntermediateField.fg_top K R
  have top : IntermediateField.adjoin K (range ((↑) : Y → R)) = ⊤ := by
    simpa using hY
  obtain ⟨X,-⟩ := AffineModel.exists_x_eq top
  obtain ⟨C,hC⟩ := exists_subset_smallPolyRoots σ (finite_range X.x)
    (fun a _ => X.basis.isAlgebraic.1 a)
  obtain ⟨s,⟨hcard,hlevel⟩,hroot⟩ := (((eventually_ge_atTop (Nat.card Y + C.card)).and
    (σ.strictMono.tendsto_atTop.eventually_ge_atTop l)).and hC).exists
  let Z : AffineModel K R Y C := ⟨X.n,X.x,X.basisIndex,X.adjoin_x,X.basis⟩
  exact ⟨Y,C,Z,s,⟨GrowthScale.le_dim_of_le_add_two (by omega),
    fun i => hroot (mem_range_self i)⟩,hlevel⟩

end P0096.AbcBridge
