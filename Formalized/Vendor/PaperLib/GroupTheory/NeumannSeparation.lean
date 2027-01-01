/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of PaperLib
(Formalized/Vendor/PaperLib/LICENSE).
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Neumann's separation lemma

Copied from PaperLib (<https://github.com/google-deepmind/formal-papers>, Apache-2.0), commit
`a83cc06f`, file `PaperLib/ModelTheory/Encoding/LogicAction/AlgebraicClosure.lean`. The original
file has no copyright header; the one above is the usual header of those files of PaperLib that have
one. Changes: only the first theorem of the file was kept. The proof was not changed.

## Main declaration

* `PaperLib.MulAction.exists_disjoint_smul_of_infinite_orbit_on`: if a group `G` acts on a set and
  all elements of a finite subset `Γ` have infinite orbits, then for each finite set `Δ` some
  element of `G` moves `Γ` to a set that is disjoint from `Δ`.
-/

public section

open scoped Pointwise

namespace PaperLib.MulAction

open _root_.MulAction

section NeumannSeparation
variable {G Ω : Type*} [Group G] [_root_.MulAction G Ω]

/-- **Neumann's separation lemma**: if every element of a finite subset `Γ ⊆ Ω` has infinite
`G`-orbit, then for any finite `Δ ⊆ Ω` there exists `g : G` such that `g • Γ` is disjoint from
`Δ`. -/
theorem exists_disjoint_smul_of_infinite_orbit_on {Γ Δ : Set Ω}
    (hinf : ∀ x ∈ Γ, (orbit G x).Infinite) (hΓ : Γ.Finite) (hΔ : Δ.Finite) :
    ∃ g : G, Disjoint (g • Γ) Δ := by
  classical
  by_contra! hndisj
  let s : Finset (Ω × Ω) := (hΓ.prod hΔ).toFinset.filter fun p ↦ ∃ g : G, g • p.1 = p.2
  let g₀ : s → G := fun p ↦ (Finset.mem_filter.mp p.property).2.choose
  have hg₀ (p : s) : g₀ p • p.val.1 = p.val.2 := (Finset.mem_filter.mp p.property).2.choose_spec
  let H : s → Subgroup G := fun p ↦ stabilizer G p.val.1
  have hcovers : ⋃ p ∈ (Finset.univ : Finset s), g₀ p • (H p : Set G) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    obtain ⟨_, ⟨x, hxΓ, rfl⟩, hyΔ⟩ := Set.not_disjoint_iff.mp (hndisj g)
    have hmem : (x, g • x) ∈ s := by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_prod]
      exact ⟨⟨hxΓ, hyΔ⟩, ⟨g, rfl⟩⟩
    let p : s := ⟨(x, g • x), hmem⟩
    refine Set.mem_iUnion₂.mpr ⟨p, Finset.mem_univ p, ?_⟩
    rw [mem_leftCoset_iff, SetLike.mem_coe, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    exact (hg₀ p).symm
  obtain ⟨p, -, hfi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcovers
  have : Finite (G ⧸ H p) := @Subgroup.finite_quotient_of_finiteIndex _ _ (H p) hfi
  have hpΓ : p.val.1 ∈ Γ :=
    (Set.mem_prod.mp ((Set.Finite.mem_toFinset (hΓ.prod hΔ)).mp
        (Finset.mem_filter.mp p.property).1)).1
  exact hinf p.val.1 hpΓ <| Set.finite_coe_iff.mp <|
    Finite.of_equiv (G ⧸ H p) (orbitEquivQuotientStabilizer G p.val.1).symm

end NeumannSeparation

end PaperLib.MulAction
