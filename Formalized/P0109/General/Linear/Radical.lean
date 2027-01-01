module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.Solvable

/-!
# Invariant abelian ideals of a Lie algebra

The solvable radical of a Lie algebra and all terms of its derived series are invariant under the
automorphisms of the Lie algebra. So a Lie algebra whose radical is not trivial has a nonzero
abelian ideal that is invariant under all automorphisms (`hasTrivialRadical_of_forall_invariant`).
-/

@[expose] public section

open LieAlgebra

namespace P0109.General

variable {R 𝔤 : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤]

/-- An automorphism that maps an ideal to itself maps the bracket of the ideal with itself to
itself. -/
theorem map_mem_lie_self {I : LieIdeal R 𝔤} {e : 𝔤 ≃ₗ⁅R⁆ 𝔤} (h : ∀ x ∈ I, e x ∈ I) {x : 𝔤}
    (hx : x ∈ ⁅I, I⁆) : e x ∈ ⁅I, I⁆ := by
  have h₁ : (⁅I, I⁆ : LieIdeal R 𝔤).toSubmodule ≤
      (⁅I, I⁆ : LieIdeal R 𝔤).toSubmodule.comap e.toLinearEquiv.toLinearMap := by
    conv_lhs => rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, z, hz, rfl⟩
    change e ⁅y, z⁆ ∈ ⁅I, I⁆
    rw [LieEquiv.map_lie]
    exact LieSubmodule.lie_mem_lie (h y hy) (h z hz)
  exact h₁ hx

theorem map_mem_derivedSeriesOfIdeal {I : LieIdeal R 𝔤} {e : 𝔤 ≃ₗ⁅R⁆ 𝔤} (h : ∀ x ∈ I, e x ∈ I)
    (k : ℕ) : ∀ x ∈ derivedSeriesOfIdeal R 𝔤 k I, e x ∈ derivedSeriesOfIdeal R 𝔤 k I := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro x hx
    rw [derivedSeriesOfIdeal_succ] at hx ⊢
    exact map_mem_lie_self ih hx

theorem map_mem_derivedAbelianOfIdeal {I : LieIdeal R 𝔤} {e : 𝔤 ≃ₗ⁅R⁆ 𝔤} (h : ∀ x ∈ I, e x ∈ I) :
    ∀ x ∈ derivedAbelianOfIdeal I, e x ∈ derivedAbelianOfIdeal I := by
  intro x hx
  rw [derivedAbelianOfIdeal] at hx ⊢
  split at hx
  · rw [LieSubmodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  · exact map_mem_derivedSeriesOfIdeal h _ x hx

/-- The radical is invariant under automorphisms. -/
theorem map_mem_radical [IsNoetherian R 𝔤] (e : 𝔤 ≃ₗ⁅R⁆ 𝔤) {x : 𝔤} (hx : x ∈ radical R 𝔤) :
    e x ∈ radical R 𝔤 := by
  -- the preimage of the radical under the inverse is a solvable ideal
  let J : LieIdeal R 𝔤 := (radical R 𝔤).comap e.symm.toLieHom
  let f : J →ₗ⁅R⁆ radical R 𝔤 :=
    { toFun := fun y => ⟨e.symm y, y.2⟩
      map_add' := fun y z => Subtype.ext (map_add e.symm (y : 𝔤) z)
      map_smul' := fun c y => Subtype.ext (map_smul e.symm c (y : 𝔤))
      map_lie' := fun {y z} => Subtype.ext (LieEquiv.map_lie e.symm (y : 𝔤) z) }
  have hf : Function.Injective f := fun y z h =>
    Subtype.ext (e.symm.injective (congrArg Subtype.val h))
  have hJ : IsSolvable J := hf.lieAlgebra_isSolvable
  refine (LieIdeal.solvable_iff_le_radical R 𝔤 J).1 hJ ?_
  change e.symm (e x) ∈ radical R 𝔤
  rwa [e.symm_apply_apply]

/-- A Lie algebra has trivial radical if it has no nonzero abelian ideal that is invariant under all
automorphisms. -/
theorem hasTrivialRadical_of_forall_invariant [IsNoetherian R 𝔤]
    (h : ∀ I : LieIdeal R 𝔤, IsLieAbelian I → (∀ e : 𝔤 ≃ₗ⁅R⁆ 𝔤, ∀ x ∈ I, e x ∈ I) → I = ⊥) :
    HasTrivialRadical R 𝔤 := by
  refine ⟨(abelian_of_solvable_ideal_eq_bot_iff (radical R 𝔤)).1 ?_⟩
  exact h _ (abelian_derivedAbelianOfIdeal _) fun e =>
    map_mem_derivedAbelianOfIdeal fun x hx => map_mem_radical e hx

end P0109.General
