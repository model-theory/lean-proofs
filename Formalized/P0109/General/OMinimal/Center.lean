module

public import Formalized.P0109.General.OMinimal.Sorts
import Formalized.P0109.General.OMinimal.Commutators

/-!
# The centre of a tame group without a radical

Let `Q` be a definably connected tame group that has no nontrivial definable normal solvable
subgroup without elements of finite order. We show that every definable normal subgroup `P` of `Q`
whose commutators lie in the centre of `Q` is itself contained in the centre
(`le_center_of_commutator_mem_center`). So the quotient `S` of `Q` by its centre has no nontrivial
commutative definable normal subgroup (`eq_bot_of_commute_quotient_center`), and every nontrivial
element of `S` has infinitely many conjugates (`eq_one_of_finite_conj_quotient_center`).
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {Q : Type w} [Group Q] {D : L.InterpGroup M Q}

/-- Let `Q` be a definably connected tame group without a radical. If the commutators of a definable
normal subgroup `P` lie in the centre of `Q`, then `P` lies in the centre of `Q`. -/
theorem le_center_of_commutator_mem_center (hD : IsTame D) (hc : IsDefinablyConnected D)
    (hr : HasTrivialRadical D) {P : Subgroup Q} [P.Normal] (hP : D.IsDefinable (P : Set Q))
    (h : ∀ x ∈ P, ∀ y ∈ P, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center Q) : P ≤ Subgroup.center Q := by
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  refine hD.isTameSort.le_center_of_commutator_mem_center (fun H _ hH hfin => ?_)
    (fun N hN hND hcomm htor => ?_) (isDefinable_iff_plots.1 hP) h
  · rw [Subgroup.relIndex_top_right] at hfin
    exact hc H (isDefinable_iff_plots.2 hH) ⟨hfin⟩
  · exact hr N hN (isDefinable_iff_plots.2 hND)
      (Group.isSolvable_of_comm fun x y => Subtype.ext (hcomm x x.2 y y.2)) htor

/-- The centre of a group is definable. -/
theorem isDefinable_center (D : L.InterpGroup M Q) : D.IsDefinable (Subgroup.center Q : Set Q) := by
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  exact isDefinable_iff_plots.2 isDefinableSetOver_center

/-- The quotient of a definably connected tame group without a radical by its centre has no
nontrivial commutative definable normal subgroup. -/
theorem eq_bot_of_commute_quotient_center (hD : IsTame D) (hc : IsDefinablyConnected D)
    (hr : HasTrivialRadical D) (hZ : D.IsDefinable (Subgroup.center Q : Set Q))
    {A : Subgroup (Q ⧸ Subgroup.center Q)} [A.Normal]
    (hA : (D.quotient (Subgroup.center Q) hZ).IsDefinable (A : Set (Q ⧸ Subgroup.center Q)))
    (h : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) : A = ⊥ := by
  have h₁ := le_center_of_commutator_mem_center hD hc hr
    (P := A.comap (QuotientGroup.mk' (Subgroup.center Q))) ((isDefinableHom_mk hZ).preimage hA)
    fun x hx y hy => by
      have h₂ := h _ hx _ hy
      refine (QuotientGroup.eq_one_iff _).1 ?_
      change QuotientGroup.mk' (Subgroup.center Q) (x * y * x⁻¹ * y⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, h₂, mul_inv_cancel_right, mul_inv_cancel]
  refine eq_bot_iff.2 fun q hq => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ q
  exact (QuotientGroup.eq_one_iff x).2 (h₁ hq)

/-- Every nontrivial element of the quotient of a definably connected tame group without a radical
by its centre has infinitely many conjugates. -/
theorem eq_one_of_finite_conj_quotient_center (hD : IsTame D) (hc : IsDefinablyConnected D)
    (hr : HasTrivialRadical D) {x : Q ⧸ Subgroup.center Q}
    (hx : (range fun g : Q ⧸ Subgroup.center Q => g * x * g⁻¹).Finite) : x = 1 := by
  have hZ := isDefinable_center D
  let := plots (D.quotient (Subgroup.center Q) hZ)
  have := isSort_plots (D.quotient (Subgroup.center Q) hZ)
  have := definableMul_plots (D.quotient (Subgroup.center Q) hZ)
  -- The element `x` lies in the centre of the quotient, and the centre is trivial.
  have h₁ : x ∈ Subgroup.centralizer (univ : Set (Q ⧸ Subgroup.center Q)) := by
    refine mem_centralizer_of_finite_conj (L := L) (M := M) (P := ⊤)
      (isDefinable_iff_plots.1 isDefinable_univ) (fun H _ hH hfin => ?_)
      (hx.subset (image_subset_range _ _))
    rw [Subgroup.relIndex_top_right] at hfin
    exact hc.quotient hZ H (isDefinable_iff_plots.2 hH) ⟨hfin⟩
  have h₂ := eq_bot_of_commute_quotient_center hD hc hr hZ
    (A := Subgroup.center (Q ⧸ Subgroup.center Q)) (isDefinable_center _)
    fun y _ z hz => Subgroup.mem_center_iff.1 hz y
  rw [Subgroup.centralizer_univ, h₂] at h₁
  exact h₁

end P0109.General
