module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Order.Quotient
import Mathlib.Algebra.Order.Group.Unbundled.Basic

/-!
# Quotients of ordered groups

Let `Γ` be a group with a total order that is invariant under all translations, and let `N` be a
convex normal subgroup. Then the quotient `Γ ⧸ N` is a group with a total order that is invariant
under all translations, and the projection is monotone (`exists_orderedQuotient`). The group `Γ`
need not be commutative.

We apply this to the elements of a group that are negligible for a family of letters (file
`LetterFamily`).
-/

@[expose] public section

open Set

universe w

namespace P0109.General

variable {Γ : Type w} [Group Γ] [LinearOrder Γ] [MulLeftStrictMono Γ] [MulRightStrictMono Γ]

/-- **The quotient of an ordered group by a convex normal subgroup.** -/
theorem exists_orderedQuotient (N : Subgroup Γ) (hnormal : N.Normal)
    (hN : (N : Set Γ).OrdConnected) :
    ∃ (V : Type w) (_ : Group V) (_ : LinearOrder V) (_ : MulLeftStrictMono V)
      (_ : MulRightStrictMono V) (π : Γ →* V),
      Monotone π ∧ Function.Surjective π ∧ ∀ g, π g = 1 ↔ g ∈ N := by
  have : MulLeftMono Γ := mulLeftMono_of_mulLeftStrictMono Γ
  have : MulRightMono Γ := mulRightMono_of_mulRightStrictMono Γ
  -- the cosets are convex
  have hcoset : ∀ q : Γ ⧸ N,
      (Quotient.mk (QuotientGroup.leftRel N) ⁻¹' {q} : Set Γ).OrdConnected := fun q => by
    induction q using QuotientGroup.induction_on with
    | H b =>
      refine ⟨fun a ha c hc d hd => ?_⟩
      have ha' : a⁻¹ * b ∈ N := QuotientGroup.eq.1 ha
      have hc' : c⁻¹ * b ∈ N := QuotientGroup.eq.1 hc
      refine QuotientGroup.eq.2 (hN.out hc' ha' ⟨?_, ?_⟩)
      · exact mul_le_mul_left (inv_le_inv_iff.2 hd.2) b
      · exact mul_le_mul_left (inv_le_inv_iff.2 hd.1) b
  let order : LinearOrder (Γ ⧸ N) := @Quotient.instLinearOrder Γ (QuotientGroup.leftRel N) _ hcoset
    fun _ _ => Classical.dec _
  have hle : ∀ a b : Γ, (a : Γ ⧸ N) ≤ b ↔ a ≤ b ∨ a⁻¹ * b ∈ N := fun a b =>
    (@Quotient.mk_le_mk Γ (QuotientGroup.leftRel N) _ hcoset a b).trans
      (or_congr_right QuotientGroup.leftRel_apply)
  have : MulLeftMono (Γ ⧸ N) := ⟨fun c a b h => by
    induction a using QuotientGroup.induction_on with | H a =>
    induction b using QuotientGroup.induction_on with | H b =>
    induction c using QuotientGroup.induction_on with | H c =>
    refine (hle (c * a) (c * b)).2 (((hle a b).1 h).imp (fun h₁ => mul_le_mul_right h₁ c)
      fun h₁ => ?_)
    rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]⟩
  have : MulRightMono (Γ ⧸ N) := ⟨fun c a b h => by
    induction a using QuotientGroup.induction_on with | H a =>
    induction b using QuotientGroup.induction_on with | H b =>
    induction c using QuotientGroup.induction_on with | H c =>
    refine (hle (a * c) (b * c)).2 (((hle a b).1 h).imp (fun h₁ => mul_le_mul_left h₁ c)
      fun h₁ => ?_)
    have h₂ := hnormal.conj_mem _ h₁ c⁻¹
    rwa [inv_inv, ← mul_assoc, ← mul_inv_rev, mul_assoc] at h₂⟩
  exact ⟨Γ ⧸ N, inferInstance, order, inferInstance, inferInstance, QuotientGroup.mk' N,
    fun a b h => (hle a b).2 (.inl h), QuotientGroup.mk'_surjective N, fun g =>
      QuotientGroup.eq_one_iff g⟩

end P0109.General
