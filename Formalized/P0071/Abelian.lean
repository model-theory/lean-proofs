module

public import Formalized.P0071.Relation
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.RingTheory.Henselian.IntegrallyClosed

/-!
# The group of Simonetta is not abelian-by-finite

Let `K` be an algebraically closed field of characteristic `p` with the valuation ring `V`, and let
`t` be a non-unit of `V` with `t ≠ 0`. The group of Simonetta on the set `V / t²V` is nilpotent of
class 2 (`P0071.SimonettaGroup.commutator_le_center`), and it has no abelian subgroup of finite
index (`P0071.SimonettaGroup.not_forall_mul_comm`).

*Proof of the second statement.* Let `k` be the residue field. The residue map is a homomorphism
from the group onto the additive group of `k`. Let `A` be an abelian subgroup of finite index. Its
image `S` has finite index in `k`. Since `k` is infinite, `S` is infinite. In the group we have
`a ⋆ b - b ⋆ a = t (a^p b - b^p a)`. So for the residues `α` and `β` of elements of `A` we have
`α^p β = β^p α`. If `α ≠ 0`, then only finitely many `β` satisfy this equation, a contradiction.
-/

@[expose] public section

open IsLocalRing
open scoped Polynomial commutatorElement

universe u

namespace P0071.SimonettaGroup

variable {K : Type u} [Field K] {V : ValuationSubring K} {t : V} {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The elements whose class in `V / t²V` is a multiple of `t` lie in the centre. -/
theorem mem_center_of_val_eq {a : SimonettaGroup V t p} {c : V ⧸ Ideal.span {t ^ 2}}
    (ha : a.val = tBar t * c) : a ∈ Subgroup.center (SimonettaGroup V t p) := by
  have hp : (tBar t * c) ^ p = 0 := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
    rw [hq, pow_add, mul_pow, sq (tBar t), tBar_mul_tBar, zero_mul, zero_mul]
  refine Subgroup.mem_center_iff.2 fun g => SimonettaGroup.ext ?_
  rw [val_mul, val_mul, ha, hp]
  linear_combination (g.val ^ p * c) * tBar_mul_tBar (t := t)

/-- **The group of Simonetta is nilpotent of class at most 2**: all commutators lie in the
centre. -/
theorem commutator_le_center :
    commutator (SimonettaGroup V t p) ≤ Subgroup.center (SimonettaGroup V t p) := by
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  -- the element `z` with `a ⋆ b = z ⋆ (b ⋆ a)`
  let z : SimonettaGroup V t p := ⟨tBar t * (a.val ^ p * b.val - b.val ^ p * a.val)⟩
  have hz : a * b = z * (b * a) := by
    have hp : tBar t * (tBar t * (a.val ^ p * b.val - b.val ^ p * a.val)) ^ p = 0 := by
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
      generalize a.val ^ p * b.val - b.val ^ p * a.val = c
      rw [hq, pow_succ' (tBar t * c) q, ← mul_assoc, ← mul_assoc, tBar_mul_tBar, zero_mul, zero_mul]
    ext
    rw [val_mul, val_mul, val_mul, hp]
    ring
  have h : ⁅a, b⁆ = z := by
    rw [commutatorElement_def, mul_assoc, ← mul_inv_rev, hz, mul_inv_cancel_right]
  rw [h]
  exact mem_center_of_val_eq rfl

/-- The residue map on the ring `V / t²V`. -/
noncomputable def quotientResidue (ht : t ∈ maximalIdeal V) :
    V ⧸ Ideal.span {t ^ 2} →+* ResidueField V :=
  Ideal.Quotient.lift (Ideal.span {t ^ 2}) (residue V) fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
    rw [map_mul, map_pow, (residue_eq_zero_iff t).2 ht, zero_pow two_ne_zero, zero_mul]

omit [Fact p.Prime] [CharP K p] in
theorem quotientResidue_mul (ht : t ∈ maximalIdeal V) (a b : SimonettaGroup V t p) :
    quotientResidue ht (a * b).val = quotientResidue ht a.val + quotientResidue ht b.val := by
  have h : quotientResidue ht (tBar t) = 0 := (residue_eq_zero_iff t).2 ht
  rw [val_mul, map_add, map_add, map_mul, map_mul, h, zero_mul, zero_mul, add_zero]

/-- The residue map from the group of Simonetta to the additive group of the residue field. -/
noncomputable def residueHom (ht : t ∈ maximalIdeal V) :
    SimonettaGroup V t p →* Multiplicative (ResidueField V) where
  toFun a := .ofAdd (quotientResidue ht a.val)
  map_one' := congrArg Multiplicative.ofAdd (map_zero _)
  map_mul' a b := congrArg Multiplicative.ofAdd (quotientResidue_mul ht a b)

theorem residueHom_surjective (ht : t ∈ maximalIdeal V) :
    Function.Surjective (residueHom (p := p) ht) := fun y => by
  obtain ⟨x, hx⟩ := residue_surjective (R := V) y.toAdd
  exact ⟨of t p x, congrArg Multiplicative.ofAdd hx⟩

omit [Fact p.Prime] [CharP K p] in
/-- If two elements of the group commute, then their residues `α` and `β` satisfy
`α^p β = β^p α`. -/
theorem residue_pow_mul_eq (ht₀ : t ≠ 0) (ht : t ∈ maximalIdeal V) {a b : SimonettaGroup V t p}
    (h : a * b = b * a) : quotientResidue ht a.val ^ p * quotientResidue ht b.val =
      quotientResidue ht b.val ^ p * quotientResidue ht a.val := by
  obtain ⟨a, rfl⟩ := of_surjective a
  obtain ⟨b, rfl⟩ := of_surjective b
  have h₁ : tBar t * Ideal.Quotient.mk _ a ^ p * Ideal.Quotient.mk _ b =
      tBar t * Ideal.Quotient.mk _ b ^ p * Ideal.Quotient.mk _ a := by
    have h₁ := congrArg val h
    rw [val_mul, val_mul, add_comm (of t p b).val] at h₁
    exact add_left_cancel h₁
  have h₂ : Ideal.Quotient.mk (Ideal.span {t ^ 2}) (t * (a ^ p * b - b ^ p * a)) = 0 := by
    simp only [map_mul, map_sub, map_pow]
    linear_combination h₁
  have ht' : 0 < V.valuation (t : K) :=
    pos_iff_ne_zero.2 ((map_ne_zero _).2 fun h => ht₀ (Subtype.ext h))
  rw [quotient_mk_eq_zero_iff, sq] at h₂
  have h₃ : V.valuation ((a ^ p * b - b ^ p * a : V) : K) ≤ V.valuation (t : K) := by
    refine (mul_le_mul_iff_right₀ ht').1 (le_trans (le_of_eq ?_) h₂)
    rw [← map_mul]
    rfl
  have h₄ : residue V (a ^ p * b - b ^ p * a) = 0 :=
    (residue_eq_zero_iff _).2 ((V.valuation_lt_one_iff _).2
      (h₃.trans_lt ((V.valuation_lt_one_iff _).1 ht)))
  rw [map_sub, map_mul, map_mul, map_pow, map_pow] at h₄
  exact sub_eq_zero.1 h₄

/-- **The group of Simonetta is not abelian-by-finite.** Let `K` be algebraically closed, and let
`t ≠ 0` be a non-unit of the valuation ring `V`. Then no subgroup of finite index is abelian. -/
theorem not_forall_mul_comm [IsAlgClosed K] (ht₀ : t ≠ 0) (ht : t ∈ maximalIdeal V)
    (A : Subgroup (SimonettaGroup V t p)) [A.FiniteIndex] : ¬ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  intro hA
  have : IsAlgClosed (ResidueField V) := TauCeti.ValuationRing.isAlgClosed_residueField V K
  -- the image of `A` in the residue field is infinite
  let S : Subgroup (Multiplicative (ResidueField V)) := A.map (residueHom ht)
  have hS : S.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective A (residueHom_surjective ht)
  have hS' : Infinite S := by
    by_contra h
    have h := not_infinite_iff_finite.1 h
    exact not_finite_iff_infinite.2 (inferInstanceAs (Infinite (ResidueField V)))
      ((Subgroup.finite_iff_finite_and_finiteIndex (H := S)).2 ⟨h, hS⟩)
  -- an element `a` of `A` with residue `α ≠ 0`
  obtain ⟨⟨_, a, ha, rfl⟩, hα⟩ := exists_ne (1 : S)
  have hα : quotientResidue ht a.val ≠ 0 :=
    fun h => hα (Subtype.ext (congrArg Multiplicative.ofAdd h))
  -- the residues of elements of `A` are roots of the polynomial `α^p X - α X^p`
  let P : (ResidueField V)[X] := .C (quotientResidue ht a.val ^ p) * .X -
    .C (quotientResidue ht a.val) * .X ^ p
  have hP : P ≠ 0 := fun h => by
    have h₁ : P.coeff p = -quotientResidue ht a.val := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_of_ne_one (Fact.out : p.Prime).ne_one, Polynomial.coeff_X_pow_self,
        mul_zero, mul_one, zero_sub]
    rw [h, Polynomial.coeff_zero] at h₁
    exact hα (neg_eq_zero.1 h₁.symm)
  refine hS'.not_finite (((Polynomial.finite_setOfPred_isRoot hP).preimage
    Multiplicative.toAdd.injective.injOn).subset ?_)
  rintro _ ⟨b, hb, rfl⟩
  change P.eval (quotientResidue ht b.val) = 0
  have h := residue_pow_mul_eq ht₀ ht (hA a ha b hb)
  simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  rw [h]
  ring

end P0071.SimonettaGroup
