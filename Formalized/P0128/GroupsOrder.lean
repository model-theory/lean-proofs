module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Ring.AddAut
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# P0128: the nonabelian group of order `p ^ 3` and exponent `p ^ 2`

Let `p` be a prime.

* `P0128.center_of_card_eq_cube`: in a nonabelian group of order `p ^ 3` the centre has `p`
  elements, and all `p`-th powers and all commutators are central.
* `P0128.exponent_eq_sq_iff`: such a group has exponent `p ^ 2` if and only if `x ^ p ≠ 1` for some
  `x`.
* `P0128.exists_card_eq_cube`: if `p` is odd, then there is a nonabelian group of order `p ^ 3` and
  exponent `p ^ 2`. The example is the group of all maps `x ↦ u x + a` of the ring `ℤ / p ^ 2`,
  where `u` is a power of `1 + p`.
-/

@[expose] public section

namespace P0128

open Subgroup
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime] {M : Type*} [Group M]

/-- **Nonabelian groups of order `p ^ 3`.** The centre has `p` elements, and all `p`-th powers and
all commutators are central. -/
theorem center_of_card_eq_cube (hM : Nat.card M = p ^ 3) (hne : ∃ x y : M, x * y ≠ y * x) :
    Nat.card (center M) = p ∧ (∀ x : M, x ^ p ∈ center M) ∧ ∀ x y : M, ⁅x, y⁆ ∈ center M := by
  have hp : p.Prime := Fact.out
  have : Finite M := Nat.finite_of_card_ne_zero (by rw [hM]; exact pow_ne_zero _ hp.ne_zero)
  have hcyc : ¬ IsCyclic (M ⧸ center M) := fun h => by
    obtain ⟨x, y, hxy⟩ := hne
    have := isMulCommutative_of_isCyclic_quotient_center_self M
    exact hxy (mul_comm' x y)
  obtain ⟨k, hk, hk'⟩ := IsPGroup.card_center_eq_prime_pow hM three_pos
  have hmul : p ^ k * Nat.card (M ⧸ center M) = p ^ 3 := by
    rw [← hk', ← hM, ← index_eq_card, card_mul_index]
  have hk1 : k = 1 := by
    by_contra h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    refine hcyc (isCyclic_of_card_dvd_prime (p := p) ⟨p ^ j, ?_⟩)
    refine Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) ?_
    linear_combination -hmul
  subst hk1
  have hcard : Nat.card (M ⧸ center M) = p ^ 2 :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by linear_combination hmul)
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard
  refine ⟨by rw [hk', pow_one], fun x => ?_, fun x y => ?_⟩
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp).1 (hcard ▸ orderOf_dvd_natCard (x : M ⧸ center M))
    have hj2 : j ≠ 2 := by
      rintro rfl
      exact hcyc (isCyclic_of_orderOf_eq_card _ (hj'.trans hcard.symm))
    refine orderOf_dvd_iff_pow_eq_one.1 (hj' ▸ ?_)
    exact (pow_dvd_pow p (by omega : j ≤ 1)).trans (pow_one p).dvd
  · rw [← QuotientGroup.eq_one_iff]
    refine (map_commutatorElement (QuotientGroup.mk' (center M)) x y).trans ?_
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm' _ _)

/-- A nonabelian group of order `p ^ 3` has exponent `p ^ 2` if and only if `x ^ p ≠ 1` for some
`x`. -/
theorem exponent_eq_sq_iff (hM : Nat.card M = p ^ 3) (hne : ∃ x y : M, x * y ≠ y * x) :
    Monoid.exponent M = p ^ 2 ↔ ∃ x : M, x ^ p ≠ 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hc, hpow, -⟩ := center_of_card_eq_cube hM hne
  constructor
  · intro h
    by_contra! h'
    have h₁ := h ▸ Monoid.exponent_dvd_of_forall_pow_eq_one h'
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (h₁.trans (pow_one p).symm.dvd)
    omega
  · rintro ⟨x, hx⟩
    have h₁ : Monoid.exponent M ∣ p ^ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one fun y => by
      have := pow_card_eq_one' (x := (⟨y ^ p, hpow y⟩ : center M))
      rw [hc] at this
      rw [sq, pow_mul]
      exact congrArg Subtype.val this
    obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp).1 h₁
    obtain hj2 | hj2 : j = 2 ∨ j ≤ 1 := by omega
    · rw [hj', hj2]
    · refine (hx (Monoid.exponent_dvd_iff_forall_pow_eq_one.1 (hj' ▸ ?_) x)).elim
      exact (pow_dvd_pow p hj2).trans (pow_one p).dvd

/-- **An example.** For every odd prime `p` there is a nonabelian group of order `p ^ 3` and
exponent `p ^ 2`. -/
theorem exists_card_eq_cube (hp2 : p ≠ 2) : ∃ (M : Type) (_ : Group M), Nat.card M = p ^ 3 ∧
    Monoid.exponent M = p ^ 2 ∧ ∃ x y : M, x * y ≠ y * x := by
  have hp : p.Prime := Fact.out
  have hu : orderOf (1 + p : ZMod (p ^ 2)) = p := by
    simpa using ZMod.orderOf_one_add_prime hp hp2 1
  let u : (ZMod (p ^ 2))ˣ := Units.ofPowEqOne _ p (orderOf_dvd_iff_pow_eq_one.1 hu.dvd) hp.ne_zero
  have hu' : orderOf u = p := by rw [← orderOf_units]; exact hu
  let φ : zpowers u →* MulAut (Multiplicative (ZMod (p ^ 2))) :=
    ((MulAutMultiplicative (ZMod (p ^ 2))).symm.toMonoidHom.comp AddAut.mulLeft).comp
      (zpowers u).subtype
  let M := Multiplicative (ZMod (p ^ 2)) ⋊[φ] zpowers u
  have hM : Nat.card M = p ^ 3 := by
    rw [SemidirectProduct.card, Nat.card_zpowers, hu']
    simp [pow_succ]
  have hp0 : (p : ZMod (p ^ 2)) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff p (p ^ 2)).1 h
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (this.trans (pow_one p).symm.dvd)
    omega
  have hne : ∃ x y : M, x * y ≠ y * x := by
    refine ⟨SemidirectProduct.inr ⟨u, mem_zpowers u⟩, SemidirectProduct.inl (.ofAdd 1),
      fun h => hp0 ?_⟩
    have h₁ : 0 + (1 + p : ZMod (p ^ 2)) * 1 = 1 + ((1 : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * 0 :=
      congrArg (fun x : M => x.left.toAdd) h
    simpa using h₁
  refine ⟨M, inferInstance, hM, (exponent_eq_sq_iff hM hne).2
    ⟨SemidirectProduct.inl (.ofAdd 1), fun h => hp0 ?_⟩, hne⟩
  rw [← map_pow, ← map_one (SemidirectProduct.inl (φ := φ))] at h
  simpa using congrArg Multiplicative.toAdd (SemidirectProduct.inl_injective h)

end P0128
