module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Exponent

/-!
# Groups in which any two elements other than `1` are conjugate

Let `G` be a group that is not abelian, such that any two elements of `G` other than `1` are
conjugate. Then `G` is simple (`P0038.isSimpleGroup_of_isConj`), torsion-free
(`P0038.pow_ne_one_of_isConj`) and divisible (`P0038.exists_pow_eq_of_isConj`). These are elementary
facts on groups.

*Torsion-free.* If some element other than `1` has finite order, then some element has a prime order
`p`, and so all elements other than `1` have the order `p`. If `p = 2`, then `G` is abelian. Let `p`
be odd and `b ≠ 1`. Some `c` conjugates `b` to `b⁻¹`. So `c ^ 2` commutes with `b`. Since `c` is a
power of `c ^ 2`, it commutes with `b`, too, and `b = b⁻¹`. This is not possible.
-/

@[expose] public section

namespace P0038

variable {G : Type*} [Group G]

/-- If any two elements of `G` other than `1` are conjugate, and `G` has more than one element, then
`G` is simple. -/
theorem isSimpleGroup_of_isConj [Nontrivial G] (h : ∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b) :
    IsSimpleGroup G where
  eq_bot_or_eq_top_of_normal H hH := by
    refine or_iff_not_imp_left.2 fun hne => (Subgroup.eq_top_iff' H).2 fun b => ?_
    obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
    by_cases hb : b = 1
    · exact hb ▸ H.one_mem
    · obtain ⟨c, rfl⟩ := isConj_iff.1 (h a b (fun ha₁ => ha (Subtype.ext ha₁)) hb)
      exact hH.conj_mem a a.2 c

/-- If `G` is not abelian, and any two elements of `G` other than `1` are conjugate, then `G` is
torsion-free. -/
theorem pow_ne_one_of_isConj (h : ∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b)
    (hG : ∃ a b : G, a * b ≠ b * a) {a : G} (ha : a ≠ 1) {n : ℕ} (hn : n ≠ 0) : a ^ n ≠ 1 := by
  intro han
  -- an element of prime order
  have hpos : orderOf a ≠ 0 := orderOf_ne_zero_iff.2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, han⟩)
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (orderOf_eq_one_iff.not.2 ha)
  obtain ⟨b, hb⟩ : ∃ b : G, orderOf b = p := ⟨_, orderOf_pow_orderOf_div hpos hpa⟩
  have hb₁ : b ≠ 1 := fun h₁ => hp.one_lt.ne (by rw [← hb, h₁, orderOf_one])
  -- so all elements have this order
  have hall (c : G) : c ^ p = 1 := by
    by_cases hc : c = 1
    · rw [hc, one_pow]
    · obtain ⟨g, hg⟩ := h b c hb₁ hc
      rw [← hb, hg.orderOf_eq, pow_orderOf_eq_one]
  rcases hp.eq_two_or_odd' with rfl | ⟨k, rfl⟩
  · obtain ⟨x, y, hxy⟩ := hG
    exact hxy (Commute.of_orderOf_dvd_two (fun g => orderOf_dvd_of_pow_eq_one (hall g)) x y)
  · obtain ⟨c, hc⟩ := h b b⁻¹ hb₁ (inv_ne_one.2 hb₁)
    have h₂ : Commute (c * c : G) b := by
      have := hc.inv_right
      rw [inv_inv] at this
      exact this.mul_left hc
    have h₃ : Commute (c : G) b := by
      have := h₂.pow_left (k + 1)
      rwa [← pow_two, ← pow_mul, mul_add_one, pow_succ, hall, one_mul] at this
    have h₄ : b ^ 2 = 1 := by
      rw [pow_two, mul_eq_one_iff_eq_inv]
      exact mul_right_cancel (h₃.symm.eq.trans hc.eq)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hb ▸ orderOf_dvd_of_pow_eq_one h₄)
    omega

/-- If `G` is not abelian, and any two elements of `G` other than `1` are conjugate, then `G` is
divisible: every element has an `n`-th root for every `n ≥ 1`. -/
theorem exists_pow_eq_of_isConj (h : ∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b)
    (hG : ∃ a b : G, a * b ≠ b * a) (a : G) {n : ℕ} (hn : n ≠ 0) : ∃ b : G, b ^ n = a := by
  by_cases ha : a = 1
  · exact ⟨1, by rw [one_pow, ha]⟩
  · obtain ⟨c, hc⟩ := isConj_iff.1 (h (a ^ n) a (pow_ne_one_of_isConj h hG ha hn) ha)
    exact ⟨c * a * c⁻¹, by rw [conj_pow, hc]⟩

end P0038
