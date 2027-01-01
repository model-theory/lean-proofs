module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Sign.Defs
public import Mathlib.FieldTheory.IsRealClosed.Basic
import TauCeti.Algebra.Polynomial.RealClosed.Sign

/-!
# P0048: sign patterns of polynomials in one variable

Let `R` be a real closed field with its order. Finitely many polynomials `p 1, …, p n` of degree at
most `d` have at most `n d` roots in `R`, and the signs of the values do not change between the
roots. So fewer than `2 ^ n` sets `{i | 0 ≤ p i (a)}` occur for `a` in `R` if `n` is large
(`P0048.exists_forall_not_shatter`).
-/

@[expose] public section

open Polynomial

universe u

namespace P0048

/-- Let `Z` be a finite set that contains all roots of `p`. If `a` and `b` have the same number of
elements of `Z` below them, and if both of them or none of them belong to `Z`, then the values of
`p` at `a` and `b` have the same sign. -/
theorem sign_eval_eq_of_card_eq {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] {Z : Finset R} {p : R[X]} (hp : p = 0 ∨ ∀ x, p.eval x = 0 → x ∈ Z) {a b : R}
    (hcard : (Z.filter (· < a)).card = (Z.filter (· < b)).card) (hmem : a ∈ Z ↔ b ∈ Z) :
    SignType.sign (p.eval a) = SignType.sign (p.eval b) := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hcard.symm hmem.symm (le_of_not_ge hab)).symm
  rcases hp with rfl | hp
  · simp
  have hsub : Z.filter (· < a) ⊆ Z.filter (· < b) := fun x hx => by
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans_le hab⟩
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  by_cases ha : a ∈ Z
  · rcases hab.eq_or_lt with rfl | hlt
    · rfl
    · have : a ∈ Z.filter (· < a) := heq ▸ Finset.mem_filter.2 ⟨ha, hlt⟩
      exact absurd (Finset.mem_filter.1 this).2 (lt_irrefl _)
  · refine p.sign_eval_eq_of_forall_mem_uIcc fun x hx h0 => ?_
    rw [Set.uIcc_of_le hab] at hx
    have hxZ := hp x h0
    have hxb : x ≠ b := fun h => ha (hmem.2 (h ▸ hxZ))
    have : x ∈ Z.filter (· < a) := heq ▸ Finset.mem_filter.2 ⟨hxZ, hx.2.lt_of_ne hxb⟩
    exact absurd (Finset.mem_filter.1 this).2 (not_lt.2 hx.1)

/-- **Few sign patterns.** For every `d` there is a number `n` such that no `n` polynomials of
degree at most `d` over a real closed field have all `2 ^ n` sign patterns. -/
theorem exists_forall_not_shatter (d : ℕ) : ∃ n : ℕ, ∀ (R : Type u) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (p : Fin n → R[X]), (∀ i, (p i).natDegree ≤ d) →
      ¬ ∀ I : Set (Fin n), ∃ a : R, ∀ i, 0 ≤ (p i).eval a ↔ i ∈ I := by
  classical
  let k := 4 * d + 1
  refine ⟨k + k, fun R _ _ _ _ p hp hall => ?_⟩
  let Z : Finset R := Finset.univ.biUnion fun i => (p i).roots.toFinset
  have hZcard : Z.card ≤ (k + k) * d := by
    refine (Finset.card_biUnion_le_card_mul _ _ d fun i _ => ?_).trans (by simp)
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hp i))
  have hZ : ∀ i, p i = 0 ∨ ∀ x, (p i).eval x = 0 → x ∈ Z := fun i => by
    refine or_iff_not_imp_left.2 fun h x hx => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ?_⟩
    exact Multiset.mem_toFinset.2 ((mem_roots h).2 hx)
  choose a ha using hall
  let f (I : Set (Fin (k + k))) : Fin ((k + k) * d + 1) × Prop :=
    (⟨(Z.filter (· < a I)).card, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hZcard)⟩,
      a I ∈ Z)
  have hf : Function.Injective f := by
    intro I J hIJ
    have h₁ : (Z.filter (· < a I)).card = (Z.filter (· < a J)).card :=
      congrArg (fun x => (x.1 : ℕ)) hIJ
    have h₂ : a I ∈ Z ↔ a J ∈ Z := iff_of_eq (congrArg Prod.snd hIJ)
    ext i
    rw [← ha I i, ← ha J i, ← sign_nonneg_iff, sign_eval_eq_of_card_eq (hZ i) h₁ h₂,
      sign_nonneg_iff]
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_set, Fintype.card_fin, Fintype.card_fin, Fintype.card_prop, pow_add] at hcard
  have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have h₁ : (k + 1) * (k + 1) ≤ ((k + k) * d + 1) * 2 := (Nat.mul_le_mul hk hk).trans hcard
  have h₂ : k = 4 * d + 1 := rfl
  nlinarith

end P0048
