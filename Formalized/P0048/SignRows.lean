module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Formalized.P0048.SignPatterns

/-!
# P0048: two rows of polynomials in one variable

Let `p 0, …, p (m - 1)` and `q 0, …, q (m - 1)` be polynomials of degree at most `d` over a real
closed field with its order. They have at most `2 m d` roots, so at most `4 m d + 2` sign patterns
occur. If the two families of signs were independent of each other, there would be at least `m ^ 2`
sign patterns. This is impossible for large `m` (`P0048.not_forall_exists_sign_rows`).
-/

@[expose] public section

open Polynomial

namespace P0048

/-- **Two rows of polynomials are not independent.** -/
theorem not_forall_exists_sign_rows {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] {d m : ℕ} (hm : 4 * d + 3 ≤ m) {p q : Fin m → R[X]}
    (hp : ∀ l, (p l).natDegree ≤ d) (hq : ∀ l, (q l).natDegree ≤ d) (s t : Prop) :
    ¬ ∀ f g : Fin m, ∃ a : R,
      ((0 ≤ (p f).eval a ↔ s) ∧ ∀ l, f < l → (0 ≤ (p l).eval a ↔ ¬ s)) ∧
        ((0 ≤ (q g).eval a ↔ t) ∧ ∀ l, g < l → (0 ≤ (q l).eval a ↔ ¬ t)) := by
  classical
  intro hall
  let P : Fin m ⊕ Fin m → R[X] := Sum.elim p q
  have hP : ∀ i, (P i).natDegree ≤ d := by
    rintro (i | i)
    exacts [hp i, hq i]
  let Z : Finset R := Finset.univ.biUnion fun i => (P i).roots.toFinset
  have hZcard : Z.card ≤ (m + m) * d := by
    refine (Finset.card_biUnion_le_card_mul _ _ d fun i _ => ?_).trans (by simp)
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hP i))
  have hZ : ∀ i, P i = 0 ∨ ∀ x, (P i).eval x = 0 → x ∈ Z := fun i => by
    refine or_iff_not_imp_left.2 fun h x hx => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ?_⟩
    exact Multiset.mem_toFinset.2 ((mem_roots h).2 hx)
  choose a ha hb using hall
  let F (x : Fin m × Fin m) : Fin ((m + m) * d + 1) × Prop :=
    (⟨(Z.filter (· < a x.1 x.2)).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hZcard)⟩, a x.1 x.2 ∈ Z)
  have hF : Function.Injective F := by
    rintro ⟨f, g⟩ ⟨f', g'⟩ h
    have h₁ : (Z.filter (· < a f g)).card = (Z.filter (· < a f' g')).card :=
      congrArg (fun x => (x.1 : ℕ)) h
    have h₂ : a f g ∈ Z ↔ a f' g' ∈ Z := iff_of_eq (congrArg Prod.snd h)
    have hsign : ∀ i, 0 ≤ (P i).eval (a f g) ↔ 0 ≤ (P i).eval (a f' g') := fun i => by
      rw [← sign_nonneg_iff, sign_eval_eq_of_card_eq (hZ i) h₁ h₂, sign_nonneg_iff]
    have hnot : ∀ {u v s : Prop}, (u ↔ v) → (u ↔ s) → ¬ (v ↔ ¬ s) := by tauto
    refine Prod.ext ?_ ?_
    · rcases lt_trichotomy f f' with h | h | h
      · exact absurd ((ha f g).2 f' h) (hnot (hsign (.inl f')).symm (ha f' g').1)
      · exact h
      · exact absurd ((ha f' g').2 f h) (hnot (hsign (.inl f)) (ha f g).1)
    · rcases lt_trichotomy g g' with h | h | h
      · exact absurd ((hb f g).2 g' h) (hnot (hsign (.inr g')).symm (hb f' g').1)
      · exact h
      · exact absurd ((hb f' g').2 g h) (hnot (hsign (.inr g)) (hb f g).1)
  have hcard := Nat.card_le_card_of_injective F hF
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, Fintype.card_prop] at hcard
  nlinarith [Nat.mul_le_mul hm (le_refl m)]

end P0048
