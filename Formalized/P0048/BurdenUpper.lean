module

public import Formalized.Common.Burden
public import Formalized.Common.InpPatternRows
public import Formalized.P0048.ShiftContradiction
import Formalized.P0048.Bounded
import Formalized.P0048.OrderFormula
import Formalized.P0048.Orders
import Formalized.P0048.SignRows
import TauCeti.Algebra.Order.Ring.Ordering.RealClosure

/-!
# P0048: an upper bound for the burden

Let `K` be a bounded pseudo real closed field of characteristic zero with `n ≥ 1` orders. We show
that the theory of `K` in the language of rings has no inp-pattern with more than `n` rows for the
formula `x = x` in one variable (`P0048.not_hasInpPattern`).

**The proof.** Suppose that there is such a pattern. Let `Δ` be a class of formulas such that no
family of formulas in `Δ`, one for each row, has independent rows of a certain length `m`. By
`FirstOrder.Language.IsInpPattern.exists_shift` there are a row and a shift `σ` of this row that
respects a given solution `a` of the pattern, for all formulas in `Δ`. We take for `Δ` the formulas
that say that `x` is equal to one of the parameters, and the formulas that say that a polynomial is
nonnegative at `x` for one of the orders. This class has the required property.

* If the formula for one row says that `x` is equal to a parameter, then the truth values in this
  row determine `x` or a parameter, and so the rows are not independent.
* Otherwise all the formulas belong to orders, and two rows belong to the same order, because there
  are more rows than orders. By `P0048.not_forall_exists_sign_rows` two rows of polynomials of
  bounded degree are not independent for one order.

Now `P0048.false_of_shift` gives a contradiction.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Polynomial TauCeti

universe u

namespace P0048

/-- The formula `ψ(x; z)` says that `x` is equal to the element `z l`. -/
def IsCoordinateFormula {K : Type u} {e : ℕ} (l : Fin e)
    (ψ : Language.ring[[K]].Formula (Fin 1 ⊕ Fin e)) : Prop :=
  ∀ (M : Type u) [Language.ring[[K]].Structure M] (x : Fin 1 → M) (z : Fin e → M),
    ψ.Realize (Sum.elim x z) ↔ x 0 = z l

/-- If the formula for one of at least two rows says that `x` is equal to a parameter, then the rows
are not independent. -/
theorem not_hasIndependentRowsAt_of_isCoordinateFormula {K : Type u} {ι : Type} [Nontrivial ι]
    {r : ι → ℕ} {ψ : ∀ i, Language.ring[[K]].Formula (Fin 1 ⊕ Fin (r i))} {i₀ : ι}
    {l₀ : Fin (r i₀)} (h₀ : IsCoordinateFormula l₀ (ψ i₀)) (U : Type u)
    [Language.ring[[K]].Structure U] : ¬ HasIndependentRowsAt ψ U 3 := by
  classical
  rintro ⟨s, e, he⟩
  by_cases hs : s i₀
  · -- The first row determines `x`, so the truth values in another row are determined.
    obtain ⟨i₁, hi₁⟩ := exists_ne i₀
    obtain ⟨a, ha⟩ := he fun _ => 0
    obtain ⟨b, hb⟩ := he (Function.update (fun _ => 0) i₁ 1)
    have h₁ : a 0 = e i₀ 0 l₀ := (h₀ U a _).1 ((ha i₀).1.2 hs)
    have h₂ : b 0 = e i₀ 0 l₀ := by
      have h := (hb i₀).1.2 hs
      rw [Function.update_of_ne hi₁.symm] at h
      exact (h₀ U b _).1 h
    have hab : a = b := funext fun w => by rw [Subsingleton.elim w 0, h₁, h₂]
    have h₃ := (ha i₁).2 1 (by decide)
    have h₄ := (hb i₁).1
    rw [Function.update_self, ← hab] at h₄
    exact iff_not_self (h₄.symm.trans h₃)
  · -- The last two parameters are equal.
    obtain ⟨a, ha⟩ := he fun _ => 0
    obtain ⟨b, hb⟩ := he fun _ => 1
    have h₁ : a 0 = e i₀ 1 l₀ := (h₀ U a _).1 (((ha i₀).2 1 (by decide)).2 hs)
    have h₂ : a 0 = e i₀ 2 l₀ := (h₀ U a _).1 (((ha i₀).2 2 (by decide)).2 hs)
    have h₃ : b 0 = e i₀ 2 l₀ := (h₀ U b _).1 (((hb i₀).2 2 (by decide)).2 hs)
    exact hs ((hb i₀).1.1 ((h₀ U b _).2 (h₃.trans (h₂.symm.trans h₁))))

/-- If the formulas for two rows belong to the same order, then the rows are not independent. -/
theorem not_hasIndependentRowsAt_of_isOrderFormula {K : Type u} [Field K] [CompatibleRing K]
    {ι : Type} {r : ι → ℕ} {ψ : ∀ i, Language.ring[[K]].Formula (Fin 1 ⊕ Fin (r i))}
    {P : OrderingSpace K} {i i' : ι} (hii : i ≠ i') (hi : IsOrderFormula P (ψ i))
    (hi' : IsOrderFormula P (ψ i')) (U : Type u) [Language.ring[[K]].Structure U]
    [U ⊨ Language.ring[[K]].completeTheory K] :
    ¬ HasIndependentRowsAt ψ U (4 * max (r i) (r i') + 3) := by
  classical
  rintro ⟨s, e, he⟩
  obtain ⟨_, _, hU, hU'⟩ := exists_isFieldStructure K U
  obtain ⟨Q, hQ⟩ := hU'.exists_comap_eq P
  obtain ⟨R, _, _, hR⟩ := OrderingSpace.exists_isRealClosure Q
  have := hR.isRealClosed
  let := (default : OrderingSpace R).linearOrder
  have := (default : OrderingSpace R).isStrictOrderedRing_linearOrder
  have hdeg : ∀ {n : ℕ} (y : Fin n → U), n ≤ max (r i) (r i') →
      ((polyOf y).map (algebraMap U R)).natDegree ≤ max (r i) (r i') := fun y hn =>
    (natDegree_map_le.trans (natDegree_le_of_degree_le (degree_polyOf_lt y).le)).trans hn
  have key : ∀ {n : ℕ} {θ : Language.ring[[K]].Formula (Fin 1 ⊕ Fin n)}, IsOrderFormula P θ →
      ∀ (a : Fin 1 → U) (y : Fin n → U),
        0 ≤ ((polyOf y).map (algebraMap U R)).eval (algebraMap U R (a 0)) ↔
          θ.Realize (Sum.elim a y) := by
    intro n θ hθ a y
    rw [hθ U hU' Q hQ, eval_map_algebraMap, aeval_algebraMap_apply, hR.mem_cone_iff,
      IsRealClosed.nonneg_iff_isSquare]
    rfl
  refine not_forall_exists_sign_rows (R := R) le_rfl (fun l => hdeg (e i l) (le_max_left _ _))
    (fun l => hdeg (e i' l) (le_max_right _ _)) (s i) (s i') fun f g => ?_
  obtain ⟨a, ha⟩ := he fun w => if w = i then f else g
  have h₁ := ha i
  have h₂ := ha i'
  rw [ite_eq_left rfl] at h₁
  rw [ite_eq_right hii.symm] at h₂
  refine ⟨algebraMap U R (a 0), ⟨(key hi a _).trans h₁.1, fun l hl => ?_⟩,
    (key hi' a _).trans h₂.1, fun l hl => ?_⟩
  · exact (key hi a _).trans (h₁.2 l hl)
  · exact (key hi' a _).trans (h₂.2 l hl)

/-- **An upper bound for the burden.** The theory of a bounded pseudo real closed field of
characteristic zero with at least one order has no inp-pattern in one variable with more rows than
orders. -/
theorem not_hasInpPattern {K : Type u} [Field K] [CharZero K] [CompatibleRing K] (hK : IsPRC K)
    (hb : IsBounded K) (hkey : HasShifts K) [Nonempty (OrderingSpace K)] {ι : Type} [Finite ι]
    (hι : Nat.card (OrderingSpace K) < Nat.card ι) :
    ¬ (Language.ring.completeTheory K).HasInpPattern (Fin 1) ι := by
  classical
  intro h
  obtain ⟨r, d, hd₁, hd₂⟩ := hb.exists_isSquare
  have hd : IsSquareClasses d := ⟨hd₁, hd₂⟩
  have := hd.finite_orderingSpace
  have hnt : Nontrivial ι := Finite.one_lt_card_iff_nontrivial.1
    (lt_of_le_of_lt (Nat.card_pos (α := OrderingSpace K)) hι)
  obtain ⟨M, _, _, hM, m, φ, k, c, hc⟩ := h.of_isExpansionOn (lhomWithConstants Language.ring K)
  let Δ (e : ℕ) (ψ : Language.ring[[K]].Formula (Fin 1 ⊕ Fin e)) : Prop :=
    (∃ P : OrderingSpace K, IsOrderFormula P ψ) ∨ ∃ l : Fin e, IsCoordinateFormula l ψ
  obtain ⟨i, U, _, hMU, N, σ, c', a, hσc, hφa, hk, hσ⟩ := hc.exists_shift Δ fun e ψ hψ => by
    by_cases hcoord : ∃ i₀, ∃ l, IsCoordinateFormula l (ψ i₀)
    · obtain ⟨i₀, l, h₀⟩ := hcoord
      exact ⟨3, fun U _ _ => not_hasIndependentRowsAt_of_isCoordinateFormula h₀ U⟩
    · choose P hP using fun i => (hψ i).resolve_right fun h => hcoord ⟨i, h⟩
      obtain ⟨i, i', hii, hPP⟩ : ∃ i i', i ≠ i' ∧ P i = P i' := by
        by_contra! hcon
        exact absurd (Nat.card_le_card_of_injective P fun i i' h =>
          by_contra fun hne => hcon i i' hne h) (not_le.2 hι)
      refine ⟨4 * max (e i) (e i') + 3, fun U _ hMU => ?_⟩
      have : U ⊨ Language.ring[[K]].completeTheory K := hMU.theory_model
      exact not_hasIndependentRowsAt_of_isOrderFormula hii (hP i) (hPP ▸ hP i') U
  have : U ⊨ Language.ring[[K]].completeTheory K := hMU.theory_model
  refine false_of_shift hK hb hkey hσc hφa hk ?_ fun P e => ?_
  · obtain ⟨ψ, -, hψ⟩ := exists_equalityFormula (Language.ring[[K]].completeTheory K)
    exact ⟨ψ, hψ, hσ 1 ψ (.inr ⟨0, hψ⟩)⟩
  · obtain ⟨ψ, -, hψ⟩ := exists_orderFormula hd P e
    exact ⟨ψ, hψ, hσ e ψ (.inl ⟨P, hψ⟩)⟩

end P0048
