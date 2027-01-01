module

public import Formalized.Common.Burden
public import Formalized.P0048.Defs
public import Formalized.P0048.Orders
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import TauCeti.Algebra.Order.Ring.Ordering.Space
import Formalized.Common.ACFStable
import Formalized.P0048.Approximation

/-!
# P0048: an inp-pattern with one row for each order

Let `K` be a pseudo real closed field of characteristic zero with finitely many classes of nonzero
elements modulo squares, for example a bounded one. Then the theory of `K` has an inp-pattern in one
variable whose rows are indexed by the orders of `K` (`P0048.hasInpPattern_of_isSquareClasses`). So
the burden is at least the number of the orders. This is one half of a theorem of S. Montenegro,
*Pseudo real closed fields, pseudo p-adically closed fields and NTP₂*, Ann. Pure Appl. Logic 168
(2017), arXiv:1411.7654, Theorem 4.22.

The orders of `K` are definable: `x ≥ 0` for the order `P` if and only if `x d` is a square for one
of finitely many elements `d`. In the row of the order `P` we take the formulas `2 j ≤ x ≤ 2 j + 1`.
Two of them have no common solution, and a choice of one formula in each row has a common solution
by the approximation theorem (`P0048.exists_forall_mem_cone`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field TauCeti

universe u

namespace P0048

/-- There is a formula `φ(x; z, d)` in the language of rings that says: `(x - z) dᵢ` is a square for
some `i` in the set `I`, and `(z + 1 - x) dᵢ` is a square for some `i` in `I`. -/
theorem exists_intervalFormula {r : ℕ} (I : Finset (Fin r)) :
    ∃ φ : Language.ring.Formula (Fin 1 ⊕ Fin (r + 1)), ∀ (R : Type u) [Field R] [CompatibleRing R]
      (x : Fin 1 → R) (y : Fin (r + 1) → R), φ.Realize (Sum.elim x y) ↔
        (∃ i ∈ I, IsSquare ((x 0 - y 0) * y i.succ)) ∧
          ∃ i ∈ I, IsSquare ((y 0 + 1 - x 0) * y i.succ) := by
  let B := MvPolynomial ((Fin 1 ⊕ Fin (r + 1)) ⊕ Fin 2) ℤ
  let x : B := .X (.inl (.inl 0))
  let y (k : Fin (r + 1)) : B := .X (.inl (.inr k))
  let w (k : Fin 2) : B := .X (.inr k)
  let p (k : Fin 2) : B := ∏ i ∈ I, (![x - y 0, y 0 + 1 - x] k * y i.succ - w k * w k)
  refine ⟨(Formula.iInf fun k => aevalEqZero (p k)).iExs (Fin 2), fun R _ _ x' y' => ?_⟩
  have key (w' : Fin 2 → R) : (Formula.iInf fun k => aevalEqZero (p k)).Realize
      (Sum.elim (Sum.elim x' y') w') ↔
        (∃ i ∈ I, (x' 0 - y' 0) * y' i.succ = w' 0 * w' 0) ∧
          ∃ i ∈ I, (y' 0 + 1 - x' 0) * y' i.succ = w' 1 * w' 1 := by
    rw [Formula.realize_iInf, Fin.forall_fin_two]
    simp only [realize_aevalEqZero, p, map_prod, Finset.prod_eq_zero_iff]
    simp [x, y, w, sub_eq_zero]
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨w', hw⟩
    obtain ⟨⟨i, hi, h₁⟩, j, hj, h₂⟩ := (key w').1 hw
    exact ⟨⟨i, hi, _, h₁⟩, j, hj, _, h₂⟩
  · rintro ⟨⟨i, hi, a, h₁⟩, j, hj, b, h₂⟩
    exact ⟨![a, b], (key _).2 ⟨⟨i, hi, h₁⟩, j, hj, h₂⟩⟩

/-- **An inp-pattern with one row for each order.** Let `K` be a pseudo real closed field of
characteristic zero with finitely many square classes, and let `g i` be different orders of `K`.
Then the theory of `K` has an inp-pattern in one variable whose rows have the same indices `i`. -/
theorem hasInpPattern_of_isSquareClasses {K : Type u} [Field K] [CharZero K] [CompatibleRing K]
    (hK : IsPRC K) {r : ℕ} {d : Fin r → K} (hd : IsSquareClasses d) {ι : Type*}
    (g : ι ↪ OrderingSpace K) : (Language.ring.completeTheory K).HasInpPattern (Fin 1) ι := by
  classical
  have := hd.finite_orderingSpace
  choose φ hφ using fun P : OrderingSpace K =>
    exists_intervalFormula.{u} (Finset.univ.filter fun i : Fin r => d i ∈ P.cone)
  let c (_ : OrderingSpace K) (j : ℕ) : Fin (r + 1) → K := Fin.cons (2 * j) d
  have key (P : OrderingSpace K) (j : ℕ) (x : Fin 1 → K) :
      (φ P).Realize (Sum.elim x (c P j)) ↔
        x 0 - 2 * j ∈ P.cone ∧ 2 * j + 1 - x 0 ∈ P.cone := by
    rw [hφ P K x (c P j), hd.mem_cone_iff, hd.mem_cone_iff]
    simp [c]
  have hpattern : IsInpPattern φ (fun _ => 2) c := by
    refine ⟨fun P J hJ => ?_, fun f s => ?_⟩
    · rintro ⟨x, hx⟩
      obtain ⟨j, j', hne, rfl⟩ := Finset.card_eq_two.1 hJ
      have h₁ := (key P j x).1 (hx j (by simp))
      have h₂ := (key P j' x).1 (hx j' (by simp))
      let := P.linearOrder
      have := P.isStrictOrderedRing_linearOrder
      rw [← P.linearOrder_nonneg_iff, ← P.linearOrder_nonneg_iff] at h₁ h₂
      rcases lt_or_gt_of_ne hne with h | h
      · have h₃ : (j : K) + 1 ≤ j' := by exact_mod_cast h
        linarith [h₁.2, h₂.1]
      · have h₃ : (j' : K) + 1 ≤ j := by exact_mod_cast h
        linarith [h₁.1, h₂.2]
    · obtain ⟨x, hx⟩ := exists_forall_mem_cone hK fun P => 2 * f P
      refine ⟨fun _ => x, fun P _ => (key P _ _).2 ?_⟩
      have := hx P
      push_cast at this
      exact this
  exact (hpattern.comp g).hasInpPattern

end P0048
