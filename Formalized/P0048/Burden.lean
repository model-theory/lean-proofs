module

public import Formalized.Common.Burden
public import Formalized.P0048.Defs
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import TauCeti.Algebra.Order.Ring.Ordering.Space
import Formalized.P0048.Bounded
import Formalized.P0048.BurdenLower
import Formalized.P0048.BurdenUpper
import Formalized.P0048.KeyProposition
import Formalized.P0048.ShiftEmbeddings

/-!
# P0048: the burden of a bounded pseudo real closed field

Let `K` be a bounded pseudo real closed field of characteristic zero that has exactly `n ≥ 1`
orders. Then the formula `x = x` has burden `n` in the theory of `K` in the language of rings
(`P0048.isBurden_of_isBounded`). This is a theorem of S. Montenegro, *Pseudo real closed fields,
pseudo p-adically closed fields and NTP₂*, Ann. Pure Appl. Logic 168 (2017), 191–232
(https://arxiv.org/abs/1411.7654), Theorem 4.22.

The burden is the supremum of the numbers of rows of the inp-patterns in one variable
(`FirstOrder.Language.Theory.IsBurden`). The number `n` is finite, because a bounded field has only
finitely many classes of nonzero elements modulo squares. So there is no inp-pattern with infinitely
many rows in one variable. Theorem 4.22 also says that the theory is strong, that is, that there is
no such pattern in finitely many variables. This follows from the case of one variable by a theorem
of A. Chernikov (*Theories without the tree property of the second kind*, Ann. Pure Appl. Logic 165
(2014), 695–723, Theorem 2.5). This step is not formalized.

The lower bound is `P0048.hasInpPattern_of_isSquareClasses`: there is a pattern whose rows are
indexed by the orders. The upper bound is `P0048.not_hasInpPattern`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti

universe u

namespace P0048

/-- **Theorem (S. Montenegro).** Let `K` be a bounded pseudo real closed field of characteristic
zero that has at least one order. Then the burden of the theory of `K` in one variable is the number
of the orders of `K`. -/
theorem isBurden_of_isBounded {K : Type u} [Field K] [CharZero K] [CompatibleRing K] (hK : IsPRC K)
    (hb : IsBounded K) [Nonempty (OrderingSpace K)] :
    Finite (OrderingSpace K) ∧ (Language.ring.completeTheory K).IsBurden (Fin 1)
      (Nat.card (OrderingSpace K) : Cardinal.{0}) := by
  obtain ⟨r, d, hd₁, hd₂⟩ := hb.exists_isSquare
  have hd : IsSquareClasses d := ⟨hd₁, hd₂⟩
  have := hd.finite_orderingSpace
  refine ⟨this, Theory.isBurden_natCast (ι₀ := Fin (Nat.card (OrderingSpace K))) (by simp)
    (hasInpPattern_of_isSquareClasses hK hd (Finite.equivFin (OrderingSpace K)).symm.toEmbedding)
    fun ι hι => ?_⟩
  have : Finite ι := Cardinal.mk_lt_aleph0_iff.1 (hι ▸ Cardinal.natCast_lt_aleph0)
  refine not_hasInpPattern hK hb (fun hN hU σ _ ha hσ S k =>
    exists_algHom_shift_of_embeddings hK.hasHypersurfacePoints hb hN hU σ
      (fun E _ k => exists_shift_embeddings hb hN hU σ ha hσ E k) S k) ?_
  have hcard : Nat.card ι = Nat.card (OrderingSpace K) + 1 := by
    rw [Nat.card, hι, Cardinal.toNat_natCast]
  rw [hcard]
  exact Nat.lt_succ_self _

end P0048
