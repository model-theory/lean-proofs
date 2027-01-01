module

public import Formalized.Common.Forking
public import Formalized.P0048.ShiftContradiction
import Formalized.Common.NTP2
import Formalized.Common.NTP2Arrays
import Formalized.Common.NTP2OneVariable
import Formalized.P0048.Bounded
import Formalized.P0048.OrderFormula

/-!
# P0048: the theory of a bounded pseudo real closed field is NTP₂, the logical part

Let `K` be a bounded pseudo real closed field of characteristic zero. This file derives from an
algebraic statement (`P0048.HasShifts`) that the complete theory of `K` in the language of rings is
NTP₂ (`P0048.isNTP2_of_hasShifts`).

**The proof.** We add constants for the elements of `K` to the language. Suppose that the theory is
not NTP₂. Then some formula `φ(x; y)` with one variable `x` has the tree property of the second
kind. By `FirstOrder.Language.Theory.HasTreePropertyTwo.exists_shift` there are a model `U`, an
elementary submodel `N`, an automorphism `σ` of `N`, tuples `c j` in `N` for the integers `j`, an
element `a` of `U`, and a number `k` such that `σ (c j) = c (j + 1)`, the element `a` satisfies
`φ(x; c 0)`, and no element satisfies `k` of the formulas `φ(x; c j)`. Moreover, if the formula
`ψ(x; z)` does not have the independence property, then `ψ(a; e)` and `ψ(a; σ e)` have the same
truth value for all tuples `e` in `N`. The formula `x = z` and the formulas for the orders
(`P0048.exists_orderFormula`) do not have the independence property. So `P0048.false_of_shift` gives
a contradiction.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti

universe u

namespace P0048

/-- If a bounded pseudo real closed field `K` of characteristic zero satisfies the algebraic
statement `P0048.HasShifts`, then its theory is NTP₂. -/
theorem isNTP2_of_hasShifts {K : Type u} [Field K] [CharZero K] [CompatibleRing K] (hK : IsPRC K)
    (hb : IsBounded K) (hkey : HasShifts K) : (Language.ring.completeTheory K).IsNTP2 := by
  -- constants for the elements of `K`
  refine Theory.IsNTP2.completeTheory_of_isExpansionOn (lhomWithConstants Language.ring K) ?_
  by_contra hT
  obtain ⟨m, φ, hφ⟩ := Theory.exists_hasTreePropertyTwo_fin_one hT
  obtain ⟨U, _, _, _, N, σ, c, a, k, hσc, hφa, hk, hσ⟩ := hφ.exists_shift
  refine false_of_shift hK hb hkey hσc hφa hk ?_ fun P e => ?_
  · obtain ⟨ψ, hψ, hψ'⟩ := exists_equalityFormula (Language.ring[[K]].completeTheory K)
    exact ⟨ψ, hψ', hσ 1 ψ hψ⟩
  · obtain ⟨r, d, hd₁, hd₂⟩ := hb.exists_isSquare
    obtain ⟨ψ, hψ, hψ'⟩ := exists_orderFormula ⟨hd₁, hd₂⟩ P e
    exact ⟨ψ, hψ', hσ e ψ hψ⟩

end P0048
