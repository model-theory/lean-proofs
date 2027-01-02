module

public import Formalized.P0037

/-!
# Stable fields of finite generic weight

The three theorems of `P0037.Challenge` follow directly from the corresponding theorems in
`Formalized.P0037`. The definitions of genericity and weight are in `Formalized.P0037.Syndetic`,
`Formalized.P0037.Weight`, `Formalized.P0037.WeightTypes` and `Formalized.P0037`.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Cardinal

namespace P0037

variable {L : Language.{u, v}}

namespace Statement

variable {K : Type w} [Field K] [L.Structure K] {κ : Cardinal.{w}}
  [BigMonster L κ K] [RegularUncountable κ] [Infinite K]

/-- Conjecture 0.3 in a monster model, with the cardinal weight of the generic type. -/
theorem answer_weight [FirstOrder.Ring.CompatibleRing K] (φ : Language.ring →ᴸ L)
    [φ.IsExpansionOn K] (ht : (L.completeTheory K).IsStable)
    (hw : fieldWeight L κ K < ℵ₀) : IsSepClosed K :=
  _root_.P0037.answer_weight φ ht hw

variable {k : Type w'} [Field k] [L.Structure k] [FirstOrder.Ring.CompatibleRing k] [Infinite k]

/-- Conjecture 0.3 for any infinite stable field in an expansion of the language of rings. -/
theorem answer_small (φ : Language.ring →ᴸ L) [φ.IsExpansionOn k]
    (ht : (L.completeTheory k).IsStable) (hw : HasFiniteWeightGeneric φ k) :
    IsSepClosed k :=
  _root_.P0037.answer_small φ ht hw

/-- Theorem 1 for one-sorted expansions of fields of characteristic zero. -/
theorem answer_small_charZero [CharZero k] (φ : Language.ring →ᴸ L) [φ.IsExpansionOn k]
    (ht : (L.completeTheory k).IsStable) (hw : HasFiniteWeightGeneric φ k) :
    IsAlgClosed k :=
  _root_.P0037.answer_small_charZero φ ht hw

end Statement

end P0037
