module

public import Formalized.P0055.NotDfg

/-!
# P0055: nontrivial definable subgroups are not fsg groups

Let `U` be a model of the theory `P0055.theory` that is `κ`-saturated for an uncountable cardinal
`κ`, and let `P0055.group U` be its group. The main results of this file are the following.

* `P0055.not_isFsg`: no definable subgroup `H ≠ 1` of this group is an fsg group.
* `P0055.not_isFsg_quotient_bot`: the quotient of the group by the trivial subgroup is not an fsg
  group.

Both are true because of the definable order. They are special cases of
`P0055.not_isFsg_selfGroup` and `P0055.not_isFsg_quotient_bot_selfGroup`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0055

open Cardinal Set

attribute [local instance] commGroup linearOrder

variable {U : Type} [lang.Structure U] [U ⊨ theory] {κ : Cardinal.{0}}

variable (U) in
/-- The order is definable. -/
theorem definable_lt_self : (univ : Set U).Definable lang {x : Fin 2 → U | x 0 < x 1} := by
  refine Definable.mono (empty_definable_iff.2 ⟨ltF (.var 0) (.var 1), ?_⟩) (empty_subset _)
  ext x
  simp [ltM_iff]

/-- **No nontrivial definable subgroup is an fsg group.** -/
theorem not_isFsg (hκ : ℵ₀ < κ) (hU : lang.IsSaturated κ U) {H : Subgroup U}
    (hH : (group U).IsDefinable (H : Set U)) (hne : H ≠ ⊥) :
    ¬ ((group U).subgroup H hH).IsFsg κ :=
  have := isOrderedMonoid U
  not_isFsg_selfGroup (definable_lt_self U) hκ hU hH hne

/-- **The quotient of the whole group by the trivial subgroup is not an fsg group.** This quotient
is isomorphic to the group itself. -/
theorem not_isFsg_quotient_bot (hκ : ℵ₀ < κ) (hU : lang.IsSaturated κ U)
    (hH : (group U).IsDefinable ((⊥ : Subgroup U) : Set U)) :
    ¬ ((group U).quotient ⊥ hH).IsFsg κ :=
  have := isOrderedMonoid U
  have := nontrivial U
  not_isFsg_quotient_bot_selfGroup (definable_lt_self U) hκ hU hH

end P0055
