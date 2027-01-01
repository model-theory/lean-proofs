module

public import Formalized.P0055.Subgroups
public import Formalized.P0055.Transfer

/-!
# P0055: nontrivial definable subgroups are not dfg groups

Let `U` be a model of the theory `P0055.theory`. `P0055.group U` is the group of `U` as a definable
group: its underlying set is `U`. The main result of this file is `P0055.not_isDfg`: if `U` is
`κ`-saturated and `κ` is uncountable, then no definable subgroup `H ≠ 1` of this group is a dfg
group. By the lemma on three points, every such subgroup contains an element that turns around the
half of the circle. So this is a special case of `P0055.not_isDfg_selfGroup`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0055

open Cardinal Set

attribute [local instance] commGroup linearOrder

section

variable (U : Type) [lang.Structure U] [U ⊨ theory]

/-- The graph of the multiplication is definable without parameters. -/
theorem definable_mul_eq :
    (∅ : Set U).Definable lang {x : Fin 3 → U | x 0 * x 1 = x 2} := by
  refine empty_definable_iff.2 ⟨(mulT (.var 0) (.var 1)).equal (.var 2), ?_⟩
  ext x
  simp [mulM_eq]

/-- The group of a model of the theory, as a definable group: the underlying set is the whole model,
and every element represents itself. -/
def group : lang.InterpGroup U U := selfGroup ((definable_mul_eq U).mono (empty_subset _))

theorem isDefinableGroup_group : (group U).IsDefinableGroup := isDefinableGroup_selfGroup _

end

variable {U : Type} [lang.Structure U] [U ⊨ theory]

theorem isDefinable_group_iff {S : Set U} :
    (group U).IsDefinable S ↔ (univ : Set U).Definable₁ lang S :=
  isDefinable_selfGroup_iff

/-! ### Nontrivial definable subgroups are not dfg groups -/

variable {H : Subgroup U} (hH : (group U).IsDefinable (H : Set U))

/-- **No nontrivial definable subgroup is a dfg group.** -/
theorem not_isDfg {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (hU : lang.IsSaturated κ U) (hne : H ≠ ⊥) :
    ¬ ((group U).subgroup H hH).IsDfg κ := by
  have := isOrderedMonoid U
  have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).2 hne
  refine not_isDfg_selfGroup (A := {x | HalfM x}) (definable_mul_eq U) ?_
    (fun S hS hsub g hg hg1 => exists_turns hS hsub hg hg1) hκ ?_ hU hH inferInstance
  · refine empty_definable_iff.2 ⟨halfF (.var 0), ?_⟩
    ext x
    simp
  · rw [lift_uzero, lift_uzero]
    exact (mk_le_aleph0 (α := lang.Symbols)).trans_lt hκ

end P0055
