module

public import Formalized.Common.DefinablyAmenable
public import Formalized.P0055.CyclicStructure
public import Formalized.P0055.ExpansionModels

/-!
# P0055: expansions of the structure

Let `M` be the structure of the paper: the group `ℚ²` with a linear order that comes from the line
and with a cyclic order that comes from the circle (`Formalized.P0055.CyclicStructure`). This file
proves the second and the third part of Theorem 1.4 of the paper for the theories of all expansions
of `M`. An expansion is a structure on the same set for a language `L` with a language map
`φ : cycLang →ᴸ L` such that every symbol of `cycLang` has the same meaning as its image under `φ`
(`φ.IsExpansionOn V`).

* `P0055.expansion_without_dfg_fsg_subgroups`: let `κ` be an uncountable cardinal that is larger
  than `L`, and let `U` be a `κ`-saturated model of the theory of the expansion, for example a
  monster model. The symbol for the addition defines a commutative group on `U`. It is a definable
  group, it is not trivial and definably amenable, and no definable subgroup `H ≠ 1` is a dfg group
  or an fsg group. Here *definable* means definable in the language `L` with parameters from `U`.
  So there can be more definable subgroups than in `M`.
-/

@[expose] public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Language.Structure Set

namespace P0055

variable {L : Language.{u, v}} [L.Structure V] {κ : Cardinal.{w}} {U : Type w} [L.Structure U]
  [Nonempty U] [U ⊨ L.completeTheory V]

/-- Let `L` be a language with a structure on `ℚ²` in which the addition, the linear order and the
half of the circle are defined by given formulas. In every `κ`-saturated model `U` of its theory,
where `κ` is uncountable and larger than `L`, the formula for the addition defines a commutative
group. It is definably amenable, and no nontrivial definable subgroup is a dfg group or an fsg
group. -/
theorem Formulas.without_dfg_fsg_subgroups (F : Formulas L) (hκ : ℵ₀ < κ)
    (hL : lift.{w} L.card < lift.{max u v} κ) (hU : L.IsSaturated κ U) :
    ∃ (_ : CommGroup U) (hmul : (univ : Set U).Definable L {x : Fin 3 → U | x 0 * x 1 = x 2}),
      (∀ x y z : U, F.add.Realize ![x, y, z] ↔ x * y = z) ∧ Nontrivial U ∧
      (selfGroup hmul).IsDefinableGroup ∧ (selfGroup hmul).DefinablyAmenable ∧
      ∀ (H : Subgroup U) (hH : (selfGroup hmul).IsDefinable (H : Set U)), H ≠ ⊥ →
        ¬ ((selfGroup hmul).subgroup H hH).IsDfg κ ∧
          ¬ ((selfGroup hmul).subgroup H hH).IsFsg κ := by
  obtain ⟨_, _, _, _, hadd, hlt⟩ := F.exists_orderedGroup U
  have h₃ (x : Fin 3 → U) : x = ![x 0, x 1, x 2] := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  have hmul₀ : (∅ : Set U).Definable L {x : Fin 3 → U | x 0 * x 1 = x 2} :=
    empty_definable_iff.2 ⟨F.add, by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, h₃ x, hadd]
      rfl⟩
  have hlt₀ : (∅ : Set U).Definable L {x : Fin 2 → U | x 0 < x 1} :=
    empty_definable_iff.2 ⟨F.lt, by
      ext x
      have h₂ : x = ![x 0, x 1] := by
        funext i
        match i with
        | 0 => rfl
        | 1 => rfl
      rw [mem_ofPred_eq, mem_ofPred_eq, h₂, hlt]
      rfl⟩
  have hhalf : (∅ : Set U).Definable₁ L {x | F.half.Realize fun _ => x} :=
    empty_definable_iff.2 ⟨F.half, by
      ext x
      refine iff_of_eq (congrArg F.half.Realize (funext fun i => ?_))
      rw [Subsingleton.elim i 0]⟩
  refine ⟨inferInstance, hmul₀.mono (empty_subset _), hadd, inferInstance,
    isDefinableGroup_selfGroup _, (selfGroup _).definablyAmenable, fun H hH hne => ⟨?_, ?_⟩⟩
  · have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).2 hne
    exact not_isDfg_selfGroup hmul₀ hhalf
      (fun S hS hsub g hg hg1 => F.exists_turnsAround hadd hS hsub hg hg1) hκ hL hU hH inferInstance
  · exact not_isFsg_selfGroup (hlt₀.mono (empty_subset _)) hκ hU hH hne

/-- **The second and the third part of Theorem 1.4 for all expansions.** Let `L` be a language with
a structure on `ℚ²` that is an expansion of the structure `M` of the paper, along the language map
`φ`. Let `κ` be an uncountable cardinal that is larger than `L`, and let `U` be a `κ`-saturated
model of the theory of the expansion. Then the symbol for the addition defines a commutative group
on `U`, written multiplicatively here. It is definable, not trivial and definably amenable, and no
definable subgroup `H ≠ 1` is a dfg group or an fsg group. -/
theorem expansion_without_dfg_fsg_subgroups (φ : cycLang →ᴸ L) [φ.IsExpansionOn V] (hκ : ℵ₀ < κ)
    (hL : lift.{w} L.card < lift.{max u v} κ) (hU : L.IsSaturated κ U) :
    ∃ (_ : CommGroup U) (hmul : (univ : Set U).Definable L {x : Fin 3 → U | x 0 * x 1 = x 2}),
      (∀ x y : U, x * y = funMap (φ.onFunction (CycFunc.add : cycLang.Functions 2)) ![x, y]) ∧
      Nontrivial U ∧ (selfGroup hmul).IsDefinableGroup ∧ (selfGroup hmul).DefinablyAmenable ∧
      ∀ (H : Subgroup U) (hH : (selfGroup hmul).IsDefinable (H : Set U)), H ≠ ⊥ →
        ¬ ((selfGroup hmul).subgroup H hH).IsDfg κ ∧
          ¬ ((selfGroup hmul).subgroup H hH).IsFsg κ := by
  obtain ⟨χ, hχ⟩ := empty_definable_iff.1 isLineCircle_cycLang.definable_half
  let F : Formulas L :=
    { add := φ.onFormula ((addT (.var 0) (.var 1)).equal (.var 2))
      lt := φ.onFormula (ltC (.var 0) (.var 1))
      half := φ.onFormula χ
      realize_add := fun x => by simp [LHom.realize_onFormula, Formula.realize_equal]
      realize_lt := fun x => by simp [LHom.realize_onFormula]
      realize_half := fun x => by
        rw [LHom.realize_onFormula]
        exact (Set.ext_iff.1 hχ x).symm }
  obtain ⟨_, hmul, hadd, h⟩ := F.without_dfg_fsg_subgroups hκ hL hU
  refine ⟨inferInstance, hmul, fun x y => ((hadd x y _).1 ?_), h⟩
  let _ : cycLang.Structure U := φ.reduct U
  have := φ.isExpansionOn_reduct U
  refine (LHom.realize_onFormula φ _).2 ?_
  rw [Formula.realize_equal]
  exact Term.realize_functions_apply₂

end P0055
