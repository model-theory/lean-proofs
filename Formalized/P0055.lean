module

public import Formalized.Common.DefinableGroupFinite
public import Formalized.Common.DistalExample
public import Formalized.Common.DefinablyAmenable
public import Formalized.Common.Monster
public import Formalized.P0055.Cyclic
public import Formalized.P0055.Expansions
public import Formalized.P0055.NIP
public import Formalized.P0055.NotFsg

/-!
# P0055: a definably amenable NIP group without a dfg–fsg decomposition

Let `G` be a group that is definable in a monster model `U` of an NIP theory. The group `G` is
*definably amenable* if there is a finitely additive probability measure on the definable subsets of
`G` that is invariant under left translation. It is a *dfg group* if there are a global type `p` on
`G` and a small model `M₀` such that all left translates of `p` are definable over `M₀`. It is an
*fsg group* if there are such a type and a small model for which all left translates are finitely
satisfiable in `M₀`. The question is:

Suppose that `G` is definably amenable. Is there a definable normal subgroup `H` of `G` such that
`H` is a dfg group and `G/H` is an fsg group?

N. Yao and Z. Zhang state the conjecture that the answer is yes (*On definable f-generic groups and
minimal flows in p-adically closed fields*, arXiv:2310.20110, Conjecture 1.9). They credit it to
A. Pillay and N. Yao, who asked for a structure theorem of this kind in distal theories (*On minimal
flows, definably amenable groups, and o-minimality*, Adv. Math. 290 (2016), 483–502, Question 1.19).

The answer is no. The counterexample is the additive group of `ℚ²` with a linear order that comes
from the real line and with a subset that comes from one half of the circle. Let

`λ(r, s) = r + s √2` and `μ(r, s) = r √2 + s √3`,

and let `θ(v)` be the fractional part of `μ(v)`. It describes the position of the point `μ(v) + ℤ`
on the circle `ℝ/ℤ`. We consider the structure `(ℚ², +, <, A)`, where `v < w` means `λ(v) < λ(w)`,
and `A` is the set of all `v` with `θ(v) < 1/2`. The theory `T` of this structure is distal, in
particular it is NIP, and it has dp-rank `2`. Let `G` be the group of a monster model of `T`. It is
definably amenable, because it is abelian. No definable subgroup `H ≠ 0` of `G` is a dfg group,
because of the circle, and none is an fsg group, because of the order. So there is no subgroup `H`
as in the question. The case `H = 0` is excluded as well, because then `G/H` is `G`. All this
remains true for the group of a monster model of the theory of any expansion of the structure,
except that this theory need not be distal or NIP.

## The notions in Lean

* A monster model is a model `U` that is `κ`-saturated and strongly `κ`-homogeneous for a
  sufficiently big cardinal `κ`. This is the condition `L.IsMonster κ U`. *Small* means: with fewer
  than `κ` elements. The conventions for `κ` differ. So the conjecture is stated for each `κ`
  separately, as `P0055.Conjecture κ`, and it is proved that it is false for every uncountable `κ`.
  Yao and Zhang call a set small if it has fewer elements than `U`. This is the case where `U` is
  `κ`-saturated for `κ = |U|`. It is covered by `P0055.no_decomposition`, which needs only that `U`
  is `κ`-saturated and that `κ` is uncountable.
* *Definable* always means definable with parameters from `U`.
* A definable group is a group `Γ` with a definable set of tuples from `U` and a bijection of this
  set onto `Γ` such that the graph of the multiplication is definable. This is the structure
  `L.InterpGroup U Γ` with the condition `IsDefinableGroup`. Without this condition, several tuples
  can represent the same element of `Γ`, but this must be a definable relation between tuples. These
  are the groups that are definable in `U^eq`. They are needed because `G/H` is such a group.
* `D.subgroup H hH` and `D.quotient H hH` are the definable subgroup `H` and the quotient by `H`.
  Here `D` is the given definable group, and `hH` says that `H` is definable.
* `D.IsDfg κ`, `D.IsFsg κ` and `D.DefinablyAmenable` are the three notions that are explained above.
  A global type on a definable group is an ultrafilter on the Boolean algebra of its definable
  subsets.
* `T.IsNIP` means that no formula has the independence property in `T`.
* `T.IsDistal` means that `T` is distal (`Formalized.Common.Distal`), and `T.HasDpRank k` that it
  has dp-rank `k` (`Formalized.Common.IctPattern`).

The theory `T` of the counterexample is `P0055.theory`, and the group of a model `U` of `T` is
`P0055.group U`. Its elements are the elements of `U`. It is written multiplicatively, and the
trivial subgroup is `⊥`.

These definitions are tested in some files that are not needed for the answer.

* `Formalized.P0055.Source` states the conjecture a second time, in the terms of the paper of Yao
  and Zhang. There, a definable group is a definable subset of `Uⁿ` with a definable multiplication,
  and a global type is a complete type over `U`, that is, a set of formulas with parameters from
  `U`. The two statements are equivalent (`P0055.sourceConjecture_iff`).
* `Formalized.Common.DefinableGroupFinite` proves that every finite definable group is both a dfg
  group and an fsg group.
* `Formalized.Common.DefinableGroupInfinite` gives infinite dfg groups and infinite fsg groups.
* `Formalized.Common.DistalExample` proves that the theory of an infinite set without further
  structure is not distal. By `FirstOrder.Language.Theory.dpRankGE_one_iff`, a theory has dp-rank at
  least `1` if and only if it has an infinite model.

## Main results

* `P0055.not_conjecture`: the conjecture is false for every uncountable `κ`.
* `P0055.no_decomposition`: the counterexample. Here it is enough that `U` is `κ`-saturated.
* `P0055.not_isDfg`, `P0055.not_isFsg`: no nontrivial definable subgroup of the group is a dfg group
  or an fsg group.
* `P0055.cmp_formula`, `P0055.isNIP_theory`: the description of the definable sets, and the theory
  is NIP.
* `P0055.isDistal_and_hasDpRank_cycLang`: the theory of the structure `(ℚ², +, <, C)` of the paper,
  where `C` is the cyclic order of the circle, is distal and has dp-rank `2`. The same is true for
  the structure above (`P0055.isDistal_and_hasDpRank_theory`).
* `P0055.expansion_without_dfg_fsg_subgroups`: for the theory of every expansion of `(ℚ², +, <, C)`,
  the group of a saturated model is definably amenable, and no nontrivial definable subgroup is a
  dfg group or an fsg group.

## The proof

The proof is divided into the following files.

* `Formalized.P0055.Defs`: the structure on `ℚ²` and its theory.
* `Formalized.P0055.Circle`: the maps `λ`, `μ` and `θ`, and a lemma on three points on the circle.
* `Formalized.P0055.Cyclic`: the set `A` and the cyclic order of the circle are definable from each
  other.
* `Formalized.P0055.SignSets`, `Formalized.P0055.Comparison`, `Formalized.P0055.Elimination` and
  `Formalized.P0055.QE`: every formula defines a Boolean combination of linear inequalities between
  values of `λ` and of linear inequalities between values of `θ`.
* `Formalized.P0055.NIP`: the theory is NIP.
* `Formalized.P0055.Transfer`: the models of the theory are ordered abelian groups, and the lemma on
  three points holds for their definable subgroups.
* `Formalized.P0055.Subgroups`: the arguments that nontrivial definable subgroups are not dfg groups
  or fsg groups, for ordered abelian groups with a half circle in general.
  `Formalized.P0055.NotDfg` and `Formalized.P0055.NotFsg` apply them to the models of the theory.
* `Formalized.P0055.Definable`: the inequalities are definable. `Formalized.P0055.Distal`,
  `Formalized.P0055.DpRank` and `Formalized.P0055.CyclicStructure`: the theories are distal and have
  dp-rank `2`.
* `Formalized.P0055.ExpansionModels` and `Formalized.P0055.Expansions`: the theorem for all
  expansions.

It follows the paper *A definably amenable NIP group that is not an extension of an fsg group by a
dfg group*, with these differences.

* The counterexample has the set `A` in place of the cyclic order `C` of the paper. The set `A` is
  definable from `C` by the formula `x = 0 ∨ C(0, x, x + x)` (`P0055.half_iff_cyc`), and `C` is
  definable from `A` and the group (`P0055.definable_cyc`). So the two structures have the same
  definable sets. The arguments are the same.
* Quantifier elimination is proved for sets, not for formulas: the class of the Boolean combinations
  of inequalities is closed under projections. That the inequalities are themselves definable is
  only needed for distality, for the dp-rank and for the comparison of the two structures.
* The paper also proves that the trivial subgroup and `G` are the only definable subgroups of `G`.
  This is not formalized. The paper also says that there is no chain `0 = G₀ < G₁ < … < Gₙ = G` of
  definable subgroups such that each quotient `Gᵢ₊₁/Gᵢ` is a dfg group or an fsg group. This is
  clear from `P0055.not_isDfg` and `P0055.not_isFsg`, because `G₁` would be a nontrivial definable
  subgroup of one of the two kinds.
-/

@[expose] public section

namespace P0055

open Cardinal FirstOrder FirstOrder.Language

/-- **The conjecture** as Yao and Zhang state it, for monster models that are `κ`-saturated and
strongly `κ`-homogeneous. Let `T` be a complete NIP theory in a language with fewer than `κ`
symbols, let `U` be such a monster model of `T`, and let `Γ` be a definably amenable group that is
definable in `U`. Then `Γ` has a definable normal subgroup `H` such that `H` is a dfg group and the
quotient of `Γ` by `H` is an fsg group.

The language, the monster model and the group are in the lowest universe. This makes the negation of
the statement stronger. -/
def Conjecture (κ : Cardinal.{0}) : Prop :=
  ∀ (L : Language.{0, 0}) (T : L.Theory), L.card < κ → T.IsComplete → T.IsNIP →
    ∀ (U : Type) [L.Structure U] [Nonempty U] [U ⊨ T], L.IsMonster κ U →
      ∀ (Γ : Type) [Group Γ] (D : L.InterpGroup U Γ), D.IsDefinableGroup → D.DefinablyAmenable →
        ∃ (H : Subgroup Γ) (_ : H.Normal) (hH : D.IsDefinable (H : Set Γ)),
          (D.subgroup H hH).IsDfg κ ∧ (D.quotient H hH).IsFsg κ

/-- For every cardinal `κ`, the theory of `(ℚ², +, <, A)` has a model that is `κ`-saturated and
strongly `κ`-homogeneous. -/
theorem exists_isMonster (κ : Cardinal.{0}) :
    ∃ U : theory.ModelType.{0, 0, 0}, lang.IsMonster κ U :=
  isComplete_theory.1.exists_isMonster κ

section

attribute [local instance] commGroup

/-- **The counterexample.** Let `U` be a `κ`-saturated model of the theory of `(ℚ², +, <, A)`, where
`κ` is an uncountable cardinal. The group of `U` is an abelian definable group, and it is definably
amenable. But it has no definable subgroup `H` such that `H` is a dfg group and the quotient by `H`
is an fsg group. -/
theorem no_decomposition {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) {U : Type} [lang.Structure U]
    [U ⊨ theory] (hU : lang.IsSaturated κ U) :
    (group U).IsDefinableGroup ∧ (group U).DefinablyAmenable ∧
      ∀ (H : Subgroup U) (hH : (group U).IsDefinable (H : Set U)),
        ¬ (((group U).subgroup H hH).IsDfg κ ∧ ((group U).quotient H hH).IsFsg κ) := by
  refine ⟨isDefinableGroup_group U, (group U).definablyAmenable, ?_⟩
  rintro H hH ⟨h₁, h₂⟩
  by_cases hbot : H = ⊥
  · subst hbot
    exact not_isFsg_quotient_bot hκ hU hH h₂
  · exact not_isDfg hH hκ hU hbot h₁

/-- **The answer to the question.** The conjecture is false for every uncountable cardinal `κ`. -/
theorem not_conjecture {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) : ¬ Conjecture κ := by
  intro h
  obtain ⟨U, hU⟩ := exists_isMonster κ
  obtain ⟨hdef, ham, hno⟩ := no_decomposition hκ hU.isSaturated
  obtain ⟨H, _, hH, hdfg, hfsg⟩ := h lang theory ((mk_le_aleph0 (α := lang.Symbols)).trans_lt hκ)
    isComplete_theory isNIP_theory U hU U (group U) hdef ham
  exact hno H hH ⟨hdfg, hfsg⟩

end

end P0055
