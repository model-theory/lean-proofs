/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Formalized.Vendor.TauCeti.ModelTheory.Algebra.OrderedGroup.Language
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.ModelTheory.Order
public import TauCeti.ModelTheory.Semantics

/-!
# The theory of ordered abelian groups

Copied from TauCeti (<https://github.com/TauCetiProject/TauCeti>, Apache-2.0), commit `97a439ed`,
file `TauCeti/ModelTheory/Algebra/OrderedGroup/Theory.lean`. The version `v4.37.0` of TauCeti, which
is used here, does not have this file yet. Only the part on the theory of ordered abelian groups was
copied; the theories of divisible ordered abelian groups and of `ℤ`-groups were left out, together
with the imports that they need.

`FirstOrder.Language.Theory.orderedAbelianGroup` consists of the group axioms
`FirstOrder.Language.Theory.group` along `LHom.sumInl`, the axioms `Language.linearOrderTheory` of a
linear order, commutativity (`TauCeti.OrderedGroup.mulCommSentence`) and the compatibility
`x ≤ y → x * z ≤ y * z` of the order with multiplication
(`TauCeti.OrderedGroup.mulRightMonoSentence`).

An ordered abelian group, a `CommGroup` with a `LinearOrder` satisfying `IsOrderedMonoid`, is a
model of this theory through `TauCeti.orderedGroupStructure`
(`TauCeti.OrderedGroup.model_orderedAbelianGroup`). Conversely, a model of the theory carries a
commutative group (`TauCeti.OrderedGroup.commGroupOfModel`) and a linear order
(`TauCeti.OrderedGroup.linearOrderOfModel`) read off its symbols, which form an ordered abelian
group (`TauCeti.OrderedGroup.isOrderedMonoid_of_orderedAbelianGroup`) whose `orderedGroupStructure`
is the structure it started with
(`TauCeti.OrderedGroup.orderedGroupStructure_of_orderedAbelianGroup`).
-/

public section

namespace TauCeti

namespace OrderedGroup

open FirstOrder FirstOrder.Language BoundedFormula

/-- The sentence `∀ x y, x * y = y * x` of the language of ordered groups. -/
def mulCommSentence : orderedGroup.Sentence :=
  LHom.sumInl.onSentence (∀' ∀' ((&0 * &1 : Language.group.Term _) =' (&1 * &0)))

/-- The sentence `∀ x y z, x ≤ y → x * z ≤ y * z` of the language of ordered groups. -/
def mulRightMonoSentence : orderedGroup.Sentence :=
  ∀' ∀' ∀' ((&0 : orderedGroup.Term _).le &1 ⟹
    (LHom.sumInl.onTerm (&0 * &2 : Language.group.Term _)).le (LHom.sumInl.onTerm (&1 * &2)))

end OrderedGroup

end TauCeti

namespace FirstOrder.Language.Theory

open TauCeti TauCeti.OrderedGroup

/-- The theory of ordered abelian groups, written multiplicatively: the group axioms, the axioms of
a linear order, commutativity, and `x ≤ y → x * z ≤ y * z`. -/
def orderedAbelianGroup : orderedGroup.Theory :=
  LHom.sumInl.onTheory Theory.group ∪ orderedGroup.linearOrderTheory ∪
    {mulCommSentence, mulRightMonoSentence}

/-- The axioms of the theory of ordered abelian groups. -/
theorem orderedAbelianGroup_def :
    orderedAbelianGroup = LHom.sumInl.onTheory Theory.group ∪ orderedGroup.linearOrderTheory ∪
      {mulCommSentence, mulRightMonoSentence} :=
  (rfl)

/-- The group axioms, along `LHom.sumInl`, are axioms of the theory of ordered abelian groups. -/
theorem onTheory_group_subset_orderedAbelianGroup :
    LHom.sumInl.onTheory Theory.group ⊆ orderedAbelianGroup := by
  rw [orderedAbelianGroup_def]
  exact Set.subset_union_left.trans Set.subset_union_left

/-- The axioms of a linear order are axioms of the theory of ordered abelian groups. -/
theorem linearOrderTheory_subset_orderedAbelianGroup :
    orderedGroup.linearOrderTheory ⊆ orderedAbelianGroup := by
  rw [orderedAbelianGroup_def]
  exact Set.subset_union_right.trans Set.subset_union_left

/-- Commutativity is an axiom of the theory of ordered abelian groups. -/
theorem mulCommSentence_mem_orderedAbelianGroup : mulCommSentence ∈ orderedAbelianGroup := by
  simp [orderedAbelianGroup_def]

/-- The compatibility `x ≤ y → x * z ≤ y * z` is an axiom of the theory of ordered abelian
groups. -/
theorem mulRightMonoSentence_mem_orderedAbelianGroup :
    mulRightMonoSentence ∈ orderedAbelianGroup := by
  simp [orderedAbelianGroup_def]

end FirstOrder.Language.Theory

namespace TauCeti

namespace OrderedGroup

open FirstOrder FirstOrder.Language BoundedFormula Structure

section Realize

attribute [local instance] Group.structureOfGroup orderedGroupStructure

/-- The sentence `mulCommSentence` holds exactly when multiplication is commutative. -/
@[simp]
theorem realize_mulCommSentence {Γ : Type*} [One Γ] [Inv Γ] [Mul Γ] [LE Γ] :
    Γ ⊨ mulCommSentence ↔ ∀ x y : Γ, x * y = y * x := by
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  rw [mulCommSentence, LHom.realize_onSentence]
  simp [Sentence.Realize, Formula.Realize, Fin.snoc]

/-- The sentence `mulRightMonoSentence` holds exactly when multiplication on the right is
monotone. -/
@[simp]
theorem realize_mulRightMonoSentence {Γ : Type*} [One Γ] [Inv Γ] [Mul Γ] [LE Γ] :
    Γ ⊨ mulRightMonoSentence ↔ ∀ x y z : Γ, x ≤ y → x * z ≤ y * z := by
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  simp [mulRightMonoSentence, LHom.realize_onTerm, Sentence.Realize, Formula.Realize, Fin.snoc,
    Term.realize_le]

end Realize

section Models

attribute [local instance] Group.structureOfGroup orderedGroupStructure

/-- An ordered abelian group is a model of the theory of ordered abelian groups. -/
instance model_orderedAbelianGroup (Γ : Type*) [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] : Γ ⊨ Theory.orderedAbelianGroup := by
  have := orderedGroupStructure_isExpansionOn (Γ := Γ)
  simp only [Theory.orderedAbelianGroup_def, Theory.model_union_iff, Theory.model_insert_iff,
    Theory.model_singleton_iff, LHom.onTheory_model, realize_mulCommSentence,
    realize_mulRightMonoSentence]
  exact ⟨⟨Group.model_group Γ, model_linearOrder⟩, mul_comm,
    fun _ _ z h => mul_le_mul_left h z⟩

end Models

section OfModel

variable (Γ : Type*) [orderedGroup.Structure Γ]

/-- A model of the theory of ordered abelian groups is a model of the theory of linear orders. -/
instance [h : Γ ⊨ Theory.orderedAbelianGroup] : Γ ⊨ orderedGroup.linearOrderTheory :=
  h.mono Theory.linearOrderTheory_subset_orderedAbelianGroup

/-- The linear order carried by a model of the theory of linear orders: `x ≤ y` is the
interpretation of the symbol `≤`. -/
@[instance_reducible] noncomputable def linearOrderOfModel [Γ ⊨ orderedGroup.linearOrderTheory] :
    LinearOrder Γ :=
  letI := Classical.decRel fun x y : Γ => RelMap (leSymb : orderedGroup.Relations 2) ![x, y]
  Language.linearOrderOfModels orderedGroup Γ

/-- The order `linearOrderOfModel` is the interpretation of the symbol `≤`. -/
theorem linearOrderOfModel_le [Γ ⊨ orderedGroup.linearOrderTheory] (x y : Γ) :
    letI := linearOrderOfModel Γ
    x ≤ y ↔ RelMap (leSymb : orderedGroup.Relations 2) ![x, y] :=
  Iff.rfl

variable [Γ ⊨ Theory.orderedAbelianGroup]

/-- The group-language reduct of a model of the theory of ordered abelian groups is a model of the
theory of groups. -/
private theorem model_group_reduct :
    @Theory.Model _ Γ ((LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ) Theory.group :=
  (@LHom.onTheory_model _ _ Γ ((LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ) _
    LHom.sumInl _ Theory.group).1
      (Theory.Model.mono ‹_› Theory.onTheory_group_subset_orderedAbelianGroup)

/-- An axiom of the theory of ordered abelian groups holds when it is read through the group
carried by the group-language reduct of a model and through `linearOrderOfModel`. -/
private theorem realize_groupOfModel {φ : orderedGroup.Sentence}
    (hφ : φ ∈ Theory.orderedAbelianGroup) :
    letI : Language.group.Structure Γ := (LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ
    letI : Γ ⊨ Theory.group := model_group_reduct Γ
    letI := Group.groupOfModel Γ
    letI := linearOrderOfModel Γ
    @Sentence.Realize orderedGroup Γ (orderedGroupStructure Γ) φ := by
  let : Language.group.Structure Γ := (LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ
  let : Γ ⊨ Theory.group := model_group_reduct Γ
  let := Group.groupOfModel Γ
  let := linearOrderOfModel Γ
  -- `LHom.reduct` interprets each group symbol as its image under `LHom.sumInl`, by definition,
  -- so the characterizations of `Group.groupOfModel` read the symbols of the model.
  rw [orderedGroupStructure_eq (Group.groupOfModel_one Γ) (Group.groupOfModel_inv Γ)
    (Group.groupOfModel_mul Γ) (linearOrderOfModel_le Γ)]
  exact Theory.realize_sentence_of_mem _ hφ

/-- The commutative group carried by a model of the theory of ordered abelian groups: its
operations are the interpretations of the group symbols. -/
@[instance_reducible] def commGroupOfModel : CommGroup Γ :=
  letI : Language.group.Structure Γ := (LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ
  letI : Γ ⊨ Theory.group := model_group_reduct Γ
  letI := Group.groupOfModel Γ
  letI := linearOrderOfModel Γ
  { Group.groupOfModel Γ with
    mul_comm := realize_mulCommSentence.1
      (realize_groupOfModel Γ Theory.mulCommSentence_mem_orderedAbelianGroup) }

-- In the following three lemmas, `LHom.reduct` interprets each group symbol as its image under
-- `LHom.sumInl` by definition, so the characterizations of `Group.groupOfModel` apply.

/-- The identity of `commGroupOfModel` is the interpretation of the identity symbol. -/
theorem commGroupOfModel_one :
    letI := commGroupOfModel Γ
    (1 : Γ) = funMap (L := orderedGroup) (Sum.inl Group.oneFunc) ![] :=
  @Group.groupOfModel_one Γ ((LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ)
    (model_group_reduct Γ)

/-- Inversion in `commGroupOfModel` is the interpretation of the inverse symbol. -/
theorem commGroupOfModel_inv (x : Γ) :
    letI := commGroupOfModel Γ
    x⁻¹ = funMap (L := orderedGroup) (Sum.inl Group.invFunc) ![x] :=
  @Group.groupOfModel_inv Γ ((LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ)
    (model_group_reduct Γ) x

/-- Multiplication in `commGroupOfModel` is the interpretation of the multiplication symbol. -/
theorem commGroupOfModel_mul (x y : Γ) :
    letI := commGroupOfModel Γ
    x * y = funMap (L := orderedGroup) (Sum.inl Group.mulFunc) ![x, y] :=
  @Group.groupOfModel_mul Γ ((LHom.sumInl : Language.group →ᴸ orderedGroup).reduct Γ)
    (model_group_reduct Γ) x y

/-- Interpreting the group and the order carried by a model of the theory of ordered abelian
groups through `orderedGroupStructure` recovers the structure of the model. -/
theorem orderedGroupStructure_of_orderedAbelianGroup :
    letI := commGroupOfModel Γ
    letI := linearOrderOfModel Γ
    orderedGroupStructure Γ = ‹_› := by
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  exact orderedGroupStructure_eq (commGroupOfModel_one Γ) (commGroupOfModel_inv Γ)
    (commGroupOfModel_mul Γ) (linearOrderOfModel_le Γ)

/-- The group and the order carried by a model of the theory of ordered abelian groups form an
ordered abelian group. -/
theorem isOrderedMonoid_of_orderedAbelianGroup :
    letI := commGroupOfModel Γ
    letI := linearOrderOfModel Γ
    IsOrderedMonoid Γ := by
  let := commGroupOfModel Γ
  let := linearOrderOfModel Γ
  have h : Γ ⊨ mulRightMonoSentence :=
    Theory.realize_sentence_of_mem Theory.orderedAbelianGroup
      Theory.mulRightMonoSentence_mem_orderedAbelianGroup
  rw [← orderedGroupStructure_of_orderedAbelianGroup Γ, realize_mulRightMonoSentence] at h
  exact { mul_le_mul_left := fun x y hxy z => h x y z hxy }

end OfModel

end OrderedGroup

end TauCeti
