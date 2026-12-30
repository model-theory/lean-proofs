module

public import Formalized.Common.SameType
public import Mathlib.ModelTheory.Bundled
public import TauCeti.ModelTheory.Saturation.Basic
import Formalized.Common.Monster.Construction

/-!
# Monster models

Let `κ` be a cardinal. An `L`-structure `𝕄` is a `κ`-monster model (`FirstOrder.Language.IsMonster`)
if it is `κ`-saturated and strongly `κ`-homogeneous: any two families with the same type, indexed by
a type with fewer than `κ` elements, are conjugate under an automorphism of `𝕄`.

* `FirstOrder.Language.exists_isMonster`: every nonempty structure has, for every `κ`, an elementary
  extension that is a `κ`-monster model.
* `FirstOrder.Language.Theory.IsSatisfiable.exists_isMonster`: every satisfiable theory has, for
  every `κ`, a model that is a `κ`-monster model.
* `FirstOrder.Language.Theory.exists_infinite_isMonster`: if the theory has an infinite model, then
  the monster model can be chosen infinite.

The definition makes sense for every cardinal `κ`. In applications `κ` is infinite and larger than
the number of formulas; the lemmas state such conditions as hypotheses where they are needed. Models
of a theory are nonempty by convention. The definition itself does not exclude the empty structure
of a language without constants, which satisfies it for trivial reasons.

This file contains the definition and the existence. The further files are:

* `Formalized.Common.Monster.Construction`: the proof of the existence;
* `Formalized.Common.Monster.Saturated`: realization of types in fewer than `κ` variables, and
  compactness for families of definable sets;
* `Formalized.Common.Monster.Types`: types over small sets and automorphisms, type-definable sets,
  invariant definable sets;
* `Formalized.Common.Monster.Closure`: definable and algebraic closure;
* `Formalized.Common.Monster.Neumann`: Neumann's lemma;
* `Formalized.Common.Monster.Size`: the number of elements of definable sets;
* `Formalized.Common.Monster.Constants`: constants for the elements of a small set.
-/

@[expose] public section

universe u v w w'

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- The `L`-structure `𝕄` is a **`κ`-monster model**: it is `κ`-saturated and strongly
`κ`-homogeneous. -/
structure IsMonster (L : Language.{u, v}) (κ : Cardinal.{w}) (𝕄 : Type w) [L.Structure 𝕄] :
    Prop where
  /-- Every complete type in one variable over fewer than `κ` parameters is realized. -/
  isSaturated : L.IsSaturated κ 𝕄
  /-- Two families that satisfy the same formulas and are indexed by a type with fewer than `κ`
  elements are conjugate under an automorphism. -/
  exists_equiv {ι : Type w} (a b : ι → 𝕄) (hι : #ι < κ)
    (hab : ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b) : ∃ σ : 𝕄 ≃[L] 𝕄, ∀ i, σ (a i) = b i

namespace IsMonster

variable {κ κ' : Cardinal.{w}} {𝕄 𝕄' : Type w} [L.Structure 𝕄] [L.Structure 𝕄']

theorem mono (h : L.IsMonster κ 𝕄) (hκ : κ' ≤ κ) : L.IsMonster κ' 𝕄 :=
  ⟨h.isSaturated.mono hκ, fun a b hι hab => h.exists_equiv a b (hι.trans_le hκ) hab⟩

theorem of_equiv (h : L.IsMonster κ 𝕄) (e : 𝕄 ≃[L] 𝕄') : L.IsMonster κ 𝕄' := by
  refine ⟨h.isSaturated.of_equiv e, fun a b hι hab => ?_⟩
  obtain ⟨σ, hσ⟩ := h.exists_equiv (e.symm ∘ a) (e.symm ∘ b) hι
    (((e.symm.sameType a).symm.trans hab).trans (e.symm.sameType b))
  refine ⟨(e.comp σ).comp e.symm, fun i => ?_⟩
  rw [Equiv.comp_apply, Equiv.comp_apply]
  exact (congrArg e (hσ i)).trans (e.apply_symm_apply (b i))

end IsMonster

/-! ### Existence -/

/-- **Existence of monster models.** Every nonempty `L`-structure `M` has, for every cardinal `κ`,
an elementary extension that is a `κ`-monster model. The universe `w'` is arbitrary, so the monster
model may lie in a larger universe than `L` and `M`. -/
theorem exists_isMonster (M : Type w) [L.Structure M] [Nonempty M] (κ : Cardinal.{max u v w w'}) :
    ∃ (𝕄 : Type (max u v w w')) (_ : L.Structure 𝕄), Nonempty (M ↪ₑ[L] 𝕄) ∧ L.IsMonster κ 𝕄 := by
  obtain ⟨𝕄, _, f, h, h'⟩ := exists_isSaturated_and_exists_equiv.{u, v, w, w'} (L := L) M κ
  exact ⟨𝕄, inferInstance, f, h, h'⟩

namespace Theory

variable {T : L.Theory}

/-- Every satisfiable theory has, for every cardinal `κ`, a model that is a `κ`-monster model. -/
theorem IsSatisfiable.exists_isMonster (hT : T.IsSatisfiable) (κ : Cardinal.{max u v w}) :
    ∃ 𝕄 : T.ModelType.{u, v, max u v w}, L.IsMonster κ 𝕄 := by
  obtain ⟨M⟩ := hT
  obtain ⟨𝕄, _, ⟨f⟩, h⟩ :=
    FirstOrder.Language.exists_isMonster.{u, v, max u v, w} (L := L) M κ
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  exact ⟨.of T 𝕄, h⟩

/-- Every theory with an infinite model `M` has, for every cardinal `κ`, an infinite model that is a
`κ`-monster model. -/
theorem exists_infinite_isMonster (M : T.ModelType.{u, v, w}) [Infinite M]
    (κ : Cardinal.{max u v w w'}) :
    ∃ 𝕄 : T.ModelType.{u, v, max u v w w'}, Infinite 𝕄 ∧ L.IsMonster κ 𝕄 := by
  obtain ⟨𝕄, _, ⟨f⟩, h⟩ := exists_isMonster.{u, v, w, w'} (L := L) M κ
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  exact ⟨.of T 𝕄, Infinite.of_injective f f.injective, h⟩

end Theory

end FirstOrder.Language
