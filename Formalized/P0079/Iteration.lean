module

public import Formalized.Common.Supersimple
public import Formalized.P0079.PresentationStep
import Formalized.P0079.PresentationNotSupersimple
import Formalized.P0079.PresentationSupersimple

/-!
# P0079: adding automorphisms again and again

Let `T = P0079.sympTheory` be the theory of all infinite symplectic spaces over the field with two
elements. Let `S₀ = T`, and let `Sₗ₊₁` be the theory of all models of `Sₗ` with a distinguished
automorphism (`P0079.iterTheory`). An automorphism of a model of `Sₗ` commutes with the `ℓ`
distinguished automorphisms of this model, so `Sₗ` is the theory of all models of `T` with `ℓ`
commuting automorphisms, in a language with `ℓ` function symbols for them.

This file defines theories `T₀ = T, T₁, T₂, …` (`P0079.iterCompanion`) and shows for all `ℓ`:

* `Tₗ` is the model companion of `Sₗ` (`P0079.isModelCompanion_iterCompanion`), and `Tₗ₊₁` is the
  model companion of the theory of all models of `Tₗ` with a distinguished automorphism
  (`P0079.isModelCompanion_iterCompanion_succ`). So one can start with `T` and repeat the two steps
  "add an automorphism" and "pass to the model companion" for ever.
* `Tₗ` is complete, model complete, not stable, and simple (`P0079.isComplete_iterCompanion`,
  `P0079.isModelComplete_iterCompanion`, `P0079.not_isStable_iterCompanion`,
  `P0079.isSimple_iterCompanion`).
* `Tₗ` is supersimple if and only if `ℓ = 0` (`P0079.isSupersimple_iterCompanion_iff`).

All of this is a special case of the results about the theory of infinite nondegenerate spaces with
an action of an arbitrary group `G` by isometries: the models of `Sₗ` are such spaces for the group
`G = ℤ × ⋯ × ℤ` with `ℓ` factors (`P0079.stage`).
-/

@[expose] public noncomputable section

namespace P0079

open FirstOrder Language Theory

/-- The language of symplectic spaces with `ℓ` automorphisms: `L₀` is the language of symplectic
spaces, and `Lₗ₊₁` has one more function symbol than `Lₗ`. -/
def iterLanguage : ℕ → Language.{0, 0}
  | 0 => sympLanguage
  | ℓ + 1 => (iterLanguage ℓ).withAut

/-- The theory of infinite symplectic spaces with `ℓ` commuting automorphisms: `S₀` is the theory of
infinite symplectic spaces, and `Sₗ₊₁` is the theory of all models of `Sₗ` with a distinguished
automorphism. -/
def iterTheory : ∀ ℓ, (iterLanguage ℓ).Theory
  | 0 => sympTheory
  | ℓ + 1 => (iterTheory ℓ).withAut

/-- A theory `S` is the theory of all infinite nondegenerate spaces with an action of a group `G` by
isometries, for a suitable group `G`. -/
structure Stage {L : Language.{0, 0}} (S : L.Theory) where
  /-- The group. -/
  G : Type
  [group : Group G]
  /-- The language and the axioms. -/
  presentation : Presentation G L
  T_eq : presentation.T = S

attribute [instance] Stage.group

/-- The models of `Sₗ` are the infinite nondegenerate spaces with an action of `ℤ × ⋯ × ℤ` by
isometries, with `ℓ` factors. -/
def stage : ∀ ℓ, Stage (iterTheory ℓ)
  | 0 => ⟨Unit, .base Unit, rfl⟩
  | ℓ + 1 => ⟨(stage ℓ).G × Multiplicative ℤ, (stage ℓ).presentation.step,
      congrArg Theory.withAut (stage ℓ).T_eq⟩

/-- The model companions `Tₗ` of the theories `Sₗ`. The theory `T₀` is the theory of infinite
symplectic spaces itself. -/
def iterCompanion : ∀ ℓ, (iterLanguage ℓ).Theory
  | 0 => sympTheory
  | ℓ + 1 => (stage (ℓ + 1)).presentation.companion

@[simp]
theorem iterCompanion_zero : iterCompanion 0 = sympTheory := rfl

/-- The theory of infinite symplectic spaces is model complete, so it is its own model companion. -/
theorem isModelCompanion_sympTheory : sympTheory.IsModelCompanion sympTheory :=
  ⟨isModelComplete_sympTheory, fun M => ⟨M, ⟨.refl _ _⟩⟩, fun M => ⟨M, ⟨.refl _ _⟩⟩⟩

/-- The theory of infinite symplectic spaces and the general model companion for the trivial group
have the same models. -/
theorem model_companion_base_iff {M : Type} [sympLanguage.Structure M] [Nonempty M] :
    M ⊨ (Presentation.base Unit).companion ↔ M ⊨ sympTheory :=
  (Presentation.base Unit).isModelCompanion_companion.model_iff isModelCompanion_sympTheory M

/-- **`Tₗ` is the model companion of `Sₗ`.** -/
theorem isModelCompanion_iterCompanion : ∀ ℓ, (iterCompanion ℓ).IsModelCompanion (iterTheory ℓ)
  | 0 => isModelCompanion_sympTheory
  | ℓ + 1 => (stage (ℓ + 1)).T_eq ▸ (stage (ℓ + 1)).presentation.isModelCompanion_companion

/-- **`Tₗ₊₁` is the model companion** of the theory of all models of `Tₗ` with a distinguished
automorphism. -/
theorem isModelCompanion_iterCompanion_succ :
    ∀ ℓ, (iterCompanion (ℓ + 1)).IsModelCompanion (iterCompanion ℓ).withAut
  | 0 => isModelCompanion_iterCompanion 1
  | ℓ + 1 => (stage (ℓ + 1)).presentation.isModelCompanion_step_companion

theorem isModelComplete_iterCompanion (ℓ : ℕ) : (iterCompanion ℓ).IsModelComplete :=
  (isModelCompanion_iterCompanion ℓ).isModelComplete

theorem isComplete_iterCompanion : ∀ ℓ, (iterCompanion ℓ).IsComplete
  | 0 => isComplete_sympTheory
  | ℓ + 1 => (stage (ℓ + 1)).presentation.isComplete_companion

theorem not_isStable_iterCompanion : ∀ ℓ, ¬ (iterCompanion ℓ).IsStable
  | 0 => not_isStable_sympTheory
  | ℓ + 1 => (stage (ℓ + 1)).presentation.not_isStable_companion

/-- The theory of infinite symplectic spaces is **supersimple**. -/
theorem isSupersimple_sympTheory : sympTheory.IsSupersimple :=
  ⟨fun m n φ ⟨M, i, i', hM, h⟩ => (Presentation.base Unit).isSimple_companion m n φ
      ⟨M, i, i', model_companion_base_iff.2 hM, h⟩,
    fun M _ _ hM =>
      have := model_companion_base_iff.2 hM
      (Presentation.base Unit).isSupersimple_companion.2 M⟩

/-- **All theories `Tₗ` are simple.** -/
theorem isSimple_iterCompanion : ∀ ℓ, (iterCompanion ℓ).IsSimple
  | 0 => isSupersimple_sympTheory.isSimple
  | ℓ + 1 => (stage (ℓ + 1)).presentation.isSimple_companion

/-- **The theory `Tₗ` is supersimple if and only if `ℓ = 0`.** -/
theorem isSupersimple_iterCompanion_iff : ∀ {ℓ}, (iterCompanion ℓ).IsSupersimple ↔ ℓ = 0
  | 0 => iff_of_true isSupersimple_sympTheory rfl
  | ℓ + 1 => iff_of_false
      ((stage (ℓ + 1)).presentation.not_isSupersimple_companion (χ := MonoidHom.snd _ _)
        (t := (1, .ofAdd 1)) rfl) ℓ.succ_ne_zero

end P0079
