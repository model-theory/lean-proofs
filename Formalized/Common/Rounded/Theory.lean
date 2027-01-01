module

public import Formalized.Common.ModelCompanion
public import Formalized.Common.Rounded.Formula

/-!
# The theory of rounded structures

Let `R` be a rounding (see `Formalized.Common.Rounded.Basic`) with a proper space of positions, for
example the rounding of a line or of a circle. The rounded structures are a universal class
(`Formalized.Common.Rounded.Structure`) with the local extension property
(`Formalized.Common.Rounded.Formula`), and so the general results in
`Formalized.Common.ModelCompanion` give a model completion of this class. This file defines this
theory, `R.theory`, and collects its properties. The structures may live in any universe.

* `Rounded.Rounding.isModelCompletionOf`: `R.theory` is a model completion of the class of rounded
  structures.
* `Rounded.Rounding.isComplete_theory`, `Rounded.Rounding.hasQuantifierElimination_theory`: it is
  complete and has quantifier elimination.
* `Rounded.Rounding.isRounded_of_model`, `Rounded.Rounding.IsRounded.exists_model`: its models are
  rounded structures, and every rounded structure embeds into a model.
* `Rounded.Rounding.exists_infinite_model`, `Rounded.Rounding.infinite_of_model`: it has infinite
  models, and all its models are infinite.
* `Rounded.Rounding.IsRounded.isExistentiallyClosed`, `Rounded.Rounding.model_theory_iff`: its
  models are exactly the rounded structures that are existentially closed in all larger ones.
-/

@[expose] public noncomputable section

universe w w'

namespace Rounded

open Cardinal FirstOrder Language

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]

namespace Rounding

variable (R : Rounding P G)

/-! ### The language is countable -/

include R in
/-- There are only countably many colours of every precision, because only finitely many of them
have a value in a given ball. -/
theorem countable_colour (k : ℕ) : Countable (G k) := by
  rw [← Set.countable_univ_iff]
  refine (Set.countable_iUnion fun n : ℕ => (R.finite_ball k n).countable).mono fun g _ => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge ‖R.val k g‖
  exact Set.mem_iUnion.2 ⟨n, hn⟩

/-- The language of a rounding is countable. -/
theorem card_lang_le : R.lang.card ≤ ℵ₀ :=
  have := R.countable_colour
  mk_le_aleph0

/-! ### The theory -/

/-- The universal theory of the rounded structures: the set of all universal sentences that are true
in all nonempty rounded structures. -/
def baseTheory : R.lang.Theory :=
  universalTheory fun (M : Type) [R.lang.Structure M] => R.IsRounded M

/-- **The theory of rounded structures**: the model completion of the class of all rounded
structures. -/
def theory : R.lang.Theory := R.baseTheory.ecAxioms

instance : R.baseTheory.IsUniversal := universalTheory.isUniversal _

/-- The theory of rounded structures extends their universal theory. -/
theorem baseTheory_subset_theory : R.baseTheory ⊆ R.theory := R.baseTheory.subset_ecAxioms

variable [ProperSpace P]

/-- The nonempty models of `R.baseTheory`, in any universe, are the nonempty rounded structures. -/
theorem model_baseTheory_iff {M : Type w} [R.lang.Structure M] [Nonempty M] :
    M ⊨ R.baseTheory ↔ R.IsRounded M :=
  R.model_universalTheory_iff

/-- The local extension property of the rounded structures as a property of their universal
theory. -/
theorem hasLocalExtensions_baseTheory : R.baseTheory.HasLocalExtensions :=
  R.localExtensionProperty_isRounded.hasLocalExtensions fun _ _ _ => R.model_baseTheory_iff

/-- **The theory of rounded structures is a model completion of the class of rounded structures**,
in every universe. -/
theorem isModelCompletionOf :
    R.theory.IsModelCompletionOf fun (M : Type w) [R.lang.Structure M] => R.IsRounded M :=
  R.hasLocalExtensions_baseTheory.isModelCompletionOf fun _ _ _ => R.model_baseTheory_iff

/-- **The theory of rounded structures has quantifier elimination.** -/
theorem hasQuantifierElimination_theory : Theory.HasQuantifierElimination.{w} R.theory :=
  R.hasLocalExtensions_baseTheory.hasQuantifierElimination

/-- **The theory of rounded structures is complete.** -/
theorem isComplete_theory : R.theory.IsComplete :=
  have ⟨_, h⟩ := R.exists_isRounded Unit
  R.isModelCompletionOf.{0}.isComplete_of_isEmpty ⟨Unit, _, inferInstance, h⟩

/-! ### The models -/

/-- Every nonempty model of the theory, in any universe, is a rounded structure. -/
theorem isRounded_of_model (M : Type w) [R.lang.Structure M] [Nonempty M] [M ⊨ R.theory] :
    R.IsRounded M :=
  R.isModelCompletionOf.of_model M

variable {R} in
/-- Every nonempty rounded structure `A` embeds into a model of the theory with at most `|A| + ℵ₀`
elements. -/
theorem IsRounded.exists_model_card_le {A : Type w} [R.lang.Structure A] [Nonempty A]
    (hA : R.IsRounded A) : ∃ (M : Type w) (_ : R.lang.Structure M) (_ : Nonempty M),
      M ⊨ R.theory ∧ Nonempty (A ↪[R.lang] M) ∧ #M ≤ max ℵ₀ #A := by
  obtain ⟨M, f, hM⟩ := R.isModelCompletionOf.exists_embedding_card_le A hA
  exact ⟨M, inferInstance, inferInstance, inferInstance, f, hM.trans <|
    max_le le_rfl ((lift_le_aleph0.2 R.card_lang_le).trans (le_max_left _ _))⟩

variable {R} in
/-- Every nonempty rounded structure embeds into a model of the theory. -/
theorem IsRounded.exists_model {A : Type w} [R.lang.Structure A] [Nonempty A]
    (hA : R.IsRounded A) : ∃ (M : Type w) (_ : R.lang.Structure M) (_ : Nonempty M),
      M ⊨ R.theory ∧ Nonempty (A ↪[R.lang] M) :=
  let ⟨M, h₁, h₂, h₃, h₄, _⟩ := hA.exists_model_card_le
  ⟨M, h₁, h₂, h₃, h₄⟩

/-- The theory of rounded structures has an infinite model. -/
theorem exists_infinite_model :
    ∃ (M : Type) (_ : R.lang.Structure M), Infinite M ∧ M ⊨ R.theory :=
  have ⟨_, h⟩ := R.exists_isRounded ℕ
  let ⟨M, _, _, hM, ⟨f⟩⟩ := h.exists_model
  ⟨M, _, .of_injective f f.injective, hM⟩

/-- All nonempty models of the theory, in any universe, are infinite. -/
theorem infinite_of_model (M : Type w) [R.lang.Structure M] [Nonempty M] [M ⊨ R.theory] :
    Infinite M :=
  have ⟨_, h⟩ := R.exists_isRounded ℕ
  R.isModelCompletionOf.{0}.infinite R.isComplete_theory ⟨ℕ, _, inferInstance, h⟩ M

variable {R} in
/-- Every model of the theory is existentially closed in every rounded structure that contains it.
The two structures may live in different universes. -/
theorem IsRounded.isExistentiallyClosed {M : Type w} {N : Type w'} [R.lang.Structure M]
    [R.lang.Structure N] [Nonempty M] [hM : M ⊨ R.theory] (hN : R.IsRounded N)
    (f : M ↪[R.lang] N) : f.IsExistentiallyClosed :=
  have : Nonempty N := .map f ‹_›
  have := R.model_baseTheory_iff.2 hN
  have : M ⊨ R.baseTheory.ecAxioms := hM
  R.hasLocalExtensions_baseTheory.isExistentiallyClosed f

/-- The nonempty models of the theory are exactly the existentially closed rounded structures. -/
theorem model_theory_iff {M : Type w} [R.lang.Structure M] [Nonempty M] :
    M ⊨ R.theory ↔ R.IsRounded M ∧ ∀ (N : Type w) [R.lang.Structure N], R.IsRounded N →
      ∀ f : M ↪[R.lang] N, f.IsExistentiallyClosed :=
  R.isModelCompletionOf.model_iff

end Rounding

end Rounded
