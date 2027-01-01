module

public import Formalized.Common.VCMinimal

/-!
# P0077: reducts, and two equivalence relations with marked elements

This file has the definitions for the question and for the example that answers it.

* `P0077.IsReduct`: a theory is the reduct of a theory in a larger language. For complete theories
  this means that some model of the first theory can be expanded to a model of the second one
  (`P0077.isReduct_iff_exists`). For example, if a structure is an expansion of another one, then
  the theory of the second structure is the reduct of the theory of the first
  (`P0077.isReduct_completeTheory`).
* `P0077.lang`: the language of the example. It has two binary relation symbols `E₁` and `E₂` and
  unary relation symbols `P₀, P₁, …`.
* `P0077.Point`: the structure of the example. It consists of the quadruples `(i, a, r, u)` of
  natural numbers with `a ≤ i`. Two elements are `E₁`-equivalent if they have the same `i`, and
  `E₂`-equivalent if they have the same `i`, `a` and `r`. The predicate `Pᵢ` holds for the
  quadruples `(i, a, r, u)` with `u ≤ a`. So it marks exactly `a + 1` elements of the `E₂`-class of
  `(i, a, r, u)`.
* `P0077.theory`: the theory of this structure.
* `P0077.IsMarked`: the properties of the models of this theory from which one sees that the theory
  is not a reduct of a VC-minimal theory.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v u' v' w

namespace P0077

/-! ### Reducts of theories -/

section IsReduct

variable {L : Language.{u, v}} {T : L.Theory} {L' : Language.{u', v'}} {ι : L →ᴸ L'}
  {T' : L'.Theory}

/-- The theory `T` in the language `L` is the *reduct* of the theory `T'` in the language `L'`: a
sentence of `L` follows from `T` if and only if it follows from `T'`. Here `ι` is a map from the
symbols of `L` to the symbols of `L'`, for example the inclusion if `L'` contains `L`. -/
def IsReduct {L : Language.{u, v}} (T : L.Theory) {L' : Language.{u', v'}} (ι : L →ᴸ L')
    (T' : L'.Theory) : Prop :=
  ∀ σ : L.Sentence, T ⊨ᵇ σ ↔ T' ⊨ᵇ ι.onSentence σ

/-- If a satisfiable theory is the reduct of the theory `T'`, then `T'` is satisfiable. -/
theorem IsReduct.isSatisfiable (h : IsReduct T ι T') (hT : T.IsSatisfiable) :
    T'.IsSatisfiable := by
  by_contra hT'
  obtain ⟨M⟩ := hT
  have h₁ : T' ⊨ᵇ ι.onSentence ⊥ := fun N _ _ => (hT' ⟨N⟩).elim
  exact ((h ⊥).2 h₁).realize_sentence M

/-- If `T` is the reduct of `T'`, then every model of `T'` is a model of `T`. -/
theorem IsReduct.model (h : IsReduct T ι T') (M : Type w) [Nonempty M] [L.Structure M]
    [L'.Structure M] [ι.IsExpansionOn M] [M ⊨ T'] : M ⊨ T :=
  (Theory.model_iff _).2 fun σ hσ =>
    (ι.realize_onSentence M σ).1 (((h σ).1 (Theory.models_sentence_of_mem hσ)).realize_sentence M)

/-- Let `T` and `T'` be complete theories. If some structure is a model of both of them, then `T` is
the reduct of `T'`. -/
theorem isReduct_of_model (hT : T.IsComplete) (hT' : T'.IsComplete) (M : Type w) [Nonempty M]
    [L.Structure M] [L'.Structure M] [ι.IsExpansionOn M] [M ⊨ T] [M ⊨ T'] : IsReduct T ι T' :=
  fun σ => (hT.realize_sentence_iff σ M).symm.trans
    ((ι.realize_onSentence M σ).symm.trans (hT'.realize_sentence_iff (ι.onSentence σ) M))

/-- A complete theory `T` is the reduct of a complete theory `T'` if and only if some model of `T`
can be expanded to a model of `T'`. -/
theorem isReduct_iff_exists (hT : T.IsComplete) (hT' : T'.IsComplete) :
    IsReduct T ι T' ↔ ∃ (M : Type (max u' v')) (_ : Nonempty M) (_ : L.Structure M)
      (_ : L'.Structure M), ι.IsExpansionOn M ∧ M ⊨ T ∧ M ⊨ T' := by
  constructor
  · intro h
    obtain ⟨M⟩ := hT'.1
    let := ι.reduct M
    exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, h.model M, inferInstance⟩
  · rintro ⟨M, _, _, _, _, _, _⟩
    exact isReduct_of_model hT hT' M

/-- Let `M` be a structure for the language `L'`, and hence also for the language `L`. Then the
complete theory of `M` in the language `L` is the reduct of its complete theory in the language
`L'`. -/
theorem isReduct_completeTheory (ι : L →ᴸ L') (M : Type w) [Nonempty M] [L.Structure M]
    [L'.Structure M] [ι.IsExpansionOn M] : IsReduct (L.completeTheory M) ι (L'.completeTheory M) :=
  isReduct_of_model (completeTheory.isComplete L M) (completeTheory.isComplete L' M) M

end IsReduct

/-! ### The example -/

/-- The relation symbols of the language `P0077.lang`. -/
inductive Rel : ℕ → Type
  /-- The symbol for the coarser equivalence relation `E₁`. -/
  | eqv₁ : Rel 2
  /-- The symbol for the finer equivalence relation `E₂`. -/
  | eqv₂ : Rel 2
  /-- The symbols for the predicates `Pᵢ`. -/
  | mark (i : ℕ) : Rel 1

/-- The language with two binary relation symbols and the unary relation symbols `P₀, P₁, …`. -/
def lang : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

section Interpretation

variable (N : Type*) [lang.Structure N]

/-- The relation `E₁` in a structure for the language `P0077.lang`. -/
def E₁ (x y : N) : Prop := Language.Structure.RelMap (L := lang) Rel.eqv₁ ![x, y]

/-- The relation `E₂` in a structure for the language `P0077.lang`. -/
def E₂ (x y : N) : Prop := Language.Structure.RelMap (L := lang) Rel.eqv₂ ![x, y]

/-- The set `Pᵢ` in a structure for the language `P0077.lang`. -/
def P (i : ℕ) : Set N := {x | Language.Structure.RelMap (L := lang) (Rel.mark i) ![x]}

/-- The properties of the theory `P0077.theory` that are used to show that it is not a reduct of a
VC-minimal theory. -/
structure IsMarked : Prop where
  /-- `E₁` is an equivalence relation. -/
  equivalence₁ : Equivalence (E₁ N)
  /-- `E₂` is an equivalence relation. -/
  equivalence₂ : Equivalence (E₂ N)
  /-- `E₂` is finer than `E₁`. -/
  le : ∀ ⦃x y⦄, E₂ N x y → E₁ N x y
  /-- The set `Pᵢ` is contained in a single `E₁`-class. -/
  eqv_of_mem : ∀ ⦃i x y⦄, x ∈ P N i → y ∈ P N i → E₁ N x y
  /-- The classes that contain the sets `Pᵢ` and `Pⱼ` are different for `i ≠ j`. -/
  eq_of_eqv : ∀ ⦃i j x y⦄, x ∈ P N i → y ∈ P N j → E₁ N x y → i = j
  /-- For `a ≤ i` there are infinitely many `E₂`-classes with exactly `a + 1` elements of `Pᵢ`: for
  every `n` there are elements `x₁, …, xₙ` of `Pᵢ` in different classes of this kind. -/
  exists_classes : ∀ ⦃i a⦄, a ≤ i → ∀ n : ℕ, ∃ x : Fin n → N,
    (∀ k l, E₂ N (x k) (x l) → k = l) ∧
      ∀ k, x k ∈ P N i ∧ {y | y ∈ P N i ∧ E₂ N (x k) y}.ncard = a + 1

end Interpretation

/-- The quadruples `(i, a, r, u)` of natural numbers with `a ≤ i`. -/
@[ext]
structure Point where
  /-- The number of the `E₁`-class. -/
  i : ℕ
  /-- One less than the number of marked elements in the `E₂`-class. -/
  a : ℕ
  /-- The number of the `E₂`-class among those with the same `i` and `a`. -/
  r : ℕ
  /-- The number of the element in its `E₂`-class. -/
  u : ℕ
  a_le : a ≤ i

/-- Two quadruples are `E₁`-equivalent if they have the same first component, and `E₂`-equivalent if
they have the same first three components. The set `Pᵢ` consists of the quadruples `(i, a, r, u)`
with `u ≤ a`. -/
instance : lang.Structure Point where
  funMap := fun f => f.elim
  RelMap := fun {_} R => match R with
    | .eqv₁ => fun v => (v 0).i = (v 1).i
    | .eqv₂ => fun v => (v 0).i = (v 1).i ∧ (v 0).a = (v 1).a ∧ (v 0).r = (v 1).r
    | .mark i => fun v => (v 0).i = i ∧ (v 0).u ≤ (v 0).a

instance : Nonempty Point := ⟨⟨0, 0, 0, 0, le_rfl⟩⟩

@[simp]
theorem e₁_iff {x y : Point} : E₁ Point x y ↔ x.i = y.i := Iff.rfl

@[simp]
theorem e₂_iff {x y : Point} : E₂ Point x y ↔ x.i = y.i ∧ x.a = y.a ∧ x.r = y.r := Iff.rfl

@[simp]
theorem mem_P {i : ℕ} {x : Point} : x ∈ P Point i ↔ x.i = i ∧ x.u ≤ x.a := Iff.rfl

/-- The theory of the structure `P0077.Point`. -/
def theory : lang.Theory := lang.completeTheory Point

instance : Point ⊨ theory := Language.model_completeTheory

theorem isComplete_theory : theory.IsComplete := Language.completeTheory.isComplete lang Point

end P0077
