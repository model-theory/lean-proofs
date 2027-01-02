module

public import Formalized.P0025.Dichotomy.Translate
public import Mathlib.Basic.Finite.Sum

/-!
# P0025: true `∀E₁` sentences

A *fact* (`P0025.Fact`) is a bounded existential formula that is true in `ℕ` for all values of its
free variables. It is true in a model `M` of `PA⁻` if the same holds there (`P0025.Fact.Holds`).

* `P0025.Fact.ofImp`: if `φ` and `ψ` are bounded existential formulas and `φ` implies `ψ` in `ℕ`,
  then this implication is a fact, because the witnesses in `φ` can be quantified universally in
  front of it. `P0025.Fact.ofFalse` is the case in which `ψ` is false.
* `P0025.Fact.and`: the conjunction of two facts is a fact.
* `P0025.Fact.sentence`: a fact is expressed by one sentence of the theory `∀E₁(ℕ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

namespace P0025

open Question

/-- A bounded existential formula that is true in `ℕ` for all values of its free variables. -/
structure Fact where
  /-- The free variables. -/
  β : Type
  fin : Finite β
  /-- The formula. -/
  θ : Fml β
  sg : θ.sg true
  nat : ∀ v : β → ℕ, θ.Holds v

/-- The fact is true in the model `M`. -/
def Fact.Holds (A : Fact) (M : Type u) [PAMinus M] : Prop := ∀ v : A.β → M, A.θ.Holds v

/-! ### The matrix of a formula in prenex form -/

/-- A quantifier-free formula `θ` with the free variables `β`, which contain the variables `α`. -/
structure Matrix' (α : Type) where
  /-- The variables. -/
  β : Type
  /-- The old variables. -/
  e : α → β
  /-- The formula. -/
  θ : Fml β

/-- The matrix of a formula in prenex form, together with the bounds of the quantifiers. -/
def Ex.matrix : ∀ {α : Type}, Ex α → Matrix' α
  | α, .qf φ => ⟨α, id, φ⟩
  | _, .bex t φ => ⟨φ.matrix.β, φ.matrix.e ∘ some,
      .and (.le (.var (φ.matrix.e none)) (t.map (φ.matrix.e ∘ some))) φ.matrix.θ⟩

theorem Ex.holds_iff_matrix {M : Type u} [PAMinus M] {α : Type} (φ : Ex α) : ∀ v : α → M,
    φ.Holds v ↔ ∃ w : φ.matrix.β → M, w ∘ φ.matrix.e = v ∧ φ.matrix.θ.Holds w := by
  induction φ with
  | qf φ => exact fun v => ⟨fun h => ⟨v, rfl, h⟩, fun ⟨w, hw, h⟩ => hw ▸ h⟩
  | bex t φ ih =>
    intro v
    simp only [Ex.Holds, ih, Ex.matrix, Fml.Holds, Trm.val_map, Trm.val]
    constructor
    · rintro ⟨x, hx, w, hw, h⟩
      have h₁ : w ∘ φ.matrix.e ∘ some = v := by rw [← Function.comp_assoc, hw]; rfl
      have h₂ : w (φ.matrix.e none) = x := congrFun hw none
      exact ⟨w, h₁, by rw [h₂, h₁]; exact hx, h⟩
    · rintro ⟨w, hw, hx, h⟩
      refine ⟨w (φ.matrix.e none), hw ▸ hx, w, ?_, h⟩
      funext o
      cases o with
      | none => rfl
      | some k => exact congrFun hw k

theorem Ex.finite_matrix {α : Type} (φ : Ex α) : Finite α → Finite φ.matrix.β := by
  induction φ with
  | qf φ => exact id
  | bex t φ ih => exact fun _ => ih inferInstance

theorem Ex.qf_matrix {α : Type} (φ : Ex α) : φ.ok → φ.matrix.θ.qf := by
  induction φ with
  | qf φ => exact id
  | bex t φ ih => exact fun h => by simpa [Ex.matrix, Fml.qf] using ih h

theorem Fml.sg_of_qf {α : Type} (φ : Fml α) : φ.qf → ∀ b : Bool, φ.sg b := by
  induction φ with
  | eq s t => exact fun _ _ => rfl
  | le s t => exact fun _ _ => rfl
  | lt s t => exact fun _ _ => rfl
  | not φ h => exact fun hφ b => h hφ _
  | and φ ψ h h' =>
    intro hφ b
    simp only [Fml.qf, Bool.and_eq_true] at hφ
    simp [Fml.sg, h hφ.1, h' hφ.2]
  | or φ ψ h h' =>
    intro hφ b
    simp only [Fml.qf, Bool.and_eq_true] at hφ
    simp [Fml.sg, h hφ.1, h' hφ.2]
  | imp φ ψ h h' =>
    intro hφ b
    simp only [Fml.qf, Bool.and_eq_true] at hφ
    simp [Fml.sg, h hφ.1, h' hφ.2]
  | bex t φ h => exact fun hφ => by simp [Fml.qf] at hφ
  | ball t φ h => exact fun hφ => by simp [Fml.qf] at hφ

/-! ### Operations on facts -/

namespace Fact

/-- An implication between two bounded existential formulas that is true in `ℕ`. -/
def ofImp {α : Type} [h : Finite α] (φ ψ : Fml α) (hφ : φ.sg true) (hψ : ψ.sg true)
    (hnat : ∀ v : α → ℕ, φ.Holds v → ψ.Holds v) : Fact where
  β := (φ.toEx true).matrix.β
  fin := (φ.toEx true).finite_matrix h
  θ := .imp (φ.toEx true).matrix.θ (ψ.map (φ.toEx true).matrix.e)
  sg := by
    simp [Fml.sg, Fml.sg_map, hψ, Fml.sg_of_qf _ ((φ.toEx true).qf_matrix (φ.ok_toEx true hφ))]
  nat v hv := (ψ.holds_map _ v).2 (hnat _ (((φ.holds_toEx true hφ _).trans (iff_true_right rfl)).1
    (((φ.toEx true).holds_iff_matrix _).2 ⟨v, rfl, hv⟩)))

variable {M : Type u} [PAMinus M]

theorem holds_ofImp {α : Type} [Finite α] {φ ψ : Fml α} (hφ : φ.sg true) (hψ : ψ.sg true)
    (hnat : ∀ v : α → ℕ, φ.Holds v → ψ.Holds v) :
    (ofImp φ ψ hφ hψ hnat).Holds M ↔ ∀ v : α → M, φ.Holds v → ψ.Holds v := by
  have key (v : α → M) : φ.Holds v ↔ ∃ w : (φ.toEx true).matrix.β → M,
      w ∘ (φ.toEx true).matrix.e = v ∧ (φ.toEx true).matrix.θ.Holds w :=
    ((φ.holds_toEx true hφ v).trans (iff_true_right rfl)).symm.trans
      ((φ.toEx true).holds_iff_matrix v)
  constructor
  · intro h v hv
    obtain ⟨w, rfl, hw⟩ := (key v).1 hv
    exact (ψ.holds_map _ w).1 (h w hw)
  · intro h w hw
    exact (ψ.holds_map _ w).2 (h _ ((key _).2 ⟨w, rfl, hw⟩))

/-- A bounded existential formula that is false in `ℕ` for all values of its free variables. -/
def ofFalse {α : Type} [Finite α] (φ : Fml α) (hφ : φ.sg true)
    (hnat : ∀ v : α → ℕ, ¬ φ.Holds v) : Fact :=
  ofImp φ (.lt .zero .zero) hφ rfl fun v hv => (hnat v hv).elim

theorem holds_ofFalse {α : Type} [Finite α] {φ : Fml α} (hφ : φ.sg true)
    (hnat : ∀ v : α → ℕ, ¬ φ.Holds v) :
    (ofFalse φ hφ hnat).Holds M ↔ ∀ v : α → M, ¬ φ.Holds v :=
  (holds_ofImp hφ rfl _).trans (forall_congr' fun _ => imp_congr_right fun _ =>
    iff_of_false (lt_irrefl _) id)

/-- The conjunction of two facts. -/
def and (A B : Fact) : Fact where
  β := A.β ⊕ B.β
  fin := let _ := A.fin; let _ := B.fin; inferInstance
  θ := .and (A.θ.map .inl) (B.θ.map .inr)
  sg := by simp [Fml.sg, Fml.sg_map, A.sg, B.sg]
  nat v := ⟨(A.θ.holds_map _ v).2 (A.nat _), (B.θ.holds_map _ v).2 (B.nat _)⟩

theorem holds_and {A B : Fact} : (A.and B).Holds M ↔ A.Holds M ∧ B.Holds M := by
  constructor
  · intro h
    exact ⟨fun v => (A.θ.holds_map (β := A.β ⊕ B.β) .inl (Sum.elim v fun _ => (0 : M))).1 (h _).1,
      fun v => (B.θ.holds_map (β := A.β ⊕ B.β) .inr (Sum.elim (fun _ => (0 : M)) v)).1 (h _).2⟩
  · exact fun h v => ⟨(A.θ.holds_map _ v).2 (h.1 _), (B.θ.holds_map _ v).2 (h.2 _)⟩

/-- The number of the free variables. -/
noncomputable def num (A : Fact) : ℕ := (@Finite.exists_equiv_fin A.β A.fin).choose

/-- A numbering of the free variables. -/
noncomputable def equiv (A : Fact) : A.β ≃ Fin A.num :=
  (@Finite.exists_equiv_fin A.β A.fin).choose_spec.some

/-- The fact as a sentence of the language `{0, S, +, ·, <}`. -/
noncomputable def sentence (A : Fact) : lang.Sentence := (A.θ.map A.equiv).toSentence

theorem sentence_mem (A : Fact) : A.sentence ∈ Question.trueForallE₁ :=
  Fml.toSentence_mem (by rw [Fml.sg_map]; exact A.sg) fun v => (A.θ.holds_map _ v).2 (A.nat _)

theorem models_sentence {A : Fact} : @Sentence.Realize lang M (lstr M) A.sentence ↔ A.Holds M := by
  refine (Fml.models_toSentence (by rw [Fml.sg_map]; exact A.sg)).trans ⟨fun h v => ?_,
    fun h v => (A.θ.holds_map _ v).2 (h _)⟩
  have := (A.θ.holds_map _ _).1 (h (v ∘ A.equiv.symm))
  rwa [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at this

end Fact

end P0025
