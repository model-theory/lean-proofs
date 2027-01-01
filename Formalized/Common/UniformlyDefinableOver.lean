module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.ModelTheory.Semantics

/-!
# Uniformly definable properties in a family of structures

Let `M i`, for `i ∈ I`, be `L`-structures, and let `c i` be a tuple of elements of `M i`. A property
`P i v` of tuples `v : α → M i` is *uniformly definable over the parameters `c`*
(`FirstOrder.Language.UniformlyDefinableOver`) if there is one formula `φ(v; z)` such that, for
every `i`, the property `P i v` is expressed by `φ(v; c i)`.

If `I` has one element, this is definability in one structure with a tuple of parameters. If the
`M i` are all models of a theory `T` and there are no parameters, this is the notion
`FirstOrder.Language.Theory.UniformlyDefinable` of `Formalized.Common.UniformlyDefinable`. The
general case is needed for families of structures that carry more data than a model of `T`, for
example for all groups that are given by the same formulas in models of `T`.

The closure properties are: constants, Boolean combinations, finite conjunctions and disjunctions,
renaming of variables, and quantification over finite tuples. With them one can prove that a
property is uniformly definable without writing down the formula.
-/

@[expose] public section

universe u v w

namespace FirstOrder.Language

variable (L : Language.{u, v}) {I : Type*} {M : I → Type w} [∀ i, L.Structure (M i)]
  {π α β : Type*}

/-- A property `P i v` of tuples `v` from the structures `M i` is **uniformly definable over the
parameters `c`** if there is one formula `φ(v; z)` such that `P i v` holds if and only if
`φ(v; c i)` is true in `M i`, for all `i` and `v`. -/
def UniformlyDefinableOver (c : ∀ i, π → M i) (P : ∀ i, (α → M i) → Prop) : Prop :=
  ∃ φ : L.Formula (α ⊕ π), ∀ i v, φ.Realize (Sum.elim v (c i)) ↔ P i v

namespace UniformlyDefinableOver

variable {L} {c : ∀ i, π → M i} {P Q : ∀ i, (α → M i) → Prop}

/-- Equivalent properties are uniformly definable together. -/
theorem congr (h : L.UniformlyDefinableOver c P) (hPQ : ∀ i v, P i v ↔ Q i v) :
    L.UniformlyDefinableOver c Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun i v => (hφ i v).trans (hPQ i v)⟩

/-- A formula defines the property that it expresses. -/
theorem of_formula (φ : L.Formula (α ⊕ π)) :
    L.UniformlyDefinableOver c fun i v => φ.Realize (Sum.elim v (c i)) :=
  ⟨φ, fun _ _ => Iff.rfl⟩

/-- A formula without parameters defines the property that it expresses. -/
theorem of_formula' (φ : L.Formula α) :
    L.UniformlyDefinableOver c fun _ v => φ.Realize v :=
  ⟨φ.relabel Sum.inl, fun _ _ => by rw [Formula.realize_relabel, Sum.elim_comp_inl]⟩

/-- A property that depends on nothing. -/
theorem const (p : Prop) : L.UniformlyDefinableOver c fun _ (_ : α → _) => p := by
  by_cases hp : p
  · exact ⟨⊤, fun _ _ => by simp [hp]⟩
  · exact ⟨⊥, fun _ _ => by simp [hp]⟩

theorem not (h : L.UniformlyDefinableOver c P) :
    L.UniformlyDefinableOver c fun i v => ¬ P i v := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.not, fun i v => by rw [Formula.realize_not, hφ]⟩

theorem and (h : L.UniformlyDefinableOver c P) (h' : L.UniformlyDefinableOver c Q) :
    L.UniformlyDefinableOver c fun i v => P i v ∧ Q i v := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ ⊓ ψ, fun i v => by rw [Formula.realize_inf, hφ, hψ]⟩

theorem or (h : L.UniformlyDefinableOver c P) (h' : L.UniformlyDefinableOver c Q) :
    L.UniformlyDefinableOver c fun i v => P i v ∨ Q i v := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ ⊔ ψ, fun i v => by rw [Formula.realize_sup, hφ, hψ]⟩

theorem imp (h : L.UniformlyDefinableOver c P) (h' : L.UniformlyDefinableOver c Q) :
    L.UniformlyDefinableOver c fun i v => P i v → Q i v := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.imp ψ, fun i v => by rw [Formula.realize_imp, hφ, hψ]⟩

theorem iff (h : L.UniformlyDefinableOver c P) (h' : L.UniformlyDefinableOver c Q) :
    L.UniformlyDefinableOver c fun i v => P i v ↔ Q i v :=
  ((h.imp h').and (h'.imp h)).congr fun _ _ => iff_iff_implies_and_implies.symm

/-- Finite conjunctions. -/
theorem forall_finite {ι : Type*} [Finite ι] {P : ι → ∀ i, (α → M i) → Prop}
    (h : ∀ j, L.UniformlyDefinableOver c (P j)) :
    L.UniformlyDefinableOver c fun i v => ∀ j, P j i v := by
  choose φ hφ using h
  exact ⟨Formula.iInf φ, fun i v => by simp only [Formula.realize_iInf, hφ]⟩

/-- Finite disjunctions. -/
theorem exists_finite {ι : Type*} [Finite ι] {P : ι → ∀ i, (α → M i) → Prop}
    (h : ∀ j, L.UniformlyDefinableOver c (P j)) :
    L.UniformlyDefinableOver c fun i v => ∃ j, P j i v := by
  choose φ hφ using h
  exact ⟨Formula.iSup φ, fun i v => by simp only [Formula.realize_iSup, hφ]⟩

/-- Renaming of variables. -/
theorem relabel (h : L.UniformlyDefinableOver c P) (g : α → β) :
    L.UniformlyDefinableOver c fun i (v : β → M i) => P i (v ∘ g) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.relabel (Sum.map g id), fun i v => ?_⟩
  rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, hφ]

/-- Existential quantification over a finite tuple. -/
theorem exists_tuple [Finite β] {P : ∀ i, (α ⊕ β → M i) → Prop}
    (h : L.UniformlyDefinableOver c P) :
    L.UniformlyDefinableOver c fun i v => ∃ x : β → M i, P i (Sum.elim v x) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨(φ.relabel (Sum.elim (Sum.map Sum.inl id) fun p => .inl (.inr p))).iExs β, fun i v => ?_⟩
  simp only [Formula.realize_iExs, Formula.realize_relabel, ← hφ]
  refine exists_congr fun x => iff_of_eq (congrArg _ (funext fun y => ?_))
  rcases y with (_ | _) | _ <;> rfl

/-- Universal quantification over a finite tuple. -/
theorem forall_tuple [Finite β] {P : ∀ i, (α ⊕ β → M i) → Prop}
    (h : L.UniformlyDefinableOver c P) :
    L.UniformlyDefinableOver c fun i v => ∀ x : β → M i, P i (Sum.elim v x) :=
  h.not.exists_tuple.not.congr fun _ _ => not_exists_not

end UniformlyDefinableOver

end FirstOrder.Language
