module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.ModelTheory.Bundled
public import Mathlib.ModelTheory.Semantics

/-!
# Properties that one first-order formula expresses in all models of a theory

Let `T` be a theory. A property `P M v` of tuples `v : α → M` from the models `M` of `T` is
*uniformly definable* (`FirstOrder.Language.Theory.UniformlyDefinable`) if there is one first-order
formula without parameters that expresses it in all models of `T`. This is a convenient way to
write down axioms: one states what an axiom says about a model, in the usual mathematical language,
and proves that it is first-order with the closure properties below, instead of writing the formula.

The closure properties are: constants, terms (equations and relations between them), Boolean
combinations, arbitrary truth functions of finitely many properties, finite conjunctions and
disjunctions, substitution of variables, and quantification over finite tuples.

There is a version for functions (`FirstOrder.Language.Theory.UniformlyDefinableFun`), such as the
inverse of a bijection that is named by a function symbol. Uniformly definable functions can be
substituted for the variables of a uniformly definable property
(`FirstOrder.Language.Theory.UniformlyDefinable.comp`).
-/

@[expose] public section

universe u v w

namespace FirstOrder.Language.Theory

open Structure

variable {L : Language.{u, v}} (T : L.Theory) {α β : Type*}

/-- A property of tuples from the models of `T` is uniformly definable if one first-order formula
without parameters expresses it in all models of `T`. -/
def UniformlyDefinable (P : ∀ M : ModelType.{u, v, w} T, (α → M) → Prop) : Prop :=
  ∃ φ : L.Formula α, ∀ (M : ModelType.{u, v, w} T) (v : α → M), φ.Realize v ↔ P M v

namespace UniformlyDefinable

variable {T} {P Q : ∀ M : ModelType.{u, v, w} T, (α → M) → Prop}

/-- Properties that agree in all models are uniformly definable together. -/
theorem congr (h : T.UniformlyDefinable P) (hPQ : ∀ M v, P M v ↔ Q M v) :
    T.UniformlyDefinable Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun M v => (hφ M v).trans (hPQ M v)⟩

variable (T) in
/-- A formula defines the property that it expresses. -/
theorem of_formula (φ : L.Formula α) :
    T.UniformlyDefinable (fun (_M : ModelType.{u, v, w} T) v => φ.Realize v) :=
  ⟨φ, fun _ _ => Iff.rfl⟩

variable (T) in
/-- An equation between terms. -/
theorem term_eq (s t : L.Term α) :
    T.UniformlyDefinable (fun (_M : ModelType.{u, v, w} T) v => s.realize v = t.realize v) :=
  ⟨s.equal t, fun _ _ => Formula.realize_equal⟩

variable (T) in
/-- A relation between terms. -/
theorem rel {n : ℕ} (R : L.Relations n) (t : Fin n → L.Term α) :
    T.UniformlyDefinable
      (fun (_M : ModelType.{u, v, w} T) v => RelMap R fun i => (t i).realize v) :=
  ⟨R.formula t, fun _ _ => Formula.realize_rel⟩

variable (T) in
/-- A property that depends on nothing. -/
theorem const (p : Prop) :
    T.UniformlyDefinable (fun (_ : ModelType.{u, v, w} T) (_ : α → _) => p) := by
  by_cases hp : p
  · exact ⟨⊤, fun _ _ => by simp [hp, Formula.Realize]⟩
  · exact ⟨⊥, fun _ _ => by simp [hp, Formula.Realize]⟩

theorem not (h : T.UniformlyDefinable P) : T.UniformlyDefinable (fun M v => ¬ P M v) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.not, fun M v => by rw [Formula.realize_not, hφ]⟩

theorem and (h : T.UniformlyDefinable P) (h' : T.UniformlyDefinable Q) :
    T.UniformlyDefinable (fun M v => P M v ∧ Q M v) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ ⊓ ψ, fun M v => by rw [Formula.realize_inf, hφ, hψ]⟩

theorem or (h : T.UniformlyDefinable P) (h' : T.UniformlyDefinable Q) :
    T.UniformlyDefinable (fun M v => P M v ∨ Q M v) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ ⊔ ψ, fun M v => by rw [Formula.realize_sup, hφ, hψ]⟩

theorem imp (h : T.UniformlyDefinable P) (h' : T.UniformlyDefinable Q) :
    T.UniformlyDefinable (fun M v => P M v → Q M v) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.imp ψ, fun M v => by rw [Formula.realize_imp, hφ, hψ]⟩

theorem iff (h : T.UniformlyDefinable P) (h' : T.UniformlyDefinable Q) :
    T.UniformlyDefinable (fun M v => P M v ↔ Q M v) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.iff ψ, fun M v => by rw [Formula.realize_iff, hφ, hψ]⟩

/-- Finite conjunctions. -/
theorem forall_finite {ι : Type*} [Finite ι]
    {P : ι → ∀ M : ModelType.{u, v, w} T, (α → M) → Prop}
    (h : ∀ i, T.UniformlyDefinable (P i)) : T.UniformlyDefinable (fun M v => ∀ i, P i M v) := by
  choose φ hφ using h
  exact ⟨Formula.iInf φ, fun M v => by simp [Formula.realize_iInf, hφ]⟩

/-- Finite disjunctions. -/
theorem exists_finite {ι : Type*} [Finite ι]
    {P : ι → ∀ M : ModelType.{u, v, w} T, (α → M) → Prop}
    (h : ∀ i, T.UniformlyDefinable (P i)) : T.UniformlyDefinable (fun M v => ∃ i, P i M v) := by
  choose φ hφ using h
  exact ⟨Formula.iSup φ, fun M v => by simp [Formula.realize_iSup, hφ]⟩

/-- Any truth function of finitely many uniformly definable properties. -/
theorem truthFunction {ι : Type*} [Finite ι]
    {P : ι → ∀ M : ModelType.{u, v, w} T, (α → M) → Prop}
    (h : ∀ i, T.UniformlyDefinable (P i)) (F : (ι → Prop) → Prop) :
    T.UniformlyDefinable (fun M v => F fun i => P i M v) := by
  have : T.UniformlyDefinable
      (fun M v => ∃ s : {s : ι → Prop // F s}, ∀ i, (P i M v ↔ (s : ι → Prop) i)) :=
    exists_finite fun s => forall_finite fun i => (h i).iff (const T _)
  refine this.congr fun M v => ⟨fun ⟨s, hs⟩ => ?_, fun hF => ⟨⟨_, hF⟩, fun _ => Iff.rfl⟩⟩
  have : (fun i => P i M v) = (s : ι → Prop) := funext fun i => propext (hs i)
  rw [this]
  exact s.2

/-- Substitution of variables. -/
theorem relabel (h : T.UniformlyDefinable P) (g : α → β) :
    T.UniformlyDefinable (fun M (v : β → M) => P M (v ∘ g)) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.relabel g, fun M v => by rw [Formula.realize_relabel, hφ]⟩

/-- Substitution of terms for variables. -/
theorem subst (h : T.UniformlyDefinable P) (g : α → L.Term β) :
    T.UniformlyDefinable (fun M (v : β → M) => P M fun a => (g a).realize v) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨BoundedFormula.subst φ g, fun M v => by
    rw [Formula.Realize, BoundedFormula.realize_subst]
    exact hφ M _⟩

/-- Existential quantification over a finite tuple. -/
theorem exists_tuple [Finite β] {P : ∀ M : ModelType.{u, v, w} T, (α ⊕ β → M) → Prop}
    (h : T.UniformlyDefinable P) :
    T.UniformlyDefinable (fun M v => ∃ x : β → M, P M (Sum.elim v x)) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.iExs β, fun M v => by simp only [Formula.realize_iExs, hφ]⟩

/-- Universal quantification over a finite tuple. -/
theorem forall_tuple [Finite β] {P : ∀ M : ModelType.{u, v, w} T, (α ⊕ β → M) → Prop}
    (h : T.UniformlyDefinable P) :
    T.UniformlyDefinable (fun M v => ∀ x : β → M, P M (Sum.elim v x)) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.iAlls β, fun M v => by simp only [Formula.realize_iAlls, hφ]⟩

/-- Existential quantification over one element. -/
theorem exists_elem {P : ∀ M : ModelType.{u, v, w} T, (α → M) → M → Prop}
    (h : T.UniformlyDefinable fun M (v : α ⊕ Unit → M) => P M (v ∘ Sum.inl) (v (Sum.inr ()))) :
    T.UniformlyDefinable (fun M v => ∃ x, P M v x) :=
  (exists_tuple h).congr fun _ _ => ⟨fun ⟨x, hx⟩ => ⟨x (), hx⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

/-- Universal quantification over one element. -/
theorem forall_elem {P : ∀ M : ModelType.{u, v, w} T, (α → M) → M → Prop}
    (h : T.UniformlyDefinable fun M (v : α ⊕ Unit → M) => P M (v ∘ Sum.inl) (v (Sum.inr ()))) :
    T.UniformlyDefinable (fun M v => ∀ x, P M v x) :=
  (forall_tuple h).congr fun _ _ => ⟨fun hx x => hx fun _ => x, fun hx x => hx (x ())⟩

/-- A uniformly definable property of the models of `T` is expressed by one sentence. -/
theorem exists_sentence {P : ModelType.{u, v, w} T → Prop}
    (h : T.UniformlyDefinable fun M (_ : Empty → M) => P M) :
    ∃ φ : L.Sentence, ∀ M : ModelType.{u, v, w} T, M ⊨ φ ↔ P M := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun M => hφ M default⟩

end UniformlyDefinable

/-! ### Uniformly definable functions -/

/-- A function `g M : (α → M) → M` on the models `M` of `T` is uniformly definable if its graph is,
that is, if one first-order formula without parameters expresses `y = g M v` in all models of `T`.
The variable with the index `Sum.inr ()` stands for `y`. -/
def UniformlyDefinableFun (g : ∀ M : ModelType.{u, v, w} T, (α → M) → M) : Prop :=
  T.UniformlyDefinable fun M (v : α ⊕ Unit → M) => v (Sum.inr ()) = g M (v ∘ Sum.inl)

variable {T}

/-- Substitution of uniformly definable functions for the variables of a uniformly definable
property. -/
theorem UniformlyDefinable.comp [Finite β] {P : ∀ M : ModelType.{u, v, w} T, (β → M) → Prop}
    (h : T.UniformlyDefinable P) {g : β → ∀ M : ModelType.{u, v, w} T, (α → M) → M}
    (hg : ∀ b, T.UniformlyDefinableFun (g b)) :
    T.UniformlyDefinable fun M v => P M fun b => g b M v := by
  have key : T.UniformlyDefinable fun M (y : α ⊕ β → M) =>
      (∀ b, y (Sum.inr b) = g b M (y ∘ Sum.inl)) ∧ P M (y ∘ Sum.inr) :=
    (forall_finite fun b => (hg b).relabel (Sum.map id fun _ => b)).and (h.relabel Sum.inr)
  refine (exists_tuple key).congr fun M v =>
    ⟨fun ⟨x, hx, hP⟩ => ?_, fun hP => ⟨_, fun b => rfl, hP⟩⟩
  have hx' : x = fun b => g b M v := funext hx
  rw [← hx']
  exact hP

namespace UniformlyDefinableFun

variable {g g' : ∀ M : ModelType.{u, v, w} T, (α → M) → M}

/-- Functions that agree in all models are uniformly definable together. -/
theorem congr (h : T.UniformlyDefinableFun g) (hg : ∀ M v, g M v = g' M v) :
    T.UniformlyDefinableFun g' :=
  UniformlyDefinable.congr h fun M v => by rw [hg]

variable (T) in
/-- The function that is given by a term. -/
theorem term (t : L.Term α) :
    T.UniformlyDefinableFun fun (_M : ModelType.{u, v, w} T) v => t.realize v :=
  (UniformlyDefinable.term_eq T (.var (Sum.inr ())) (t.relabel Sum.inl)).congr fun M v => by
    rw [Term.realize_var, Term.realize_relabel]

variable (T) in
/-- The projection to one variable. -/
theorem var (a : α) : T.UniformlyDefinableFun fun (_M : ModelType.{u, v, w} T) v => v a :=
  term T (.var a)

/-- Renaming the variables. -/
theorem relabel (h : T.UniformlyDefinableFun g) (r : α → β) :
    T.UniformlyDefinableFun fun M (v : β → M) => g M (v ∘ r) :=
  UniformlyDefinable.relabel h (Sum.map r id)

/-- Composition of uniformly definable functions. -/
theorem comp [Finite β] {f : ∀ M : ModelType.{u, v, w} T, (β → M) → M}
    (hf : T.UniformlyDefinableFun f) {g : β → ∀ M : ModelType.{u, v, w} T, (α → M) → M}
    (hg : ∀ b, T.UniformlyDefinableFun (g b)) :
    T.UniformlyDefinableFun fun M v => f M fun b => g b M v :=
  UniformlyDefinable.comp (P := fun M (y : β ⊕ Unit → M) => y (Sum.inr ()) = f M (y ∘ Sum.inl))
    hf (g := Sum.elim (fun b M v => g b M (v ∘ Sum.inl)) fun _ _ v => v (Sum.inr ()))
    (Sum.rec (fun b => (hg b).relabel Sum.inl) fun _ => var T _)

/-- An equation between the values of two uniformly definable functions. -/
theorem eq (h : T.UniformlyDefinableFun g) (h' : T.UniformlyDefinableFun g') :
    T.UniformlyDefinable fun M v => g M v = g' M v :=
  UniformlyDefinable.comp (β := Bool) (P := fun _ y => y true = y false)
    (UniformlyDefinable.term_eq T (.var true) (.var false))
    (g := fun b => bif b then g else g') (Bool.rec h' h)

end UniformlyDefinableFun

end FirstOrder.Language.Theory
