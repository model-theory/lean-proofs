module

public import Formalized.Common.UniformlyDefinable
public import Formalized.P0055.Circle
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Order.Monoid.Defs

/-!
# P0055: the models of the theory

Every sentence that is true in `ℚ²` is true in all models `U` of the theory `P0055.theory`. This
file transfers the facts that the proof uses.

* `P0055.commGroup`, `P0055.linearOrder`, `P0055.isOrderedMonoid`, `P0055.nontrivial`: every model
  is an ordered abelian group with more than one element. It is written multiplicatively. The group
  and the order are not global instances, because `ℚ²` itself is written additively.
* `P0055.exists_turns`: the lemma on three points, `P0055.exists_triple`, holds for the definable
  subgroups of every model. Here *definable* means definable with parameters.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0055

section Transfer

variable {U : Type} [lang.Structure U] [U ⊨ theory]

/-- A sentence that is true in `ℚ²` is true in all models of the theory. -/
theorem realize_of_realize_V {φ : lang.Sentence} (h : V ⊨ φ) : U ⊨ φ :=
  Theory.realize_sentence_of_mem theory h

variable (U) in
/-- A property of structures that is expressed by one sentence in all models of the theory holds in
all models if it holds in `ℚ²`. -/
theorem of_uniformlyDefinable [Nonempty U] {P : theory.ModelType → Prop}
    (hP : theory.UniformlyDefinable fun M (_ : Empty → M) => P M) (hV : P (.of theory V)) :
    P (.of theory U) := by
  obtain ⟨φ, hφ⟩ := hP.exists_sentence
  exact (hφ _).1 (realize_of_realize_V (U := U) ((hφ (.of theory V)).2 hV))

end Transfer

/-! ### Models are ordered abelian groups -/

/-- The atomic formula `s < t` with bound variables. -/
def ltB {α : Type*} {n : ℕ} (s t : lang.Term (α ⊕ Fin n)) : lang.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := lang) Rel.lt s t

@[simp]
theorem realize_ltB {M : Type*} [lang.Structure M] {α : Type*} {n : ℕ}
    (s t : lang.Term (α ⊕ Fin n)) (v : α → M) (x : Fin n → M) :
    (ltB s t).Realize v x ↔ LtM (s.realize (Sum.elim v x)) (t.realize (Sum.elim v x)) :=
  BoundedFormula.realize_rel₂

section OrdGroup

variable (U : Type) [lang.Structure U]

/-- The axioms of ordered abelian groups with more than one element. -/
structure IsOrdGroup : Prop where
  mul_assoc : ∀ x y z : U, mulM (mulM x y) z = mulM x (mulM y z)
  one_mul : ∀ x : U, mulM (oneM U) x = x
  inv_mul : ∀ x : U, mulM (invM x) x = oneM U
  mul_comm : ∀ x y : U, mulM x y = mulM y x
  irrefl : ∀ x : U, ¬ LtM x x
  trans : ∀ x y z : U, LtM x y → LtM y z → LtM x z
  trichotomous : ∀ x y : U, ¬ LtM x y → ¬ LtM y x → x = y
  mul_lt_mul : ∀ x y z : U, LtM x y → LtM (mulM x z) (mulM y z)
  exists_ne : ∃ x : U, x ≠ oneM U

variable [U ⊨ theory]

open scoped FirstOrder in
/-- The models of the theory are ordered abelian groups with more than one element. -/
theorem isOrdGroup : IsOrdGroup U where
  mul_assoc := by
    have := realize_of_realize_V (U := U)
      (φ := ∀' ∀' ∀' ((mulT (mulT &0 &1) &2) =' (mulT &0 (mulT &1 &2))))
      (by simp [Sentence.Realize, Formula.Realize, Fin.snoc, add_assoc])
    simpa [Sentence.Realize, Formula.Realize, Fin.snoc] using this
  one_mul := by
    have := realize_of_realize_V (U := U) (φ := ∀' ((mulT oneT &0) =' &0))
      (by simp [Sentence.Realize, Formula.Realize, Fin.snoc])
    simpa [Sentence.Realize, Formula.Realize, Fin.snoc] using this
  inv_mul := by
    have := realize_of_realize_V (U := U) (φ := ∀' ((mulT (invT &0) &0) =' oneT))
      (by simp [Sentence.Realize, Formula.Realize, Fin.snoc])
    simpa [Sentence.Realize, Formula.Realize, Fin.snoc] using this
  mul_comm := by
    have := realize_of_realize_V (U := U) (φ := ∀' ∀' ((mulT &0 &1) =' (mulT &1 &0)))
      (by simp [Sentence.Realize, Formula.Realize, Fin.snoc, add_comm])
    simpa [Sentence.Realize, Formula.Realize, Fin.snoc] using this
  irrefl := by
    have := realize_of_realize_V (U := U) (φ := ∀' ∼(ltB &0 &0))
      (by simp [Sentence.Realize, Formula.Realize, Fin.snoc])
    simpa [Sentence.Realize, Formula.Realize, Fin.snoc] using this
  trans := by
    have := realize_of_realize_V (U := U)
      (φ := ∀' ∀' ∀' (ltB &0 &1 ⟹ ltB &1 &2 ⟹ ltB &0 &2))
      (by
        simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
          BoundedFormula.realize_imp, realize_ltB]
        exact fun _ _ _ => lt_trans)
    simpa [Sentence.Realize, Formula.Realize, Fin.snoc] using this
  trichotomous := by
    have := realize_of_realize_V (U := U)
      (φ := ∀' ∀' (∼(ltB &0 &1) ⟹ ∼(ltB &1 &0) ⟹ &0 =' &1))
      (by
        simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
          BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_ltB]
        exact fun _ _ h h' => lam_injective (le_antisymm (not_lt.1 h') (not_lt.1 h)))
    simpa [Sentence.Realize, Formula.Realize, Fin.snoc] using this
  mul_lt_mul := by
    have := realize_of_realize_V (U := U)
      (φ := ∀' ∀' ∀' (ltB &0 &1 ⟹ ltB (mulT &0 &2) (mulT &1 &2)))
      (by simp [Sentence.Realize, Formula.Realize, Fin.snoc])
    simpa [Sentence.Realize, Formula.Realize, Fin.snoc] using this
  exists_ne := by
    have := realize_of_realize_V (U := U) (φ := ∃' ∼(&0 =' oneT))
      (by
        simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
          BoundedFormula.realize_not]
        exact ⟨(1, 0), by simp [Fin.snoc]⟩)
    simpa [Sentence.Realize, Formula.Realize, Fin.snoc] using this

/-- The group of a model of the theory. The operation is the one of the structure. -/
abbrev commGroup : CommGroup U :=
  letI : Mul U := ⟨mulM⟩
  letI : Inv U := ⟨invM⟩
  letI : One U := ⟨oneM U⟩
  { Group.ofLeftAxioms (isOrdGroup U).mul_assoc (isOrdGroup U).one_mul (isOrdGroup U).inv_mul with
    mul_comm := (isOrdGroup U).mul_comm }

/-- The linear order of a model of the theory. The relation `<` is the one of the structure. -/
noncomputable abbrev linearOrder : LinearOrder U :=
  haveI : IsStrictTotalOrder U LtM :=
    { trichotomous := (isOrdGroup U).trichotomous
      irrefl := (isOrdGroup U).irrefl
      trans := (isOrdGroup U).trans }
  haveI := Classical.decRel (LtM : U → U → Prop)
  linearOrderOfSTO LtM

section Instances

attribute [local instance] commGroup linearOrder

theorem isOrderedMonoid : IsOrderedMonoid U where
  mul_le_mul_left := by
    rintro a b (rfl | h) c
    · exact le_rfl
    · exact Or.inr ((isOrdGroup U).mul_lt_mul a b c h)

theorem nontrivial : Nontrivial U :=
  let ⟨x, hx⟩ := (isOrdGroup U).exists_ne
  ⟨x, 1, hx⟩

theorem oneM_eq : oneM U = 1 := rfl

variable {U}

theorem mulM_eq (x y : U) : mulM x y = x * y := rfl

theorem invM_eq (x : U) : invM x = x⁻¹ := rfl

theorem ltM_iff {x y : U} : LtM x y ↔ x < y := Iff.rfl

end Instances

end OrdGroup

/-! ### The lemma on three points in the models -/

/-- The conclusion of the lemma on three points for an element `t`: for every `x`, at least one of
the elements `x`, `x t` and `x t t` lies in the first half of the circle, and at least one of them
does not. -/
def Turns {M : Type*} [lang.Structure M] (t : M) : Prop :=
  ∀ x : M, (HalfM x ∨ HalfM (mulM x t) ∨ HalfM (mulM (mulM x t) t)) ∧
    ¬ (HalfM x ∧ HalfM (mulM x t) ∧ HalfM (mulM (mulM x t) t))

section Schema

variable {α β : Type}

/-- Substitution of the variables `c = v ∘ i` and of a term for `x` in a formula `ψ(c, x)`. -/
theorem uniformlyDefinable_fiber (ψ : lang.Formula (β ⊕ Fin 1)) (i : β → α) (t : lang.Term α) :
    theory.UniformlyDefinable fun (M : theory.ModelType) (v : α → M) =>
      ψ.Realize (Sum.elim (v ∘ i) fun _ => t.realize v) :=
  ((Theory.UniformlyDefinable.of_formula theory ψ).subst
    (Sum.elim (fun b => .var (i b)) fun _ => t)).congr fun M v => by
      refine iff_of_eq (congrArg _ (funext fun a => ?_))
      rcases a with a | a <;> rfl

theorem uniformlyDefinable_halfM (t : lang.Term α) :
    theory.UniformlyDefinable fun (M : theory.ModelType) (v : α → M) => HalfM (t.realize v) :=
  (Theory.UniformlyDefinable.of_formula theory (halfF t)).congr fun _ _ => realize_halfF _ _

theorem uniformlyDefinable_turns (t : lang.Term α) :
    theory.UniformlyDefinable fun (M : theory.ModelType) (v : α → M) => Turns (t.realize v) := by
  let x : lang.Term (α ⊕ Unit) := .var (Sum.inr ())
  let t' : lang.Term (α ⊕ Unit) := t.relabel Sum.inl
  have h₀ := uniformlyDefinable_halfM x
  have h₁ := uniformlyDefinable_halfM (mulT x t')
  have h₂ := uniformlyDefinable_halfM (mulT (mulT x t') t')
  refine Theory.UniformlyDefinable.forall_elem (((h₀.or (h₁.or h₂)).and
    (h₀.and (h₁.and h₂)).not).congr fun M v => ?_)
  simp [x, t']

/-- For every formula `ψ(c, x)`, one sentence says that the lemma on three points holds for all
subgroups that are defined by `ψ(c, x)` for some parameters `c`. -/
theorem uniformlyDefinable_exists_turns [Finite β] (ψ : lang.Formula (β ⊕ Fin 1)) :
    theory.UniformlyDefinable fun (M : theory.ModelType) (_ : Empty → M) => ∀ c : β → M,
      (∀ x y : M, ψ.Realize (Sum.elim c fun _ => x) → ψ.Realize (Sum.elim c fun _ => y) →
        ψ.Realize (Sum.elim c fun _ => mulM x (invM y))) →
      (∃ g : M, ψ.Realize (Sum.elim c fun _ => g) ∧ g ≠ oneM M) →
      ∃ t : M, ψ.Realize (Sum.elim c fun _ => t) ∧ Turns t := by
  refine Theory.UniformlyDefinable.forall_tuple (β := β) (P := fun M v =>
      (∀ x y : M, ψ.Realize (Sum.elim (v ∘ Sum.inr) fun _ => x) →
        ψ.Realize (Sum.elim (v ∘ Sum.inr) fun _ => y) →
        ψ.Realize (Sum.elim (v ∘ Sum.inr) fun _ => mulM x (invM y))) →
      (∃ g : M, ψ.Realize (Sum.elim (v ∘ Sum.inr) fun _ => g) ∧ g ≠ oneM M) →
      ∃ t : M, ψ.Realize (Sum.elim (v ∘ Sum.inr) fun _ => t) ∧ Turns t) ?_
  refine .imp ?_ (.imp ?_ ?_)
  · refine .forall_elem (.forall_elem ?_)
    exact ((uniformlyDefinable_fiber ψ (fun b => Sum.inl (Sum.inl (Sum.inr b)))
      (.var (Sum.inl (Sum.inr ())))).imp ((uniformlyDefinable_fiber ψ
        (fun b => Sum.inl (Sum.inl (Sum.inr b))) (.var (Sum.inr ()))).imp
          (uniformlyDefinable_fiber ψ (fun b => Sum.inl (Sum.inl (Sum.inr b)))
            (mulT (.var (Sum.inl (Sum.inr ()))) (invT (.var (Sum.inr ()))))))).congr fun M v => by
              simp [Function.comp_def]
  · refine .exists_elem ?_
    exact ((uniformlyDefinable_fiber ψ (fun b => Sum.inl (Sum.inr b)) (.var (Sum.inr ()))).and
      (Theory.UniformlyDefinable.term_eq theory (.var (Sum.inr ())) oneT).not).congr fun M v => by
        simp [Function.comp_def]
  · refine .exists_elem ?_
    exact ((uniformlyDefinable_fiber ψ (fun b => Sum.inl (Sum.inr b)) (.var (Sum.inr ()))).and
      (uniformlyDefinable_turns (.var (Sum.inr ())))).congr fun M v => by
        simp [Function.comp_def]

end Schema

/-- **The lemma on three points in the models.** Let `S` be a definable subset of a model that
contains `x y⁻¹` for all `x, y ∈ S`, and an element that is not `1`. Then `S` contains an element
`t` such that, for every `x`, at least one of the elements `x`, `x t`, `x t t` lies in the first
half of the circle, and at least one of them does not. -/
theorem exists_turns {U : Type} [lang.Structure U] [U ⊨ theory] {S : Set U}
    (hS : (Set.univ : Set U).Definable₁ lang S) (hsub : ∀ x ∈ S, ∀ y ∈ S, mulM x (invM y) ∈ S)
    {g : U} (hg : g ∈ S) (hg1 : g ≠ oneM U) : ∃ t ∈ S, Turns t := by
  obtain ⟨A, -, hA⟩ := Set.definable_iff_finitely_definable.1 hS
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.1 hA
  have key (x : U) : ψ.Realize (Sum.elim (fun a : (A : Set U) => (a : U)) fun _ => x) ↔ x ∈ S :=
    (Set.ext_iff.1 hψ fun _ => x).symm
  have : Nonempty U := ⟨g⟩
  have h := of_uniformlyDefinable U (uniformlyDefinable_exists_turns ψ) (by
    rintro c h ⟨g, hg, hg0⟩
    exact exists_triple (S := {x : V | ψ.Realize (Sum.elim c fun _ => x)})
      (fun x hx y hy => h x y hx hy) hg hg0)
  obtain ⟨t, ht, ht'⟩ := h (fun a : (A : Set U) => (a : U))
    (fun x y hx hy => (key _).2 (hsub x ((key x).1 hx) y ((key y).1 hy))) ⟨g, (key g).2 hg, hg1⟩
  exact ⟨t, (key t).1 ht, ht'⟩

end P0055
