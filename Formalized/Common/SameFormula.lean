module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Prod
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.ElementaryMaps

/-!
# Predicates that are given by the same formula in two structures

Let `M₁` and `M₂` be two structures for the same language `L`, possibly in different universes. A
sentence that is true in `M₁` is true in `M₂` if the two structures are elementarily equivalent. In
applications one has a mathematical statement about `M₁` and the same statement about `M₂`, and one
has to see that the two are expressed by one sentence. This file has a calculus for this purpose.

* `FirstOrder.Language.PairSort L M₁ M₂ X₁ X₂`: the elements of the types `X₁` and `X₂` are given by
  finitely many coordinates in `M₁` and in `M₂`, and the sets of all tuples of coordinates are
  defined by the same formula. Examples are `M₁` and `M₂` themselves, finite products and powers.
* `FirstOrder.Language.SameFormula L M₁ M₂ P₁ P₂`: the predicates `P₁` on `X₁` and `P₂` on `X₂` are
  expressed by the same formula in the coordinates, without parameters.
* `FirstOrder.Language.SameMap L M₁ M₂ f₁ f₂`: the graphs of the maps `f₁` and `f₂` are expressed by
  the same formula.

The rules say that these notions are compatible with connectives, with quantifiers over types with
coordinates, and with compositions. So one can follow the form of a statement, as in the calculus of
`Formalized.Common.DefinableOver`.

* `FirstOrder.Language.SameFormula.iff_of_elementarilyEquivalent`: for elementarily equivalent
  structures, two statements without variables that are given by the same formula are equivalent.
-/

@[expose] public section

open Set

namespace FirstOrder.Language

/-- The elements of `X₁` and of `X₂` are determined by finitely many coordinates in `M₁` and in
`M₂`, and one formula defines the set of all tuples of coordinates in both structures. -/
class PairSort (L : Language) (M₁ M₂ : Type*) [L.Structure M₁] [L.Structure M₂]
    (X₁ X₂ : Type*) where
  /-- The type of the indices of the coordinates. -/
  ι : Type
  [finite : Finite ι]
  /-- The coordinates of an element of `X₁`. -/
  coord₁ : X₁ → ι → M₁
  /-- The coordinates of an element of `X₂`. -/
  coord₂ : X₂ → ι → M₂
  injective₁ : Function.Injective coord₁
  injective₂ : Function.Injective coord₂
  exists_range : ∃ φ : L.Formula ι,
    (∀ v, φ.Realize v ↔ v ∈ range coord₁) ∧ ∀ v, φ.Realize v ↔ v ∈ range coord₂

attribute [instance] PairSort.finite

variable (L : Language) (M₁ M₂ : Type*) [L.Structure M₁] [L.Structure M₂]
  {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type*} [PairSort L M₁ M₂ X₁ X₂] [PairSort L M₁ M₂ Y₁ Y₂]
  [PairSort L M₁ M₂ Z₁ Z₂]

/-- The predicates `P₁` on `X₁` and `P₂` on `X₂` are expressed by the same formula. -/
def SameFormula (P₁ : X₁ → Prop) (P₂ : X₂ → Prop) : Prop :=
  ∃ φ : L.Formula (PairSort.ι L M₁ M₂ X₁ X₂),
    (∀ x, φ.Realize (PairSort.coord₁ (L := L) (M₂ := M₂) (X₂ := X₂) x) ↔ P₁ x) ∧
      ∀ x, φ.Realize (PairSort.coord₂ (L := L) (M₁ := M₁) (X₁ := X₁) x) ↔ P₂ x

/-- The graphs of the maps `f₁` and `f₂` are expressed by the same formula. -/
def SameMap (f₁ : X₁ → Y₁) (f₂ : X₂ → Y₂) : Prop :=
  ∃ φ : L.Formula (PairSort.ι L M₁ M₂ X₁ X₂ ⊕ PairSort.ι L M₁ M₂ Y₁ Y₂),
    (∀ x y, φ.Realize (Sum.elim (PairSort.coord₁ (L := L) (M₂ := M₂) (X₂ := X₂) x)
      (PairSort.coord₁ (L := L) (M₂ := M₂) (X₂ := Y₂) y)) ↔ f₁ x = y) ∧
    ∀ x y, φ.Realize (Sum.elim (PairSort.coord₂ (L := L) (M₁ := M₁) (X₁ := X₁) x)
      (PairSort.coord₂ (L := L) (M₁ := M₁) (X₁ := Y₁) y)) ↔ f₂ x = y

/-! ### Types with coordinates -/

namespace PairSort

/-- The structures themselves. -/
instance self : PairSort L M₁ M₂ M₁ M₂ where
  ι := Unit
  coord₁ x _ := x
  coord₂ x _ := x
  injective₁ _ _ h := congrFun h ()
  injective₂ _ _ h := congrFun h ()
  exists_range := ⟨⊤, fun v => iff_of_true (by simp [Formula.Realize]) ⟨v (), rfl⟩,
    fun v => iff_of_true (by simp [Formula.Realize]) ⟨v (), rfl⟩⟩

/-- The type with one element, without coordinates. -/
instance unit : PairSort L M₁ M₂ Unit Unit where
  ι := Empty
  coord₁ _ := Empty.elim
  coord₂ _ := Empty.elim
  injective₁ _ _ _ := rfl
  injective₂ _ _ _ := rfl
  exists_range := ⟨⊤, fun v => iff_of_true (by simp [Formula.Realize]) ⟨(), Subsingleton.elim _ _⟩,
    fun v => iff_of_true (by simp [Formula.Realize]) ⟨(), Subsingleton.elim _ _⟩⟩

/-- Products. -/
instance prod : PairSort L M₁ M₂ (X₁ × Y₁) (X₂ × Y₂) where
  ι := ι L M₁ M₂ X₁ X₂ ⊕ ι L M₁ M₂ Y₁ Y₂
  coord₁ p := Sum.elim (coord₁ (L := L) (M₂ := M₂) (X₂ := X₂) p.1)
    (coord₁ (L := L) (M₂ := M₂) (X₂ := Y₂) p.2)
  coord₂ p := Sum.elim (coord₂ (L := L) (M₁ := M₁) (X₁ := X₁) p.1)
    (coord₂ (L := L) (M₁ := M₁) (X₁ := Y₁) p.2)
  injective₁ p q h := Prod.ext (injective₁ (funext fun i => congrFun h (Sum.inl i)))
    (injective₁ (funext fun i => congrFun h (Sum.inr i)))
  injective₂ p q h := Prod.ext (injective₂ (funext fun i => congrFun h (Sum.inl i)))
    (injective₂ (funext fun i => congrFun h (Sum.inr i)))
  exists_range := by
    obtain ⟨φ, hφ₁, hφ₂⟩ := exists_range (L := L) (M₁ := M₁) (M₂ := M₂) (X₁ := X₁) (X₂ := X₂)
    obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_range (L := L) (M₁ := M₁) (M₂ := M₂) (X₁ := Y₁) (X₂ := Y₂)
    refine ⟨φ.relabel Sum.inl ⊓ ψ.relabel Sum.inr, fun v => ?_, fun v => ?_⟩
    · rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel, hφ₁, hψ₁]
      constructor
      · rintro ⟨⟨x, hx⟩, y, hy⟩
        exact ⟨(x, y), by simp only [hx, hy, Sum.elim_comp_inl_inr]⟩
      · rintro ⟨p, rfl⟩
        exact ⟨⟨p.1, rfl⟩, p.2, rfl⟩
    · rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel, hφ₂, hψ₂]
      constructor
      · rintro ⟨⟨x, hx⟩, y, hy⟩
        exact ⟨(x, y), by simp only [hx, hy, Sum.elim_comp_inl_inr]⟩
      · rintro ⟨p, rfl⟩
        exact ⟨⟨p.1, rfl⟩, p.2, rfl⟩

/-- Finite powers. -/
instance pi {I : Type} [Finite I] : PairSort L M₁ M₂ (I → X₁) (I → X₂) where
  ι := I × ι L M₁ M₂ X₁ X₂
  coord₁ f p := coord₁ (L := L) (M₂ := M₂) (X₂ := X₂) (f p.1) p.2
  coord₂ f p := coord₂ (L := L) (M₁ := M₁) (X₁ := X₁) (f p.1) p.2
  injective₁ f g h := funext fun i => injective₁ (funext fun j => congrFun h (i, j))
  injective₂ f g h := funext fun i => injective₂ (funext fun j => congrFun h (i, j))
  exists_range := by
    obtain ⟨φ, hφ₁, hφ₂⟩ := exists_range (L := L) (M₁ := M₁) (M₂ := M₂) (X₁ := X₁) (X₂ := X₂)
    refine ⟨Formula.iInf fun i : I => φ.relabel (Prod.mk i), fun v => ?_, fun v => ?_⟩
    · simp only [Formula.realize_iInf, Formula.realize_relabel, hφ₁]
      constructor
      · intro h
        choose f hf using h
        exact ⟨f, funext fun p => congrFun (hf p.1) p.2⟩
      · rintro ⟨f, rfl⟩ i
        exact ⟨f i, rfl⟩
    · simp only [Formula.realize_iInf, Formula.realize_relabel, hφ₂]
      constructor
      · intro h
        choose f hf using h
        exact ⟨f, funext fun p => congrFun (hf p.1) p.2⟩
      · rintro ⟨f, rfl⟩ i
        exact ⟨f i, rfl⟩

end PairSort

variable {L M₁ M₂}

/-! ### Connectives and quantifiers -/

namespace SameFormula

variable {P₁ Q₁ : X₁ → Prop} {P₂ Q₂ : X₂ → Prop}

theorem congr {P₁' : X₁ → Prop} {P₂' : X₂ → Prop} (h : SameFormula L M₁ M₂ P₁ P₂)
    (h₁ : ∀ x, P₁ x ↔ P₁' x) (h₂ : ∀ x, P₂ x ↔ P₂' x) : SameFormula L M₁ M₂ P₁' P₂' := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := h
  exact ⟨φ, fun x => (hφ₁ x).trans (h₁ x), fun x => (hφ₂ x).trans (h₂ x)⟩

theorem const (p : Prop) : SameFormula L M₁ M₂ (fun _ : X₁ => p) (fun _ : X₂ => p) := by
  by_cases hp : p
  · exact ⟨⊤, fun _ => by simp [hp, Formula.Realize], fun _ => by simp [hp, Formula.Realize]⟩
  · exact ⟨⊥, fun _ => by simp [hp, Formula.Realize], fun _ => by simp [hp, Formula.Realize]⟩

theorem not (h : SameFormula L M₁ M₂ P₁ P₂) :
    SameFormula L M₁ M₂ (fun x => ¬ P₁ x) fun x => ¬ P₂ x := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := h
  exact ⟨φ.not, fun x => by rw [Formula.realize_not, hφ₁],
    fun x => by rw [Formula.realize_not, hφ₂]⟩

theorem and (h : SameFormula L M₁ M₂ P₁ P₂) (h' : SameFormula L M₁ M₂ Q₁ Q₂) :
    SameFormula L M₁ M₂ (fun x => P₁ x ∧ Q₁ x) fun x => P₂ x ∧ Q₂ x := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := h
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h'
  exact ⟨φ ⊓ ψ, fun x => by rw [Formula.realize_inf, hφ₁, hψ₁],
    fun x => by rw [Formula.realize_inf, hφ₂, hψ₂]⟩

theorem or (h : SameFormula L M₁ M₂ P₁ P₂) (h' : SameFormula L M₁ M₂ Q₁ Q₂) :
    SameFormula L M₁ M₂ (fun x => P₁ x ∨ Q₁ x) fun x => P₂ x ∨ Q₂ x :=
  (h.not.and h'.not).not.congr (fun x => by tauto) fun x => by tauto

theorem imp (h : SameFormula L M₁ M₂ P₁ P₂) (h' : SameFormula L M₁ M₂ Q₁ Q₂) :
    SameFormula L M₁ M₂ (fun x => P₁ x → Q₁ x) fun x => P₂ x → Q₂ x :=
  (h.not.or h').congr (fun x => by tauto) fun x => by tauto

theorem iff (h : SameFormula L M₁ M₂ P₁ P₂) (h' : SameFormula L M₁ M₂ Q₁ Q₂) :
    SameFormula L M₁ M₂ (fun x => P₁ x ↔ Q₁ x) fun x => P₂ x ↔ Q₂ x :=
  ((h.imp h').and (h'.imp h)).congr (fun x => by tauto) fun x => by tauto

/-- Finite conjunctions. -/
theorem forall_finite {I : Type*} [Finite I] {P₁ : X₁ → I → Prop} {P₂ : X₂ → I → Prop}
    (h : ∀ i, SameFormula L M₁ M₂ (fun x => P₁ x i) fun x => P₂ x i) :
    SameFormula L M₁ M₂ (fun x => ∀ i, P₁ x i) fun x => ∀ i, P₂ x i := by
  choose φ hφ₁ hφ₂ using h
  exact ⟨Formula.iInf φ, fun x => by simp only [Formula.realize_iInf, hφ₁],
    fun x => by simp only [Formula.realize_iInf, hφ₂]⟩

/-- Finite disjunctions. -/
theorem exists_finite {I : Type*} [Finite I] {P₁ : X₁ → I → Prop} {P₂ : X₂ → I → Prop}
    (h : ∀ i, SameFormula L M₁ M₂ (fun x => P₁ x i) fun x => P₂ x i) :
    SameFormula L M₁ M₂ (fun x => ∃ i, P₁ x i) fun x => ∃ i, P₂ x i :=
  (forall_finite fun i => (h i).not).not.congr (fun x => by push Not; rfl) fun x => by push Not; rfl

/-- Existential quantification over a type with coordinates. -/
theorem «exists» {P₁ : X₁ → Y₁ → Prop} {P₂ : X₂ → Y₂ → Prop}
    (h : SameFormula L M₁ M₂ (fun p : X₁ × Y₁ => P₁ p.1 p.2) fun p : X₂ × Y₂ => P₂ p.1 p.2) :
    SameFormula L M₁ M₂ (fun x => ∃ y, P₁ x y) fun x => ∃ y, P₂ x y := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := h
  obtain ⟨ρ, hρ₁, hρ₂⟩ := PairSort.exists_range (L := L) (M₁ := M₁) (M₂ := M₂) (X₁ := Y₁) (X₂ := Y₂)
  refine ⟨(ρ.relabel Sum.inr ⊓ φ).iExs _, fun x => ?_, fun x => ?_⟩
  · rw [Formula.realize_iExs]
    constructor
    · rintro ⟨w, hw⟩
      rw [Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_inr, hρ₁] at hw
      obtain ⟨⟨y, rfl⟩, h⟩ := hw
      exact ⟨y, (hφ₁ (x, y)).1 h⟩
    · rintro ⟨y, hy⟩
      refine ⟨PairSort.coord₁ (L := L) (M₂ := M₂) (X₂ := Y₂) y, ?_⟩
      rw [Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_inr, hρ₁]
      exact ⟨⟨y, rfl⟩, (hφ₁ (x, y)).2 hy⟩
  · rw [Formula.realize_iExs]
    constructor
    · rintro ⟨w, hw⟩
      rw [Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_inr, hρ₂] at hw
      obtain ⟨⟨y, rfl⟩, h⟩ := hw
      exact ⟨y, (hφ₂ (x, y)).1 h⟩
    · rintro ⟨y, hy⟩
      refine ⟨PairSort.coord₂ (L := L) (M₁ := M₁) (X₁ := Y₁) y, ?_⟩
      rw [Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_inr, hρ₂]
      exact ⟨⟨y, rfl⟩, (hφ₂ (x, y)).2 hy⟩

/-- Universal quantification over a type with coordinates. -/
theorem «forall» {P₁ : X₁ → Y₁ → Prop} {P₂ : X₂ → Y₂ → Prop}
    (h : SameFormula L M₁ M₂ (fun p : X₁ × Y₁ => P₁ p.1 p.2) fun p : X₂ × Y₂ => P₂ p.1 p.2) :
    SameFormula L M₁ M₂ (fun x => ∀ y, P₁ x y) fun x => ∀ y, P₂ x y :=
  («exists» (P₁ := fun x y => ¬ P₁ x y) (P₂ := fun x y => ¬ P₂ x y) h.not).not.congr
    (fun _ => not_exists_not) fun _ => not_exists_not

theorem realize_empty_iff {M : Type*} [L.Structure M] (φ : L.Formula Empty) (v : Empty → M) :
    φ.Realize v ↔ M ⊨ (φ : L.Sentence) := by
  rw [Subsingleton.elim v default]
  rfl

/-- **Transfer.** If two statements without variables are expressed by the same sentence, then they
are equivalent for elementarily equivalent structures. -/
theorem iff_of_elementarilyEquivalent {P₁ P₂ : Unit → Prop} (h : SameFormula L M₁ M₂ P₁ P₂)
    (hM : M₁ ≅[L] M₂) : P₁ () ↔ P₂ () := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := h
  exact (hφ₁ ()).symm.trans ((realize_empty_iff φ _).trans
    ((elementarilyEquivalent_iff.1 hM φ).trans ((realize_empty_iff φ _).symm.trans (hφ₂ ()))))

end SameFormula

/-! ### Maps -/

namespace SameMap

theorem graph {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂} (h : SameMap L M₁ M₂ f₁ f₂) :
    SameFormula L M₁ M₂ (fun p : X₁ × Y₁ => f₁ p.1 = p.2) fun p : X₂ × Y₂ => f₂ p.1 = p.2 := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := h
  exact ⟨φ, fun p => hφ₁ p.1 p.2, fun p => hφ₂ p.1 p.2⟩

theorem of_graph {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂}
    (h : SameFormula L M₁ M₂ (fun p : X₁ × Y₁ => f₁ p.1 = p.2) fun p : X₂ × Y₂ => f₂ p.1 = p.2) :
    SameMap L M₁ M₂ f₁ f₂ := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := h
  exact ⟨φ, fun x y => hφ₁ (x, y), fun x y => hφ₂ (x, y)⟩

/-- Substitution of the coordinates: a map such that every coordinate of the value is a coordinate
of the argument. -/
theorem of_coord {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂}
    (g : PairSort.ι L M₁ M₂ Y₁ Y₂ → PairSort.ι L M₁ M₂ X₁ X₂)
    (h₁ : ∀ x i, PairSort.coord₁ (L := L) (M₂ := M₂) (X₂ := Y₂) (f₁ x) i =
      PairSort.coord₁ (L := L) (M₂ := M₂) (X₂ := X₂) x (g i))
    (h₂ : ∀ x i, PairSort.coord₂ (L := L) (M₁ := M₁) (X₁ := Y₁) (f₂ x) i =
      PairSort.coord₂ (L := L) (M₁ := M₁) (X₁ := X₁) x (g i)) : SameMap L M₁ M₂ f₁ f₂ := by
  refine ⟨Formula.iInf fun i => (Term.var (Sum.inl (g i))).equal (Term.var (Sum.inr i)),
    fun x y => ?_, fun x y => ?_⟩
  · simp only [Formula.realize_iInf, Formula.realize_equal, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, ← h₁]
    exact ⟨fun h => PairSort.injective₁ (funext h), fun h i => h ▸ rfl⟩
  · simp only [Formula.realize_iInf, Formula.realize_equal, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, ← h₂]
    exact ⟨fun h => PairSort.injective₂ (funext h), fun h i => h ▸ rfl⟩

theorem id : SameMap L M₁ M₂ (fun x : X₁ => x) fun x : X₂ => x :=
  of_coord (fun i => i) (fun _ _ => rfl) fun _ _ => rfl

end SameMap

/-- Substitution of a map into a predicate. -/
theorem SameFormula.comp {P₁ : Y₁ → Prop} {P₂ : Y₂ → Prop} {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂}
    (h : SameFormula L M₁ M₂ P₁ P₂) (hf : SameMap L M₁ M₂ f₁ f₂) :
    SameFormula L M₁ M₂ (fun x => P₁ (f₁ x)) fun x => P₂ (f₂ x) := by
  have h' : SameFormula L M₁ M₂ (fun p : X₁ × Y₁ => P₁ p.2) fun p : X₂ × Y₂ => P₂ p.2 := by
    obtain ⟨φ, hφ₁, hφ₂⟩ := h
    exact ⟨φ.relabel Sum.inr, fun p => (Formula.realize_relabel ..).trans (hφ₁ p.2),
      fun p => (Formula.realize_relabel ..).trans (hφ₂ p.2)⟩
  exact (SameFormula.exists (P₁ := fun x y => f₁ x = y ∧ P₁ y) (P₂ := fun x y => f₂ x = y ∧ P₂ y)
    (hf.graph.and h')).congr (fun x => by simp) fun x => by simp

namespace SameMap

theorem comp {g₁ : Y₁ → Z₁} {g₂ : Y₂ → Z₂} {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂}
    (hg : SameMap L M₁ M₂ g₁ g₂) (hf : SameMap L M₁ M₂ f₁ f₂) :
    SameMap L M₁ M₂ (fun x => g₁ (f₁ x)) fun x => g₂ (f₂ x) := by
  refine of_graph ?_
  have h : SameFormula L M₁ M₂ (fun p : (X₁ × Z₁) × Y₁ => f₁ p.1.1 = p.2 ∧ g₁ p.2 = p.1.2)
      fun p : (X₂ × Z₂) × Y₂ => f₂ p.1.1 = p.2 ∧ g₂ p.2 = p.1.2 := by
    refine .and (hf.graph.comp (f₁ := fun p : (X₁ × Z₁) × Y₁ => (p.1.1, p.2))
      (f₂ := fun p : (X₂ × Z₂) × Y₂ => (p.1.1, p.2))
      (of_coord (Sum.elim (fun i => .inl (.inl i)) .inr) ?_ ?_))
      (hg.graph.comp (f₁ := fun p : (X₁ × Z₁) × Y₁ => (p.2, p.1.2))
      (f₂ := fun p : (X₂ × Z₂) × Y₂ => (p.2, p.1.2))
      (of_coord (Sum.elim .inr fun i => .inl (.inr i)) ?_ ?_))
    all_goals
      rintro x (i | i) <;> rfl
  exact (SameFormula.exists (P₁ := fun p y => f₁ p.1 = y ∧ g₁ y = p.2)
    (P₂ := fun p y => f₂ p.1 = y ∧ g₂ y = p.2) h).congr (fun x => by simp) fun x => by simp

theorem fst {f₁ : X₁ → Y₁ × Z₁} {f₂ : X₂ → Y₂ × Z₂} (hf : SameMap L M₁ M₂ f₁ f₂) :
    SameMap L M₁ M₂ (fun x => (f₁ x).1) fun x => (f₂ x).1 :=
  (of_coord (f₁ := fun p : Y₁ × Z₁ => p.1) (f₂ := fun p : Y₂ × Z₂ => p.1) Sum.inl
    (fun _ _ => rfl) fun _ _ => rfl).comp hf

theorem snd {f₁ : X₁ → Y₁ × Z₁} {f₂ : X₂ → Y₂ × Z₂} (hf : SameMap L M₁ M₂ f₁ f₂) :
    SameMap L M₁ M₂ (fun x => (f₁ x).2) fun x => (f₂ x).2 :=
  (of_coord (f₁ := fun p : Y₁ × Z₁ => p.2) (f₂ := fun p : Y₂ × Z₂ => p.2) Sum.inr
    (fun _ _ => rfl) fun _ _ => rfl).comp hf

theorem apply {I : Type} [Finite I] {f₁ : X₁ → I → Y₁} {f₂ : X₂ → I → Y₂}
    (hf : SameMap L M₁ M₂ f₁ f₂) (i : I) :
    SameMap L M₁ M₂ (fun x => f₁ x i) fun x => f₂ x i :=
  (of_coord (f₁ := fun p : I → Y₁ => p i) (f₂ := fun p : I → Y₂ => p i) (Prod.mk i)
    (fun _ _ => rfl) fun _ _ => rfl).comp hf

end SameMap

/-- The equation between the values of two maps. -/
theorem SameFormula.eq {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} (hf : SameMap L M₁ M₂ f₁ f₂)
    (hg : SameMap L M₁ M₂ g₁ g₂) :
    SameFormula L M₁ M₂ (fun x => f₁ x = g₁ x) fun x => f₂ x = g₂ x :=
  (SameFormula.exists (P₁ := fun x y => f₁ x = y ∧ g₁ x = y) (P₂ := fun x y => f₂ x = y ∧ g₂ x = y)
    (hf.graph.and hg.graph)).congr (fun x => by simp [eq_comm]) fun x => by simp [eq_comm]

namespace SameMap

theorem prodMk {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂} {g₁ : X₁ → Z₁} {g₂ : X₂ → Z₂}
    (hf : SameMap L M₁ M₂ f₁ f₂) (hg : SameMap L M₁ M₂ g₁ g₂) :
    SameMap L M₁ M₂ (fun x => (f₁ x, g₁ x)) fun x => (f₂ x, g₂ x) := by
  refine of_graph ((SameFormula.and
    (.eq (f₁ := fun p : X₁ × (Y₁ × Z₁) => f₁ p.1) (f₂ := fun p : X₂ × (Y₂ × Z₂) => f₂ p.1)
      (hf.comp id.fst) id.snd.fst)
    (.eq (f₁ := fun p : X₁ × (Y₁ × Z₁) => g₁ p.1) (f₂ := fun p : X₂ × (Y₂ × Z₂) => g₂ p.1)
      (hg.comp id.fst) id.snd.snd)).congr (fun x => ?_) fun x => ?_)
  · exact Prod.mk_inj.symm
  · exact Prod.mk_inj.symm

theorem pi {I : Type} [Finite I] {f₁ : X₁ → I → Y₁} {f₂ : X₂ → I → Y₂}
    (hf : ∀ i, SameMap L M₁ M₂ (fun x => f₁ x i) fun x => f₂ x i) : SameMap L M₁ M₂ f₁ f₂ := by
  refine of_graph ((SameFormula.forall_finite fun i : I =>
    (SameFormula.eq (f₁ := fun p : X₁ × (I → Y₁) => f₁ p.1 i)
      (f₂ := fun p : X₂ × (I → Y₂) => f₂ p.1 i) ((hf i).comp id.fst) (id.snd.apply i))).congr
        (fun x => ?_) fun x => ?_)
  · exact funext_iff.symm
  · exact funext_iff.symm

end SameMap

/-- One step of the tactic `same_formula`. It can be extended with `macro_rules`. -/
syntax "same_formula_step" : tactic

macro_rules
  | `(tactic| same_formula_step) => `(tactic| first
    | assumption
    | exact SameFormula.const _
    | exact SameMap.id
    | apply SameMap.fst
    | apply SameMap.snd
    | apply SameMap.prodMk
    | apply SameMap.apply
    | apply SameFormula.and
    | apply SameFormula.or
    | apply SameFormula.iff
    | apply SameFormula.not
    | apply SameFormula.imp
    | apply SameFormula.exists
    | apply SameFormula.forall
    | (apply SameFormula.forall_finite; intro)
    | (apply SameFormula.exists_finite; intro)
    | apply SameFormula.eq)

/-- Shows that two predicates are expressed by the same formula. The tactic follows the form of the
predicates, and it uses the hypotheses. -/
macro "same_formula" : tactic => `(tactic| repeat' same_formula_step)

end FirstOrder.Language
