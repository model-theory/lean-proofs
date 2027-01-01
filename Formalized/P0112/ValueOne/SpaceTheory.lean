module

public import Formalized.Common.UniformlyDefinable
public import Formalized.P0112.ValueOne.LinearAlgebra
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.Algebra.Group.MinimalAxioms
import Formalized.Common.ElementarilyEquivalentTuples

/-!
# The theory of a vector space with a marked independent set

The language has a constant `0`, a binary function `+` and a unary predicate for a marked set. The
structure `P0112.Space.Std` is a vector space over the field with two elements with a basis that is
divided into two infinite parts; the elements of the first part are marked. Let
`P0112.Space.theory` be its complete theory.

* `P0112.Space.exists_compat`: every model of the theory is a vector space over the field with two
  elements.
* `P0112.Space.IsSum`: the element `x` is the sum of `n` different marked elements. This property is
  defined by one formula in all models (`P0112.Space.uniformlyDefinable_isSum`).
* `P0112.Space.indep_marked`: the marked set of a model is linearly independent.
* `P0112.Space.exists_seq`: an elementary extension of `Std` contains infinitely many elements that
  are linearly independent modulo the span of the marked set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Set Submodule

namespace P0112.Space

/-- The function symbols: a constant and a binary function. -/
inductive Func : ℕ → Type
  | zero : Func 0
  | add : Func 2

/-- The relation symbols: one unary predicate. -/
inductive Rel : ℕ → Type
  | marked : Rel 1

/-- The language of groups with a unary predicate. -/
def lang : Language.{0, 0} := ⟨Func, Rel⟩

/-- A vector space over the field with two elements with the basis `ℕ ⊕ ℕ`. -/
abbrev Std : Type := (ℕ ⊕ ℕ) →₀ ZMod 2

/-- The symbols of the language in the structure `Std`. The marked elements are the basis vectors
that belong to the first copy of `ℕ`. -/
noncomputable instance instStructureStd : lang.Structure Std where
  funMap := fun {_} f => match f with
    | .zero => fun _ => 0
    | .add => fun v => v 0 + v 1
  RelMap := fun {_} r => match r with
    | .marked => fun v => ∃ i : ℕ, v 0 = Finsupp.single (Sum.inl i) 1

/-- The complete theory of the structure `Std`. -/
noncomputable def theory : lang.Theory := lang.completeTheory Std

/-- The marked set. -/
def marked (V : Type) [lang.Structure V] : Set V := {x | RelMap (L := lang) Rel.marked ![x]}

/-- The symbols of the language denote the operations of the vector space `V`. -/
class Compat (V : Type) [lang.Structure V] [AddCommGroup V] [Module (ZMod 2) V] : Prop where
  funMap_zero (v : Fin 0 → V) : funMap (L := lang) Func.zero v = 0
  funMap_add (v : Fin 2 → V) : funMap (L := lang) Func.add v = v 0 + v 1

instance : Compat Std := ⟨fun _ => rfl, fun _ => rfl⟩

theorem mem_marked_std {x : Std} : x ∈ marked Std ↔ ∃ i : ℕ, x = Finsupp.single (Sum.inl i) 1 :=
  Iff.rfl

/-! ### Terms -/

section Terms

variable {α : Type}

/-- The term `0`. -/
def zeroTerm : lang.Term α := Term.func (L := lang) Func.zero ![]

/-- The term `s + t`. -/
def addTerm (s t : lang.Term α) : lang.Term α := Term.func (L := lang) Func.add ![s, t]

/-- The sum of the variables in a list. -/
def sumTerm (l : List α) : lang.Term α := l.foldr (fun a t => addTerm (.var a) t) zeroTerm

variable {V : Type} [lang.Structure V] [AddCommGroup V] [Module (ZMod 2) V] [Compat V]

@[simp]
theorem realize_zeroTerm (v : α → V) : (zeroTerm : lang.Term α).realize v = 0 :=
  Compat.funMap_zero _

@[simp]
theorem realize_addTerm (s t : lang.Term α) (v : α → V) :
    (addTerm s t).realize v = s.realize v + t.realize v :=
  (Compat.funMap_add _).trans (by simp)

@[simp]
theorem realize_sumTerm (l : List α) (v : α → V) : (sumTerm l).realize v = (l.map v).sum := by
  induction l with
  | nil => simp [sumTerm]
  | cons a l ih =>
    rw [sumTerm, List.foldr_cons, realize_addTerm, ← sumTerm, ih]
    simp

end Terms

/-! ### Sums of marked elements -/

section IsSum

variable {V : Type} [lang.Structure V]

/-- The element `x` is the sum of `n` different marked elements. -/
def IsSum (n : ℕ) (x : V) : Prop :=
  ∃ g : Fin n → V, Function.Injective g ∧ (∀ i, g i ∈ marked V) ∧
    x = (sumTerm (List.finRange n)).realize g

theorem isSum_iff [AddCommGroup V] [Module (ZMod 2) V] [Compat V] {n : ℕ} {x : V} :
    IsSum n x ↔ ∃ s : Finset V, ↑s ⊆ marked V ∧ s.card = n ∧ ∑ y ∈ s, y = x := by
  classical
  have key (g : Fin n → V) : (sumTerm (List.finRange n)).realize g = ∑ i, g i := by
    rw [realize_sumTerm, Fin.sum_univ_def]
  constructor
  · rintro ⟨g, hg, hg', rfl⟩
    refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
    · rw [Finset.coe_image]
      rintro _ ⟨i, -, rfl⟩
      exact hg' i
    · rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
    · rw [key, Finset.sum_image fun _ _ _ _ h => hg h]
  · rintro ⟨s, hs, rfl, rfl⟩
    refine ⟨fun i => s.equivFin.symm i, fun i j h => ?_, fun i => hs (s.equivFin.symm i).2, ?_⟩
    · exact s.equivFin.symm.injective (Subtype.ext h)
    · rw [key, Equiv.sum_comp s.equivFin.symm (fun y : s => (y : V)),
        Finset.sum_coe_sort s fun y => y]

theorem uniformlyDefinable_isSum {α : Type} (n : ℕ) (t : lang.Term α) :
    theory.UniformlyDefinable fun (V : Theory.ModelType.{0, 0, 0} theory) (v : α → V) =>
      IsSum n (t.realize v) := by
  have h₁ : theory.UniformlyDefinable
      fun (V : Theory.ModelType.{0, 0, 0} theory) (w : α ⊕ Fin n → V) =>
        ∀ i j : Fin n, (Term.var (L := lang) (Sum.inr i : α ⊕ Fin n)).realize w =
          (Term.var (L := lang) (Sum.inr j : α ⊕ Fin n)).realize w → i = j :=
    .forall_finite fun i => .forall_finite fun j => (Theory.UniformlyDefinable.term_eq _ _ _).imp
      (Theory.UniformlyDefinable.const _ _)
  have h₂ : theory.UniformlyDefinable
      fun (V : Theory.ModelType.{0, 0, 0} theory) (w : α ⊕ Fin n → V) =>
        ∀ i : Fin n, RelMap (L := lang) Rel.marked fun k : Fin 1 =>
          ((fun _ => .var (Sum.inr i)) k : lang.Term (α ⊕ Fin n)).realize w :=
    .forall_finite fun i => .rel _ _ _
  have h₃ := Theory.UniformlyDefinable.term_eq theory (t.relabel Sum.inl : lang.Term (α ⊕ Fin n))
    ((sumTerm (List.finRange n)).relabel Sum.inr)
  refine (h₁.and (h₂.and h₃)).exists_tuple.congr fun V v => exists_congr fun g => ?_
  refine and_congr Iff.rfl (and_congr (forall_congr' fun i => ?_) ?_)
  · rw [marked, mem_ofPred_eq]
    congr!
    simp
  · rw [Term.realize_relabel, Term.realize_relabel, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- A formula that says that `x` is the sum of `n` different marked elements. -/
theorem exists_formula_isSum (n : ℕ) : ∃ φ : lang.Formula (Fin 1),
    ∀ (V : Type) [lang.Structure V] [Nonempty V] [V ⊨ theory] (x : V),
      φ.Realize (fun _ => x) ↔ IsSum n x := by
  obtain ⟨φ, hφ⟩ := uniformlyDefinable_isSum n (.var (0 : Fin 1))
  exact ⟨φ, fun V _ _ _ x => hφ (.of theory V) fun _ => x⟩

theorem isSum_map_iff {V W : Type} [lang.Structure V] [lang.Structure W] [Nonempty V]
    [V ⊨ theory] (f : V ↪ₑ[lang] W) {n : ℕ} {x : V} : IsSum n (f x) ↔ IsSum n x := by
  have : Nonempty W := Nonempty.map f inferInstance
  have : W ⊨ theory := (f.theory_model_iff theory).1 inferInstance
  obtain ⟨φ, hφ⟩ := exists_formula_isSum n
  rw [← hφ, ← hφ, ← f.map_formula φ fun _ => x]
  rfl

end IsSum

/-! ### The models are vector spaces -/

section Models

variable (V : Type) [lang.Structure V] [Nonempty V] [V ⊨ theory]

instance : Std ⊨ theory := inferInstanceAs (Std ⊨ lang.completeTheory Std)

theorem elementarilyEquivalent_std : Std ≅[lang] V :=
  have : V ⊨ lang.completeTheory Std := ‹V ⊨ theory›
  (completeTheory.isComplete lang Std).models_elementarily_equivalent Std V

variable {V} in
/-- An equation that holds in `Std` holds in all models. -/
theorem realize_eq_of_std {n : ℕ} (s t : lang.Term (Fin n))
    (h : ∀ d : Fin n → Std, s.realize d = t.realize d) (v : Fin n → V) :
    s.realize v = t.realize v := by
  obtain ⟨d, hd⟩ := (elementarilyEquivalent_std V).exists_forall_realize_iff
    (fun _ : Unit => s.equal t) v
  exact (Formula.realize_equal ..).1 ((hd ()).1 ((Formula.realize_equal ..).2 (h d)))

/-- Every model of the theory is a vector space over the field with two elements. -/
theorem exists_compat :
    ∃ (_ : AddCommGroup V) (_ : Module (ZMod 2) V), Compat V := by
  let _ : Add V := ⟨fun x y => funMap (L := lang) Func.add ![x, y]⟩
  let _ : Zero V := ⟨funMap (L := lang) Func.zero ![]⟩
  let _ : Neg V := ⟨fun x => x⟩
  have hz (v : Fin 3 → V) : (zeroTerm : lang.Term (Fin 3)).realize v = 0 := by
    change funMap _ _ = funMap _ _
    congr!
  have ha (s t : lang.Term (Fin 3)) (v : Fin 3 → V) :
      (addTerm s t).realize v = s.realize v + t.realize v := by
    change funMap _ _ = funMap _ _
    congr 1
    ext i
    fin_cases i <;> rfl
  have h₁ (x y z : V) : x + y + z = x + (y + z) := by
    have := realize_eq_of_std (V := V) (addTerm (addTerm (.var 0) (.var 1)) (.var 2))
      (addTerm (.var 0) (addTerm (.var 1) (.var 2))) (fun d => by simp [add_assoc]) ![x, y, z]
    simp only [ha, Term.realize_var] at this
    exact this
  have h₂ (x : V) : 0 + x = x := by
    have := realize_eq_of_std (V := V) (addTerm zeroTerm (.var (0 : Fin 3))) (.var 0)
      (fun d => by simp) ![x, x, x]
    simp only [ha, hz, Term.realize_var] at this
    exact this
  have h₃ (x : V) : x + x = 0 := by
    have := realize_eq_of_std (V := V) (addTerm (.var (0 : Fin 3)) (.var 0)) zeroTerm
      (fun d => by simp [ZModModule.add_self]) ![x, x, x]
    simp only [ha, hz, Term.realize_var] at this
    exact this
  have h₄ (x y : V) : x + y = y + x := by
    have := realize_eq_of_std (V := V) (addTerm (.var (0 : Fin 3)) (.var 1))
      (addTerm (.var 1) (.var 0)) (fun d => by simp [add_comm]) ![x, y, y]
    simp only [ha, Term.realize_var] at this
    exact this
  let G : AddCommGroup V := { AddGroup.ofLeftAxioms h₁ h₂ h₃ with add_comm := h₄ }
  let m : Module (ZMod 2) V := AddCommGroup.zmodModule fun x => by
    rw [two_nsmul]
    exact h₃ x
  refine ⟨G, m, fun v => ?_, fun v => ?_⟩
  · change funMap _ _ = funMap _ _
    congr!
  · change funMap _ _ = funMap _ _
    congr 1
    ext i
    fin_cases i <;> rfl

/-- In the structure `Std` the span of the marked set does not meet the second part of the
basis. -/
theorem apply_inr_eq_zero {x : Std} (hx : x ∈ span (ZMod 2) (marked Std)) (i : ℕ) :
    x (Sum.inr i) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j, rfl⟩ := h
    simp
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

theorem indep_marked_std : Indep (marked Std) := by
  intro s hs h
  by_contra hne
  obtain ⟨y, hy⟩ := Finset.ne_empty_iff_nonempty.1 hne
  obtain ⟨i, rfl⟩ := hs hy
  have := congrArg (fun z : Std => z (Sum.inl i)) h
  rw [sum_apply, Finset.sum_eq_single_of_mem _ hy] at this
  · simp at this
  · intro z hz hne
    obtain ⟨j, rfl⟩ := hs hz
    have : j ≠ i := fun h => hne (h ▸ rfl)
    simp [this]

/-- The marked set of a model is linearly independent. -/
theorem indep_marked [AddCommGroup V] [Module (ZMod 2) V] [Compat V] : Indep (marked V) := by
  intro s hs h
  by_contra hne
  have h₁ : IsSum s.card (0 : V) := isSum_iff.2 ⟨s, hs, rfl, h⟩
  obtain ⟨φ, hφ⟩ := exists_formula_isSum s.card
  obtain ⟨d, hd⟩ := (elementarilyEquivalent_std V).exists_forall_realize_iff
    (fun b : Bool => bif b then φ else (Term.var (0 : Fin 1)).equal zeroTerm) fun _ => (0 : V)
  have hd₁ : d = fun _ => 0 := by
    have := (hd false).2 ((Formula.realize_equal ..).2 (by simp))
    ext1 i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simpa using (Formula.realize_equal ..).1 this
  have hd₂ : φ.Realize d := (hd true).2 ((hφ V 0).2 h₁)
  rw [hd₁, hφ Std 0] at hd₂
  obtain ⟨t, ht, hts, ht₀⟩ := isSum_iff.1 hd₂
  have := indep_marked_std t ht ht₀
  subst this
  exact hne (Finset.card_eq_zero.1 hts.symm)

end Models

/-! ### Elementary extensions -/

section Extension

variable {V W : Type} [lang.Structure V] [AddCommGroup V] [Module (ZMod 2) V] [Compat V]
  [lang.Structure W] [AddCommGroup W] [Module (ZMod 2) W] [Compat W]

theorem map_add (f : V ↪ₑ[lang] W) (x y : V) : f (x + y) = f x + f y := by
  have := f.toEmbedding.map_fun (L := lang) Func.add ![x, y]
  rw [Compat.funMap_add, Compat.funMap_add] at this
  simpa using this

omit [AddCommGroup V] [Module (ZMod 2) V] [Compat V] [AddCommGroup W] [Module (ZMod 2) W]
  [Compat W] in
theorem map_mem_marked_iff (f : V ↪ₑ[lang] W) {x : V} : f x ∈ marked W ↔ x ∈ marked V := by
  refine Iff.trans ?_ (f.map_rel (L := lang) Rel.marked ![x])
  rw [marked, mem_ofPred_eq]
  congr!
  ext i
  rw [Subsingleton.elim i 0]
  rfl

theorem mem_span_marked_iff {x : V} : x ∈ span (ZMod 2) (marked V) ↔ ∃ n, IsSum n x := by
  rw [mem_span_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    exact ⟨_, isSum_iff.2 ⟨s, hs, rfl, hx⟩⟩
  · rintro ⟨n, h⟩
    obtain ⟨s, hs, -, hx⟩ := isSum_iff.1 h
    exact ⟨s, hs, hx⟩

theorem map_mem_span_marked_iff [Nonempty V] [V ⊨ theory] (f : V ↪ₑ[lang] W) {x : V} :
    f x ∈ span (ZMod 2) (marked W) ↔ x ∈ span (ZMod 2) (marked V) := by
  simp only [mem_span_marked_iff, isSum_map_iff]

/-- An elementary embedding as a linear map. -/
def linearMap (f : V ↪ₑ[lang] W) : V →ₗ[ZMod 2] W :=
  (AddMonoidHom.mk' f (map_add f)).toZModLinearMap 2

@[simp]
theorem linearMap_apply (f : V ↪ₑ[lang] W) (x : V) : linearMap f x = f x := rfl

theorem map_mem_span_union_iff [Nonempty V] [V ⊨ theory] (f : V ↪ₑ[lang] W) {X : Set V} {x : V} :
    f x ∈ span (ZMod 2) (f '' X ∪ marked W) ↔ x ∈ span (ZMod 2) (X ∪ marked V) := by
  have key : span (ZMod 2) (f '' X) = (span (ZMod 2) X).map (linearMap f) := by
    rw [map_span]
    rfl
  rw [span_union, span_union, mem_sup, mem_sup, key]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, m, hm, h⟩
    refine ⟨u, hu, x - u, ?_, by abel⟩
    rw [← map_mem_span_marked_iff f, ← linearMap_apply, map_sub, linearMap_apply, ← h]
    simpa using hm
  · rintro ⟨u, hu, m, hm, rfl⟩
    exact ⟨f u, ⟨u, hu, rfl⟩, f m, (map_mem_span_marked_iff f).2 hm, (map_add f u m).symm⟩

/-- An elementary extension of `Std` contains infinitely many elements that are linearly independent
modulo the span of the marked set. -/
theorem exists_seq (ι : Std ↪ₑ[lang] W) : ∃ g : ℕ → W,
    (∀ i, g i ∉ span (ZMod 2) (marked W)) ∧
      ∀ i j, i ≠ j → g i + g j ∉ span (ZMod 2) (marked W) := by
  refine ⟨fun i => ι (Finsupp.single (Sum.inr i) 1), fun i h => ?_, fun i j hij h => ?_⟩
  · rw [map_mem_span_marked_iff] at h
    simpa using apply_inr_eq_zero h i
  · rw [← map_add, map_mem_span_marked_iff] at h
    simpa [hij.symm] using apply_inr_eq_zero h i

end Extension

end P0112.Space
