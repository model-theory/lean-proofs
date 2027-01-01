module

public import Formalized.Common.DefinableTactic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Typed
public import Foundation.FirstOrder.Arithmetic.HFS.Seq

/-!
# Relations and functions that are definable without parameters

Let `M` be a structure for the language `ℒₒᵣ` of arithmetic. We write relations between the elements
`v 0, v 1, …` of `M` as `P : (Fin n → M) → Prop`, and functions as `f : (Fin n → M) → M`.

* `FFL.FirstOrder.Arithmetic.DefPred P`: some formula without parameters defines `P`.
* `FFL.FirstOrder.Arithmetic.DefFun f`: some formula without parameters defines the graph of `f`.

The lemmas say that these notions are closed under connectives, quantifiers and composition, and
that the usual functions of a model of Peano arithmetic are definable. The tactic `show_definable`
puts them together (`Formalized.Common.DefinableTactic`). Definability with parameters is
`ℒₒᵣ-predicate P`; if `P` is a definable relation, then one can substitute parameters
(`DefPred.predicate`, `DefPred.relation`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

variable {M : Type*} [ORingStructure M] {n l : ℕ}

/-- The relation `P` is definable without parameters. -/
def DefPred (P : (Fin n → M) → Prop) : Prop :=
  ∃ φ : ArithmeticSemisentence n, ∀ v, M ⊧/v φ ↔ P v

/-- The function `f` is definable without parameters. -/
def DefFun (f : (Fin n → M) → M) : Prop :=
  ∃ φ : ArithmeticSemisentence (n + 1), ∀ y v, M ⊧/(y :> v) φ ↔ y = f v

/-! ### Connectives, quantifiers and composition -/

theorem DefPred.congr {P Q : (Fin n → M) → Prop} (h : DefPred P) (h' : ∀ v, P v ↔ Q v) :
    DefPred Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun v ↦ (hφ v).trans (h' v)⟩

@[definable_rule]
protected theorem DefPred.not {P : (Fin n → M) → Prop} (h : DefPred P) : DefPred fun v ↦ ¬P v := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨∼φ, fun v ↦ by simp [hφ]⟩

@[definable_rule]
protected theorem DefPred.and {P Q : (Fin n → M) → Prop} (h : DefPred P) (h' : DefPred Q) :
    DefPred fun v ↦ P v ∧ Q v := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ ⋏ ψ, fun v ↦ by simp [hφ, hψ]⟩

@[definable_rule]
protected theorem DefPred.or {P Q : (Fin n → M) → Prop} (h : DefPred P) (h' : DefPred Q) :
    DefPred fun v ↦ P v ∨ Q v :=
  (h.not.and h'.not).not.congr fun v ↦ by tauto

@[definable_rule]
protected theorem DefPred.imp {P Q : (Fin n → M) → Prop} (h : DefPred P) (h' : DefPred Q) :
    DefPred fun v ↦ P v → Q v :=
  (h.not.or h').congr fun v ↦ by tauto

@[definable_rule]
protected theorem DefPred.iff {P Q : (Fin n → M) → Prop} (h : DefPred P) (h' : DefPred Q) :
    DefPred fun v ↦ (P v ↔ Q v) :=
  ((h.imp h').and (h'.imp h)).congr fun v ↦ by tauto

@[definable_rule]
protected theorem DefPred.ex {P : M → (Fin n → M) → Prop}
    (h : DefPred fun v : Fin (n + 1) → M ↦ P (v 0) (v ∘ Fin.succ)) :
    DefPred fun v ↦ ∃ x, P x v := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨∃¹ φ, fun v ↦ ?_⟩
  simp only [Semiformula.eval_ex]
  exact exists_congr fun x ↦ (hφ (x :> v)).trans (by simp [Function.comp_def])

@[definable_rule]
protected theorem DefPred.all {P : M → (Fin n → M) → Prop}
    (h : DefPred fun v : Fin (n + 1) → M ↦ P (v 0) (v ∘ Fin.succ)) :
    DefPred fun v ↦ ∀ x, P x v :=
  (DefPred.ex (P := fun x v ↦ ¬P x v) h.not).not.congr fun v ↦ by push Not; rfl

@[definable_rule]
protected theorem DefPred.fall {P : Fin l → (Fin n → M) → Prop} (h : ∀ k, DefPred (P k)) :
    DefPred fun v ↦ ∀ k, P k v := by
  choose φ hφ using h
  exact ⟨Matrix.conj φ, fun v ↦ by simp [Matrix.conj_hom_prop, hφ]⟩

@[definable_rule]
protected theorem DefPred.fex {P : Fin l → (Fin n → M) → Prop} (h : ∀ k, DefPred (P k)) :
    DefPred fun v ↦ ∃ k, P k v :=
  (DefPred.fall fun k ↦ (h k).not).not.congr fun v ↦ by push Not; rfl

/-- Substitution of definable functions in a relation. -/
theorem DefPred.comp {P : (Fin l → M) → Prop} (h : DefPred P) {F : (Fin n → M) → Fin l → M}
    (hF : ∀ j, DefFun fun v ↦ F v j) : DefPred fun v ↦ P (F v) := by
  obtain ⟨χ, hχ⟩ := h
  choose ψ hψ using hF
  -- `e j = F v j` for all `j`, where `e` is the new tuple
  let C : ArithmeticSemisentence (n + l) := Matrix.conj fun j ↦
    ψ j ⇜ ((#(j.addCast n) : ClosedSemiterm ℒₒᵣ (n + l)) :> fun i ↦ #(i.addNat l))
  refine ⟨∃¹^[l] (C ⋏ (χ ⇜ fun i ↦ (#(i.addCast n) : ClosedSemiterm ℒₒᵣ (n + l)))),
    fun v ↦ ?_⟩
  rw [Semiformula.eval_exsItr]
  have h₁ (e : Fin l → M) : M ⊧/(Matrix.appendr e v) C ↔ e = F v := by
    have h₂ (j : Fin l) : M ⊧/(Matrix.appendr e v) (ψ j ⇜
        ((#(j.addCast n) : ClosedSemiterm ℒₒᵣ (n + l)) :> fun i ↦ #(i.addNat l))) ↔
          e j = F v j := by
      rw [Semiformula.eval_substs, ← hψ]
      refine iff_of_eq (congrArg (fun e ↦ M ⊧/e (ψ j)) (funext fun i ↦ ?_))
      cases i using Fin.cases <;> simp
    simp only [C, Matrix.conj_hom_prop, h₂]
    exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
  have h₂ (e : Fin l → M) : M ⊧/(Matrix.appendr e v)
      (χ ⇜ fun i ↦ (#(i.addCast n) : ClosedSemiterm ℒₒᵣ (n + l))) ↔ M ⊧/e χ := by
    rw [Semiformula.eval_substs]
    refine iff_of_eq (congrArg (fun e ↦ M ⊧/e χ) (funext fun i ↦ ?_))
    simp
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, h₁, h₂,
    exists_eq_left, hχ]

theorem DefFun.graph {f : (Fin n → M) → M}
    (h : DefPred fun w : Fin (n + 1) → M ↦ w 0 = f (w ∘ Fin.succ)) : DefFun f := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun y v ↦ (hφ _).trans (by simp [Function.comp_def])⟩

theorem DefFun.toPred {f : (Fin n → M) → M} (h : DefFun f) :
    DefPred fun w : Fin (n + 1) → M ↦ w 0 = f (w ∘ Fin.succ) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, fun w ↦ ?_⟩
  refine Iff.trans ?_ (hφ (w 0) (w ∘ Fin.succ))
  refine iff_of_eq (congrArg (fun e ↦ M ⊧/e φ) (funext fun i ↦ ?_))
  cases i using Fin.cases <;> simp

theorem DefFun.congr {f g : (Fin n → M) → M} (h : DefFun f) (h' : ∀ v, f v = g v) : DefFun g :=
  funext h' ▸ h

/-- The variable with the number `i`. -/
@[definable_rule]
protected theorem DefFun.proj (i : Fin n) : DefFun fun v : Fin n → M ↦ v i :=
  ⟨“!!(#0) = !!(#i.succ)”, fun y v ↦ by simp⟩

/-- Substitution of definable functions in a function. -/
theorem DefFun.comp {f : (Fin l → M) → M} (h : DefFun f) {F : (Fin n → M) → Fin l → M}
    (hF : ∀ j, DefFun fun v ↦ F v j) : DefFun fun v ↦ f (F v) := by
  refine DefFun.graph ((h.toPred.comp (F := fun w : Fin (n + 1) → M ↦ w 0 :> F (w ∘ Fin.succ))
    fun j ↦ ?_).congr fun w ↦ by simp [Function.comp_def])
  cases j using Fin.cases with
  | zero => simpa using DefFun.proj (M := M) (0 : Fin (n + 1))
  | succ j =>
    simp only [Matrix.cons_val_succ]
    -- a function that does not use the first variable
    obtain ⟨ψ, hψ⟩ := hF j
    refine ⟨ψ ⇜ (#0 :> fun i ↦ #i.succ.succ), fun y w ↦ ?_⟩
    rw [Semiformula.eval_substs, ← hψ]
    refine iff_of_eq (congrArg (fun e ↦ M ⊧/e ψ) (funext fun i ↦ ?_))
    cases i using Fin.cases <;> simp

/-- A definable function, read as a function that does not use the first variable. -/
theorem DefFun.lift {f : (Fin n → M) → M} (hf : DefFun f) :
    DefFun fun v : Fin (n + 1) → M ↦ f (v ∘ Fin.succ) :=
  hf.comp (F := fun v : Fin (n + 1) → M ↦ v ∘ Fin.succ) fun j ↦ .proj j.succ

/-! The entries of a tuple `![a, b, …]` are treated one after the other. -/

@[definable_rule]
protected theorem DefFun.vecCons {f : (Fin n → M) → M} {F : (Fin n → M) → Fin l → M} (hf : DefFun f)
    (hF : ∀ j, DefFun fun v ↦ F v j) (j : Fin (l + 1)) : DefFun fun v ↦ (f v :> F v) j := by
  cases j using Fin.cases with
  | zero => simpa using hf
  | succ j => simpa using hF j

@[definable_rule]
protected theorem DefFun.vecEmpty (j : Fin 0) : DefFun fun _ : Fin n → M ↦ (![] : Fin 0 → M) j :=
  j.elim0

theorem DefFun.app₁ {f : M → M} (h : DefFun fun v : Fin 1 → M ↦ f (v 0)) {F : (Fin n → M) → M}
    (hF : DefFun F) : DefFun fun v ↦ f (F v) :=
  h.comp (F := fun v ↦ ![F v]) (.vecCons hF .vecEmpty)

theorem DefFun.app₂ {f : M → M → M} (h : DefFun fun v : Fin 2 → M ↦ f (v 0) (v 1))
    {F G : (Fin n → M) → M} (hF : DefFun F) (hG : DefFun G) : DefFun fun v ↦ f (F v) (G v) :=
  h.comp (F := fun v ↦ ![F v, G v]) (.vecCons hF (.vecCons hG .vecEmpty))

theorem DefPred.app₁ {P : M → Prop} (h : DefPred fun v : Fin 1 → M ↦ P (v 0))
    {F : (Fin n → M) → M} (hF : DefFun F) : DefPred fun v ↦ P (F v) :=
  h.comp (F := fun v ↦ ![F v]) (.vecCons hF .vecEmpty)

theorem DefPred.app₂ {P : M → M → Prop} (h : DefPred fun v : Fin 2 → M ↦ P (v 0) (v 1))
    {F G : (Fin n → M) → M} (hF : DefFun F) (hG : DefFun G) : DefPred fun v ↦ P (F v) (G v) :=
  h.comp (F := fun v ↦ ![F v, G v]) (.vecCons hF (.vecCons hG .vecEmpty))

/-- A formula defines a relation, also after the substitution of definable functions. -/
@[definable_rule]
protected theorem DefPred.eval (φ : ArithmeticSemisentence l) {F : (Fin n → M) → Fin l → M}
    (hF : ∀ j, DefFun fun v ↦ F v j) : DefPred fun v ↦ M ⊧/(F v) φ :=
  DefPred.comp (P := fun v ↦ M ⊧/v φ) ⟨φ, fun _ ↦ Iff.rfl⟩ hF

@[definable_rule]
protected theorem DefPred.eq {f g : (Fin n → M) → M} (hf : DefFun f) (hg : DefFun g) :
    DefPred fun v ↦ f v = g v :=
  .app₂ (P := fun x y ↦ x = y) ⟨“x y. x = y”, fun v ↦ by simp⟩ hf hg

@[definable_rule]
protected theorem DefPred.ne {f g : (Fin n → M) → M} (hf : DefFun f) (hg : DefFun g) :
    DefPred fun v ↦ f v ≠ g v :=
  (DefPred.eq hf hg).not

@[definable_rule]
protected theorem DefPred.lt {f g : (Fin n → M) → M} (hf : DefFun f) (hg : DefFun g) :
    DefPred fun v ↦ f v < g v :=
  .app₂ (P := fun x y ↦ x < y) ⟨“x y. x < y”, fun v ↦ by simp⟩ hf hg

@[definable_rule]
protected theorem DefFun.ite {P : (Fin n → M) → Prop} [∀ v, Decidable (P v)] {f g : (Fin n → M) → M}
    (hP : DefPred P) (hf : DefFun f) (hg : DefFun g) :
    DefFun fun v ↦ if P v then f v else g v := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hf
  obtain ⟨θ, hθ⟩ := hg
  refine ⟨((φ ⇜ fun i ↦ #i.succ) ⋏ ψ) ⋎ (∼(φ ⇜ fun i ↦ #i.succ) ⋏ θ), fun y v ↦ ?_⟩
  have h : M ⊧/(y :> v) (φ ⇜ fun i ↦ #i.succ : ArithmeticSemisentence (n + 1)) ↔ P v := by
    rw [← hφ]
    simp [Semiformula.eval_substs, Function.comp_def]
  simp only [LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.or_eq,
    LogicalConnective.Prop.and_eq, LogicalConnective.Prop.neg_eq, h, hψ, hθ]
  by_cases hv : P v <;> simp [hv]

/-! ### Parameters -/

/-- A definable relation defines a set, if we put in parameters for all variables but one. -/
theorem DefPred.predicate {P : (Fin (n + 1) → M) → Prop} (hP : DefPred P) (p : Fin n → M) :
    ℒₒᵣ-predicate fun x ↦ P (x :> p) := by
  obtain ⟨φ, hφ⟩ := hP
  refine ⟨(Rewriting.emb φ : Semiformula ℒₒᵣ M (n + 1)) ⇜ (#0 :> fun i ↦ &(p i)), fun v ↦ ?_⟩
  refine Iff.trans ?_ (hφ (v 0 :> p))
  simp only [Semiformula.eval_substs, Semiformula.eval_emb]
  refine iff_of_eq (congrArg (fun e ↦ M ⊧/e φ) (funext fun i ↦ ?_))
  cases i using Fin.cases <;> simp

/-- A definable relation gives a relation between two elements, if we put in parameters for the
other variables. -/
theorem DefPred.relation {P : (Fin (n + 2) → M) → Prop} (hP : DefPred P) (p : Fin n → M) :
    ℒₒᵣ-relation fun x y ↦ P (x :> y :> p) := by
  obtain ⟨φ, hφ⟩ := hP
  refine ⟨(Rewriting.emb φ : Semiformula ℒₒᵣ M (n + 2)) ⇜ (#0 :> #1 :> fun i ↦ &(p i)),
    fun v ↦ ?_⟩
  refine Iff.trans ?_ (hφ (v 0 :> v 1 :> p))
  simp only [Semiformula.eval_substs, Semiformula.eval_emb]
  refine iff_of_eq (congrArg (fun e ↦ M ⊧/e φ) (funext fun i ↦ ?_))
  cases i using Fin.cases with
  | zero => simp
  | succ i => cases i using Fin.cases <;> simp

/-! ### The functions of arithmetic -/

section PA

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

@[definable_rule]
protected theorem DefFun.natCast (k : ℕ) : DefFun fun _ : Fin n → M ↦ (k : M) :=
  ⟨“y. y = ↑k” ⇜ ![#0], fun y v ↦ by simp [numeral_eq_natCast]⟩

@[definable_rule]
protected theorem DefFun.zero : DefFun fun _ : Fin n → M ↦ (0 : M) := by
  simpa using DefFun.natCast 0

@[definable_rule]
protected theorem DefFun.one : DefFun fun _ : Fin n → M ↦ (1 : M) := by simpa using DefFun.natCast 1

@[definable_rule]
protected theorem DefFun.ofNat (k : ℕ) [k.AtLeastTwo] :
    DefFun fun _ : Fin n → M ↦ (ofNat(k) : M) := by
  simpa using DefFun.natCast (M := M) (n := n) (ofNat(k))

variable {f g : (Fin n → M) → M} (hf : DefFun f) (hg : DefFun g)

include hf

@[definable_rule]
protected theorem DefFun.pi₁ : DefFun fun v ↦ π₁ (f v) :=
  .app₁ (f := fun x ↦ π₁ x) ⟨“y a. !pi₁Def y a”, fun y v ↦ by simp⟩ hf

@[definable_rule]
protected theorem DefFun.pi₂ : DefFun fun v ↦ π₂ (f v) :=
  .app₁ (f := fun x ↦ π₂ x) ⟨“y a. !pi₂Def y a”, fun y v ↦ by simp⟩ hf

@[definable_rule]
protected theorem DefFun.exp : DefFun fun v ↦ Exp.exp (f v) :=
  .app₁ (f := fun x ↦ Exp.exp x) ⟨“y a. !expDef y a”, fun y v ↦ by simp⟩ hf

@[definable_rule]
protected theorem DefFun.lh : DefFun fun v ↦ lh (f v) :=
  .app₁ (f := fun x ↦ Arithmetic.lh x) ⟨“y a. !lhDef y a”, fun y v ↦ by simp⟩ hf

@[definable_rule]
protected theorem DefFun.len : DefFun fun v ↦ len (f v) :=
  .app₁ (f := fun x ↦ Arithmetic.len x) ⟨“y a. !lenDef y a”, fun y v ↦ by simp⟩ hf

@[definable_rule]
protected theorem DefPred.seq : DefPred fun v ↦ Seq (f v) :=
  .app₁ (P := fun x ↦ Seq x) ⟨“s. !seqDef s”, fun v ↦ by simp⟩ hf

include hg

@[definable_rule]
protected theorem DefPred.le : DefPred fun v ↦ f v ≤ g v :=
  .app₂ (P := fun x y ↦ x ≤ y) ⟨“x y. x ≤ y”, fun v ↦ by simp⟩ hf hg

@[definable_rule]
protected theorem DefPred.mem : DefPred fun v ↦ f v ∈ g v :=
  .app₂ (P := fun x y ↦ x ∈ y) ⟨“x y. x ∈ y”, fun v ↦ by simp⟩ hf hg

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[definable_rule]
protected theorem DefFun.add : DefFun fun v ↦ f v + g v :=
  .app₂ (f := fun x y ↦ x + y) ⟨“y a b. y = a + b”, fun y v ↦ by simp⟩ hf hg

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[definable_rule]
protected theorem DefFun.mul : DefFun fun v ↦ f v * g v :=
  .app₂ (f := fun x y ↦ x * y) ⟨“y a b. y = a * b”, fun y v ↦ by simp⟩ hf hg

@[definable_rule]
protected theorem DefFun.pair : DefFun fun v ↦ ⟪f v, g v⟫ :=
  .app₂ (f := fun x y ↦ ⟪x, y⟫) ⟨“y a b. !pairDef y a b”, fun y v ↦ by simp⟩ hf hg

@[definable_rule]
protected theorem DefFun.znth : DefFun fun v ↦ znth (f v) (g v) :=
  .app₂ (f := fun x y ↦ Arithmetic.znth x y) ⟨“y a b. !znthDef y a b”, fun y v ↦ by simp⟩ hf hg

@[definable_rule]
protected theorem DefFun.nth : DefFun fun v ↦ nth (f v) (g v) :=
  .app₂ (f := fun x y ↦ Arithmetic.nth x y) ⟨“y a b. !nthDef y a b”, fun y v ↦ by simp⟩ hf hg

@[definable_rule]
protected theorem DefFun.adjoin : DefFun fun v ↦ f v ∷ g v :=
  .app₂ (f := fun x y ↦ x ∷ y) ⟨“y a b. !adjoinDef y a b”, fun y v ↦ by simp⟩ hf hg

@[definable_rule]
protected theorem DefFun.seqCons : DefFun fun v ↦ f v ⁀' g v :=
  .app₂ (f := fun x y ↦ x ⁀' y) ⟨“y s x. !seqConsDef y s x”, fun y v ↦ by simp⟩ hf hg

omit hf hg

/-- The code of a tuple is definable from its entries. -/
@[definable_rule]
protected theorem DefFun.matrixToVec : ∀ {l : ℕ} {F : (Fin n → M) → Fin l → M},
    (∀ j, DefFun fun v ↦ F v j) → DefFun fun v ↦ matrixToVec (F v)
  | 0, F, _ => by simpa using DefFun.zero (M := M) (n := n)
  | l + 1, F, h => by
    simp only [matrixToVec_succ]
    exact (h 0).adjoin (DefFun.matrixToVec (F := fun v ↦ F v ∘ Fin.succ) fun j ↦ h j.succ)

end PA

end FFL.FirstOrder.Arithmetic
