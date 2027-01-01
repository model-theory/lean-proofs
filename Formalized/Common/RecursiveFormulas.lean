module

public import Formalized.Common.PeanoCoding
public import Formalized.Common.EnumerableTypes
public import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding

/-!
# Recursive sequences of formulas

A model `M` of arithmetic is recursively saturated if it realizes every recursive set of formulas
with finitely many parameters that is finitely satisfied in `M`. In applications the formulas form a
sequence `φ₀, φ₁, …`, and it is clear that this sequence is recursive, because `φₘ` is put together
in the same way for all `m`. This file makes such arguments short.

* `RecPred R`: the relations `R 0, R 1, …` are defined by a recursive sequence of formulas without
  parameters. `RecFun f` says the same about functions.
* The lemmas say that these notions are closed under connectives, quantifiers and composition. The
  tactic `show_definable` puts them together.
* `RecFun.natCast`: the number `m` itself, as an element of `M`.
* `RecPred.nthFormula`: the sequence of all formulas.
* `RecPred.ball`: the conjunction of the relations with the numbers `0, …, m`.
* `exists_forall_of_recPred`: in a recursively saturated model, some element satisfies all the
  relations of a recursive sequence, if finitely many can always be satisfied.
* `exists_table_of_recPred`: one element codes the truth values of all relations of a recursive
  sequence on a bounded interval.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

variable {n l : ℕ}

/-! ### Computable operations on formulas -/

theorem computable_neg : Computable fun φ : ArithmeticSemisentence n ↦ ∼φ := by
  have h : Computable fun x : ℕ ↦ (neg ℒₒᵣ x : ℕ) := computable_iff_sigma1.mpr (by definability)
  refine Computable.encode_iff.mp ((h.comp Computable.encode).of_eq fun χ ↦ ?_)
  rw [← Sentence.quote_eq_encode_nat, ← Sentence.quote_eq_encode_nat, quote_neg_sentence]

theorem computable_and : Computable₂ fun φ ψ : ArithmeticSemisentence n ↦ φ ⋏ ψ := by
  have h : Computable₂ fun x y : ℕ ↦ (x ^⋏ y : ℕ) := computable₂_iff_sigma1.mpr (by definability)
  refine Computable.encode_iff.mp ((h.comp (Computable.encode.comp .fst)
    (Computable.encode.comp .snd)).of_eq fun p ↦ ?_)
  rw [← Sentence.quote_eq_encode_nat, ← Sentence.quote_eq_encode_nat,
    ← Sentence.quote_eq_encode_nat, Sentence.quote_and]

theorem computable_exs : Computable fun φ : ArithmeticSemisentence (n + 1) ↦
    (∃¹ φ : ArithmeticSemisentence n) := by
  have h : Computable fun x : ℕ ↦ (^∃ x : ℕ) := computable_iff_sigma1.mpr (by definability)
  refine Computable.encode_iff.mp ((h.comp Computable.encode).of_eq fun χ ↦ ?_)
  rw [← Sentence.quote_eq_encode_nat, ← Sentence.quote_eq_encode_nat, Sentence.quote_ex]

theorem computable_exsItr : ∀ l : ℕ, Computable fun φ : ArithmeticSemisentence (n + l) ↦
    (∃¹^[l] φ : ArithmeticSemisentence n)
  | 0 => Computable.id
  | l + 1 => ((computable_exsItr l).comp (computable_exs (n := n + l))).of_eq fun φ ↦ by
    rw [exsItr_succ]

/-- The substitution of fixed terms is computable. -/
theorem computable_subst (w : Fin l → ClosedSemiterm ℒₒᵣ n) :
    Computable fun φ : ArithmeticSemisentence l ↦ (φ ⇜ w : ArithmeticSemisentence n) := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ, ∀ χ : ArithmeticSemisentence l,
      (⌜(χ ⇜ w : ArithmeticSemisentence n)⌝ : ℕ) = subst ℒₒᵣ W ⌜χ⌝ :=
    ⟨_, fun χ ↦ Semisentence.quote_substs _ χ⟩
  have h : Computable fun x : ℕ ↦ subst ℒₒᵣ W x := computable_iff_sigma1.mpr (by definability)
  refine Computable.encode_iff.mp ((h.comp Computable.encode).of_eq fun χ ↦ ?_)
  rw [← Sentence.quote_eq_encode_nat, ← Sentence.quote_eq_encode_nat, hW]

/-- The substitution of a number for the first variable is computable. -/
theorem computable_numeral (Q : ArithmeticSemisentence (l + 1)) : Computable fun m : ℕ ↦
    (Q ⇜ ((↑m : ClosedSemiterm ℒₒᵣ l) :> fun i ↦ #i) : ArithmeticSemisentence l) := by
  let W : ℕ := matrixToVec fun i : Fin l ↦ (^#(i : ℕ) : ℕ)
  have h : Computable fun m : ℕ ↦ subst ℒₒᵣ (numeral m ∷ W) (⌜Q⌝ : ℕ) :=
    computable_iff_sigma1.mpr (by definability)
  refine Computable.encode_iff.mp (h.of_eq fun m ↦ ?_)
  rw [← Sentence.quote_eq_encode_nat, Semisentence.quote_substs]
  simp [W, Matrix.vecHead, Matrix.vecTail, Function.comp_def]

theorem computable_conj {θ : Fin l → ℕ → ArithmeticSemisentence n} (h : ∀ j, Computable (θ j)) :
    Computable fun m ↦ Matrix.conj fun j ↦ θ j m := by
  induction l with
  | zero => exact Computable.const _
  | succ l ih => exact computable_and.comp (h 0) (ih fun j ↦ h j.succ)

/-! ### Recursive sequences of relations and functions -/

variable {M : Type*} [ORingStructure M]

/-- The relations `R 0, R 1, …` are defined by a recursive sequence of formulas. -/
def RecPred (R : ℕ → (Fin n → M) → Prop) : Prop :=
  ∃ φ : ℕ → ArithmeticSemisentence n, Computable φ ∧ ∀ m v, M ⊧/v (φ m) ↔ R m v

/-- The functions `f 0, f 1, …` are defined by a recursive sequence of formulas. -/
def RecFun (f : ℕ → (Fin n → M) → M) : Prop :=
  RecPred fun m (w : Fin (n + 1) → M) ↦ w 0 = f m (w ∘ Fin.succ)

section

variable {P Q : ℕ → (Fin n → M) → Prop}

theorem RecPred.congr (h : RecPred P) (h' : ∀ m v, P m v ↔ Q m v) : RecPred Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun m v ↦ (h m v).trans (h' m v)⟩

/-- We can rearrange the sequence in a computable way. -/
theorem RecPred.reindex (h : RecPred P) {α : ℕ → ℕ} (hα : Computable α) :
    RecPred fun m ↦ P (α m) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun m ↦ φ (α m), hφ.comp hα, fun m ↦ h (α m)⟩

theorem RecPred.of_defPred {P : (Fin n → M) → Prop} (h : DefPred P) : RecPred fun _ ↦ P := by
  obtain ⟨φ, h⟩ := h
  exact ⟨fun _ ↦ φ, .const φ, fun _ ↦ h⟩

theorem RecPred.defPred (h : RecPred P) (m : ℕ) : DefPred (P m) := by
  obtain ⟨φ, -, h⟩ := h
  exact ⟨φ m, h m⟩

theorem RecFun.of_defFun {f : (Fin n → M) → M} (h : DefFun f) : RecFun fun _ ↦ f :=
  .of_defPred h.toPred

@[definable_rule]
protected theorem RecPred.not (h : RecPred P) : RecPred fun m v ↦ ¬P m v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun m ↦ ∼(φ m), computable_neg.comp hφ, fun m v ↦ by simp [h]⟩

@[definable_rule]
protected theorem RecPred.and (h : RecPred P) (h' : RecPred Q) :
    RecPred fun m v ↦ P m v ∧ Q m v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun m ↦ φ m ⋏ ψ m, computable_and.comp hφ hψ, fun m v ↦ by simp [h, h']⟩

@[definable_rule]
protected theorem RecPred.or (h : RecPred P) (h' : RecPred Q) :
    RecPred fun m v ↦ P m v ∨ Q m v :=
  (h.not.and h'.not).not.congr fun m v ↦ by tauto

@[definable_rule]
protected theorem RecPred.imp (h : RecPred P) (h' : RecPred Q) :
    RecPred fun m v ↦ P m v → Q m v :=
  (h.not.or h').congr fun m v ↦ by tauto

@[definable_rule]
protected theorem RecPred.iff (h : RecPred P) (h' : RecPred Q) :
    RecPred fun m v ↦ (P m v ↔ Q m v) :=
  ((h.imp h').and (h'.imp h)).congr fun m v ↦ by tauto

@[definable_rule]
protected theorem RecPred.ex {P : ℕ → M → (Fin n → M) → Prop}
    (h : RecPred fun m (v : Fin (n + 1) → M) ↦ P m (v 0) (v ∘ Fin.succ)) :
    RecPred fun m v ↦ ∃ x, P m x v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun m ↦ ∃¹ φ m, computable_exs.comp hφ, fun m v ↦ ?_⟩
  simp only [Semiformula.eval_ex]
  exact exists_congr fun x ↦ (h m (x :> v)).trans (by simp [Function.comp_def])

@[definable_rule]
protected theorem RecPred.all {P : ℕ → M → (Fin n → M) → Prop}
    (h : RecPred fun m (v : Fin (n + 1) → M) ↦ P m (v 0) (v ∘ Fin.succ)) :
    RecPred fun m v ↦ ∀ x, P m x v :=
  (RecPred.ex (P := fun m x v ↦ ¬P m x v) h.not).not.congr fun m v ↦ by push Not; rfl

@[definable_rule]
protected theorem RecPred.fall {P : Fin l → ℕ → (Fin n → M) → Prop} (h : ∀ k, RecPred (P k)) :
    RecPred fun m v ↦ ∀ k, P k m v := by
  choose φ hφ h using h
  exact ⟨fun m ↦ Matrix.conj fun k ↦ φ k m, computable_conj hφ, fun m v ↦ by
    simp [Matrix.conj_hom_prop, h]⟩

@[definable_rule]
protected theorem RecPred.fex {P : Fin l → ℕ → (Fin n → M) → Prop} (h : ∀ k, RecPred (P k)) :
    RecPred fun m v ↦ ∃ k, P k m v :=
  (RecPred.fall fun k ↦ (h k).not).not.congr fun m v ↦ by push Not; rfl

end

/-- The substitution of functions. -/
theorem RecPred.comp {P : ℕ → (Fin l → M) → Prop} (h : RecPred P)
    {F : ℕ → (Fin n → M) → Fin l → M} (hF : ∀ j, RecFun fun m v ↦ F m v j) :
    RecPred fun m v ↦ P m (F m v) := by
  obtain ⟨χ, hχ, h⟩ := h
  choose ψ hψ hψ' using hF
  let C (m : ℕ) : ArithmeticSemisentence (n + l) := Matrix.conj fun j ↦
    ψ j m ⇜ ((#(j.addCast n) : ClosedSemiterm ℒₒᵣ (n + l)) :> fun i ↦ #(i.addNat l))
  refine ⟨fun m ↦ ∃¹^[l] (C m ⋏ (χ m ⇜ fun i ↦ (#(i.addCast n) : ClosedSemiterm ℒₒᵣ (n + l)))),
    (computable_exsItr l).comp (computable_and.comp
      (computable_conj fun j ↦ (computable_subst _).comp (hψ j)) ((computable_subst _).comp hχ)),
    fun m v ↦ ?_⟩
  rw [Semiformula.eval_exsItr]
  have h₁ (e : Fin l → M) : M ⊧/(Matrix.appendr e v) (C m) ↔ e = F m v := by
    have h₂ (j : Fin l) : M ⊧/(Matrix.appendr e v) (ψ j m ⇜
        ((#(j.addCast n) : ClosedSemiterm ℒₒᵣ (n + l)) :> fun i ↦ #(i.addNat l))) ↔
          e j = F m v j := by
      rw [Semiformula.eval_substs]
      refine Iff.trans (iff_of_eq (congrArg (fun e ↦ M ⊧/e (ψ j m)) (funext fun i ↦ ?_)))
        (hψ' j m (e j :> v))
      cases i using Fin.cases <;> simp
    simp only [C, Matrix.conj_hom_prop, h₂]
    exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
  have h₂ (e : Fin l → M) : M ⊧/(Matrix.appendr e v)
      (χ m ⇜ fun i ↦ (#(i.addCast n) : ClosedSemiterm ℒₒᵣ (n + l))) ↔ M ⊧/e (χ m) := by
    rw [Semiformula.eval_substs]
    refine iff_of_eq (congrArg (fun e ↦ M ⊧/e (χ m)) (funext fun i ↦ ?_))
    simp
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, h₁, h₂,
    exists_eq_left, h]

theorem RecFun.reindex {f : ℕ → (Fin n → M) → M} (h : RecFun f) {α : ℕ → ℕ} (hα : Computable α) :
    RecFun fun m ↦ f (α m) := RecPred.reindex h hα

@[definable_rule]
protected theorem RecFun.proj (i : Fin n) : RecFun fun _ (v : Fin n → M) ↦ v i :=
  .of_defFun (.proj i)

theorem RecFun.lift {f : ℕ → (Fin n → M) → M} (hf : RecFun f) :
    RecFun fun m (v : Fin (n + 1) → M) ↦ f m (v ∘ Fin.succ) := by
  obtain ⟨φ, hφ, h⟩ := hf
  refine ⟨fun m ↦ φ m ⇜ (#0 :> fun i ↦ #i.succ.succ), (computable_subst _).comp hφ,
    fun m w ↦ ?_⟩
  rw [Semiformula.eval_substs]
  refine Iff.trans (iff_of_eq (congrArg (fun e ↦ M ⊧/e (φ m)) (funext fun i ↦ ?_)))
    ((h m (w 0 :> fun i ↦ w i.succ.succ)).trans (by simp [Function.comp_def]))
  cases i using Fin.cases <;> simp

@[definable_rule]
protected theorem RecFun.vecCons {f : ℕ → (Fin n → M) → M} {F : ℕ → (Fin n → M) → Fin l → M}
    (hf : RecFun f) (hF : ∀ j, RecFun fun m v ↦ F m v j) (j : Fin (l + 1)) :
    RecFun fun m v ↦ (f m v :> F m v) j := by
  cases j using Fin.cases with
  | zero => simpa using hf
  | succ j => simpa using hF j

@[definable_rule]
protected theorem RecFun.vecEmpty (j : Fin 0) :
    RecFun fun _ (_ : Fin n → M) ↦ (![] : Fin 0 → M) j :=
  j.elim0

theorem RecFun.comp {f : ℕ → (Fin l → M) → M} (h : RecFun f) {F : ℕ → (Fin n → M) → Fin l → M}
    (hF : ∀ j, RecFun fun m v ↦ F m v j) : RecFun fun m v ↦ f m (F m v) :=
  (RecPred.comp h (F := fun m (w : Fin (n + 1) → M) ↦ w 0 :> F m (w ∘ Fin.succ))
    (.vecCons (.proj 0) fun j ↦ (hF j).lift)).congr fun m w ↦ by simp [Function.comp_def]

section

variable {F G : ℕ → (Fin n → M) → M} (hF : RecFun F) (hG : RecFun G)

include hF in
theorem RecFun.app₁ {f : M → M} (h : DefFun fun v : Fin 1 → M ↦ f (v 0)) :
    RecFun fun m v ↦ f (F m v) :=
  (RecFun.of_defFun h).comp (F := fun m v ↦ ![F m v]) (.vecCons hF .vecEmpty)

include hF hG in
theorem RecFun.app₂ {f : M → M → M} (h : DefFun fun v : Fin 2 → M ↦ f (v 0) (v 1)) :
    RecFun fun m v ↦ f (F m v) (G m v) :=
  (RecFun.of_defFun h).comp (F := fun m v ↦ ![F m v, G m v]) (.vecCons hF (.vecCons hG .vecEmpty))

include hF in
theorem RecPred.app₁ {P : M → Prop} (h : DefPred fun v : Fin 1 → M ↦ P (v 0)) :
    RecPred fun m v ↦ P (F m v) :=
  (RecPred.of_defPred h).comp (F := fun m v ↦ ![F m v]) (.vecCons hF .vecEmpty)

include hF hG in
theorem RecPred.app₂ {P : M → M → Prop} (h : DefPred fun v : Fin 2 → M ↦ P (v 0) (v 1)) :
    RecPred fun m v ↦ P (F m v) (G m v) :=
  (RecPred.of_defPred h).comp (F := fun m v ↦ ![F m v, G m v])
    (.vecCons hF (.vecCons hG .vecEmpty))

include hF hG in
@[definable_rule]
protected theorem RecPred.eq : RecPred fun m v ↦ F m v = G m v :=
  .app₂ (P := fun x y ↦ x = y) hF hG (by show_definable)

include hF hG in
@[definable_rule]
protected theorem RecPred.lt : RecPred fun m v ↦ F m v < G m v :=
  .app₂ (P := fun x y ↦ x < y) hF hG (by show_definable)

end

/-- A fixed formula, after the substitution of functions. -/
@[definable_rule]
protected theorem RecPred.eval (φ : ArithmeticSemisentence l) {F : ℕ → (Fin n → M) → Fin l → M}
    (hF : ∀ j, RecFun fun m v ↦ F m v j) : RecPred fun m v ↦ M ⊧/(F m v) φ :=
  RecPred.comp (P := fun _ v ↦ M ⊧/v φ) ⟨fun _ ↦ φ, .const φ, fun _ _ ↦ Iff.rfl⟩ hF

/-- The conjunction of the relations with the numbers `0, …, m`. -/
theorem RecPred.ball {P : ℕ → (Fin n → M) → Prop} (h : RecPred P) :
    RecPred fun m v ↦ ∀ m' ≤ m, P m' v := by
  obtain ⟨φ, hφ, h⟩ := h
  let ψ (m : ℕ) : ArithmeticSemisentence n := Nat.rec (φ 0) (fun m χ ↦ χ ⋏ φ (m + 1)) m
  refine ⟨ψ, Computable.nat_rec .id (.const (φ 0)) (computable_and.comp
    (Computable.snd.comp .snd) (hφ.comp (Computable.succ.comp (Computable.fst.comp .snd)))).to₂,
    fun m v ↦ ?_⟩
  induction m with
  | zero => exact (h 0 v).trans (by simp)
  | succ m ih =>
    change M ⊧/v (ψ m ⋏ φ (m + 1)) ↔ _
    rw [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, ih, h]
    constructor
    · rintro ⟨h₁, h₂⟩ m' hm'
      rcases Nat.le_succ_iff.mp hm' with hm' | rfl
      exacts [h₁ m' hm', h₂]
    · exact fun h ↦ ⟨fun m' hm' ↦ h m' (hm'.trans (Nat.le_succ m)), h (m + 1) le_rfl⟩

/-- The formula with the number `m` in a list of all formulas. -/
def nthFormula (n m : ℕ) : ArithmeticSemisentence n := (Encodable.decode m).getD ⊤

theorem nthFormula_encode (φ : ArithmeticSemisentence n) :
    nthFormula n (Encodable.encode φ) = φ := by
  simp [nthFormula]

/-- The sequence of all formulas is recursive. -/
@[definable_rule]
protected theorem RecPred.nthFormula {F : ℕ → (Fin n → M) → Fin l → M}
    (hF : ∀ j, RecFun fun m v ↦ F m v j) : RecPred fun m v ↦ M ⊧/(F m v) (nthFormula l m) :=
  RecPred.comp (P := fun m v ↦ M ⊧/v (Arithmetic.nthFormula l m))
    ⟨_, Computable.option_getD Computable.decode (.const ⊤), fun _ _ ↦ Iff.rfl⟩ hF

/-! ### The functions of arithmetic -/

section PA

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The number `m` as an element of `M`. -/
@[definable_rule]
protected theorem RecFun.natCast : RecFun fun m (_ : Fin n → M) ↦ (m : M) :=
  ⟨_, computable_numeral (“#0 = !!(#(0 : Fin (n + 1)).succ)”), fun m v ↦ by
    simp [numeral_eq_natCast, eq_comm]⟩

@[definable_rule]
protected theorem RecFun.natCast_const (k : ℕ) : RecFun fun _ (_ : Fin n → M) ↦ (k : M) :=
  .of_defFun (.natCast k)

@[definable_rule]
protected theorem RecFun.zero : RecFun fun _ (_ : Fin n → M) ↦ (0 : M) := .of_defFun .zero

@[definable_rule]
protected theorem RecFun.one : RecFun fun _ (_ : Fin n → M) ↦ (1 : M) := .of_defFun .one

@[definable_rule]
protected theorem RecFun.ofNat (k : ℕ) [k.AtLeastTwo] :
    RecFun fun _ (_ : Fin n → M) ↦ (ofNat(k) : M) := .of_defFun (.ofNat k)

variable {F G : ℕ → (Fin n → M) → M} (hF : RecFun F) (hG : RecFun G)

include hF

@[definable_rule]
protected theorem RecFun.pi₁ : RecFun fun m v ↦ π₁ (F m v) :=
  .app₁ (f := fun x ↦ π₁ x) hF (by show_definable)

@[definable_rule]
protected theorem RecFun.pi₂ : RecFun fun m v ↦ π₂ (F m v) :=
  .app₁ (f := fun x ↦ π₂ x) hF (by show_definable)

@[definable_rule]
protected theorem RecFun.exp : RecFun fun m v ↦ Exp.exp (F m v) :=
  .app₁ (f := fun x ↦ Exp.exp x) hF (by show_definable)

@[definable_rule]
protected theorem RecFun.lh : RecFun fun m v ↦ lh (F m v) :=
  .app₁ (f := fun x ↦ lh x) hF (by show_definable)

include hG

@[definable_rule]
protected theorem RecPred.le : RecPred fun m v ↦ F m v ≤ G m v :=
  .app₂ (P := fun x y ↦ x ≤ y) hF hG (by show_definable)

@[definable_rule]
protected theorem RecPred.mem : RecPred fun m v ↦ F m v ∈ G m v :=
  .app₂ (P := fun x y ↦ x ∈ y) hF hG (by show_definable)

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[definable_rule]
protected theorem RecFun.add : RecFun fun m v ↦ F m v + G m v :=
  .app₂ (f := fun x y ↦ x + y) hF hG (by show_definable)

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[definable_rule]
protected theorem RecFun.mul : RecFun fun m v ↦ F m v * G m v :=
  .app₂ (f := fun x y ↦ x * y) hF hG (by show_definable)

@[definable_rule]
protected theorem RecFun.pair : RecFun fun m v ↦ ⟪F m v, G m v⟫ :=
  .app₂ (f := fun x y ↦ ⟪x, y⟫) hF hG (by show_definable)

@[definable_rule]
protected theorem RecFun.znth : RecFun fun m v ↦ znth (F m v) (G m v) :=
  .app₂ (f := fun x y ↦ znth x y) hF hG (by show_definable)

@[definable_rule]
protected theorem RecFun.nth : RecFun fun m v ↦ nth (F m v) (G m v) :=
  .app₂ (f := fun x y ↦ nth x y) hF hG (by show_definable)

end PA

/-! ### Recursive saturation -/

/-- **Recursive saturation** for a recursive sequence of relations. If for every `m` some element
satisfies the first `m` relations with the parameters `b`, then one element satisfies all. -/
theorem exists_forall_of_recPred (hM : RecursivelySaturated ℒₒᵣ M)
    {P : ℕ → (Fin (n + 1) → M) → Prop} (hP : RecPred P) (b : Fin n → M)
    (h : ∀ m, ∃ x, ∀ m' ≤ m, P m' (x :> b)) : ∃ x, ∀ m, P m (x :> b) := by
  classical
  obtain ⟨φ, hφ, hφP⟩ := hP
  -- the same formulas with the variables in the order that the definition of saturation uses
  let ψ (m : ℕ) : ArithmeticSemisentence (1 + n) :=
    φ m ⇜ (#(Fin.castAdd n 0) :> fun j ↦ #(Fin.natAdd 1 j))
  have hψ (a : Fin 1 → M) (m : ℕ) : M ⊧/(Fin.append a b) (ψ m) ↔ P m (a 0 :> b) := by
    rw [Semiformula.eval_substs, ← hφP]
    refine iff_of_eq (congrArg (fun e ↦ M ⊧/e (φ m)) (funext fun i ↦ ?_))
    cases i using Fin.cases <;> simp
  have hre : REPred fun σ : ArithmeticSemisentence (1 + n) ↦ ∃ m, ψ m = σ :=
    ((PrimrecPred.computablePred Primrec.eq).to_re.comp
      ((((computable_subst _).comp hφ).comp .snd).pair .fst)).projection
  obtain ⟨a, ha⟩ := exists_realizes_of_rePred hM hre b fun s hs ↦ by
    choose! g hg using hs
    obtain ⟨x, hx⟩ := h (s.sup g)
    refine ⟨![x], fun σ hσ ↦ ?_⟩
    rw [← hg σ hσ, hψ]
    exact hx _ (Finset.le_sup hσ)
  exact ⟨a 0, fun m ↦ (hψ a m).mp (ha _ ⟨m, rfl⟩)⟩

/-- **Truth tables.** In a recursively saturated model one element codes the truth values of all
relations of a recursive sequence, for the elements `z < a` and the parameters `b`. -/
theorem exists_table_of_recPred [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (hM : RecursivelySaturated ℒₒᵣ M)
    {P : ℕ → (Fin (n + 1) → M) → Prop} (hP : RecPred P) (b : Fin n → M) (a : M) :
    ∃ S : M, ∀ m : ℕ, ∀ z < a, (⟪(m : M), z⟫ ∈ S ↔ P m (z :> b)) := by
  refine exists_forall_of_recPred hM (P := fun m (v : Fin (n + 2) → M) ↦ ∀ z < v 1,
    (⟪(m : M), z⟫ ∈ v 0 ↔ P m (z :> fun j ↦ v j.succ.succ))) (by show_definable [hP.comp])
      (a :> b) fun m ↦ ?_
  obtain ⟨S, hS⟩ := DefPred.exists_code (P := fun v : Fin (n + 1) → M ↦ ∃ k : Fin (m + 1),
    π₁ (v 0) = ((k : ℕ) : M) ∧ P k (π₂ (v 0) :> fun j ↦ v j.succ))
      (.fex fun k ↦ .and (by show_definable) (by show_definable [(hP.defPred k).comp])) b
        ⟪((m + 1 : ℕ) : M), a⟫
  refine ⟨S, fun k hk z hz ↦ (hS _).trans ?_⟩
  change z < a at hz
  have hk' : k < m + 1 := Nat.lt_succ_of_le hk
  constructor
  · rintro ⟨-, k', h₁, h₂⟩
    have h₃ : k = k' := by simpa using h₁
    subst h₃
    simpa using h₂
  · intro h
    exact ⟨pair_lt_pair (by exact_mod_cast hk') hz, ⟨k, hk'⟩, by simp, by simpa using h⟩

end FFL.FirstOrder.Arithmetic
