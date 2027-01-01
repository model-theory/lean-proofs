module

public import Formalized.Common.EnumerableTypes
public import Foundation.FirstOrder.Arithmetic.Basic.Model
public import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding

/-!
# P0026: the language of arithmetic with three more unary predicates

The language `Lm` consists of the symbols of arithmetic and three unary predicates. A structure for
`Lm` with true equality is a structure for the language of arithmetic together with three subsets,
`Marked M P` (`exists_eq_marked`).

The second part of the file contains the recursion theory which is needed for the resplendence of
recursively saturated structures. The symbols of `Lm` get codes, such that a formula of arithmetic
has the same code in both languages (`encode_lMap_toLm`). By the completeness theorem and a search
for proofs, the formulas of arithmetic which follow from a given formula of `Lm` are a recursively
enumerable set (`rePred_implies`). This set is closed under conjunctions. So it is realized in a
recursively saturated structure if each single one of its elements can be satisfied
(`exists_forall_implies`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

/-! ### The language and its structures -/

/-- The relation symbols of the language `Lm`. -/
inductive MarkRel : ℕ → Type
  | eq : MarkRel 2
  | lt : MarkRel 2
  | mark (i : Fin 3) : MarkRel 1

/-- The language `{0, 1, +, ·, =, <, P₀, P₁, P₂}` with three more unary predicates. -/
@[reducible] def Lm : Language where
  Func := Language.ORing.Func
  Rel := MarkRel

instance : Lm.Eq := ⟨MarkRel.eq⟩
instance : Lm.LT := ⟨MarkRel.lt⟩
instance : Lm.Zero := ⟨Language.ORing.Func.zero⟩
instance : Lm.One := ⟨Language.ORing.Func.one⟩
instance : Lm.Add := ⟨Language.ORing.Func.add⟩
instance : Lm.Mul := ⟨Language.ORing.Func.mul⟩

/-- The symbols of arithmetic in the larger language. -/
def toLm : ℒₒᵣ →ᵥ Lm where
  func := id
  rel := fun r ↦ match r with
    | .eq => .eq
    | .lt => .lt

/-- A model `M` together with three subsets. -/
def Marked (M : Type*) (_ : Fin 3 → M → Prop) : Type _ := M

section

variable {M : Type*} [ORingStructure M] (P : Fin 3 → M → Prop)

/-- The symbols of arithmetic have the same meaning as in `M`, and the three new predicates are
interpreted by the subsets `P 0`, `P 1` and `P 2`. -/
instance markedStructure : Tarski.Structure Lm (Marked M P) where
  func := fun _ f v ↦ (standardModel M).func f v
  rel := fun _ r ↦ match r with
    | .eq => fun v ↦ (v 0 : M) = v 1
    | .lt => fun v ↦ (show M from v 0) < (show M from v 1)
    | .mark i => fun v ↦ P i (v 0)

instance [Nonempty M] : Nonempty (Marked M P) := inferInstanceAs (Nonempty M)

instance : Tarski.Structure.Eq Lm (Marked M P) := ⟨fun _ _ ↦ iff_of_eq rfl⟩

/-- The atomic formula `Pᵢ(t)`. -/
def markAt {ξ : Type*} {n : ℕ} (i : Fin 3) (t : Semiterm Lm ξ n) : Semiformula Lm ξ n :=
  .rel (MarkRel.mark i : Lm.Rel 1) ![t]

@[simp] lemma eval_markAt {ξ : Type*} {n : ℕ} (i : Fin 3) (t : Semiterm Lm ξ n)
    (e : Fin n → Marked M P) (ε : ξ → Marked M P) :
    (markAt i t).Eval e ε ↔ P i (t.val (M := Marked M P) e ε) := by
  simp only [markAt, Semiformula.eval_rel]
  exact Iff.rfl

/-- If the three subsets are forgotten, then the structure `M` remains. -/
lemma lMap_markedStructure : (markedStructure P).lMap toLm = standardModel M := by
  apply Tarski.Structure.ext
  · rfl
  · funext k r v
    cases r <;> rfl

/-- A term of arithmetic has the same value in `M` and in `M` with three subsets. -/
lemma val_lMap_toLm {ξ : Type*} {n : ℕ} (t : Semiterm ℒₒᵣ ξ n)
    (e : Fin n → Marked M P) (ε : ξ → Marked M P) :
    (t.lMap toLm).val (M := Marked M P) e ε = t.val (s := standardModel M) e ε := by
  rw [Semiterm.val_lMap]
  exact congrArg (fun s : Tarski.Structure ℒₒᵣ M ↦ t.val (s := s) e ε) (lMap_markedStructure P)

/-- A formula of arithmetic has the same meaning in `M` and in `M` with three subsets. -/
@[simp] lemma eval_lMap_toLm {ξ : Type*} {n : ℕ} (φ : Semiformula ℒₒᵣ ξ n)
    (e : Fin n → Marked M P) (ε : ξ → Marked M P) :
    (φ.lMap toLm).Eval (M := Marked M P) e ε ↔ φ.Eval (s := standardModel M) e ε := by
  rw [Semiformula.eval_lMap]
  exact iff_of_eq
    (congrArg (fun s : Tarski.Structure ℒₒᵣ M ↦ φ.Eval (s := s) e ε) (lMap_markedStructure P))

end

/-- Every structure for `Lm` with true equality is a model of the operations of arithmetic together
with three subsets. -/
theorem exists_eq_marked (B : Type*) [s : Tarski.Structure Lm B] [Tarski.Structure.Eq Lm B] :
    ∃ (_ : ORingStructure B) (P : Fin 3 → B → Prop), s = markedStructure P := by
  let inst : ORingStructure B :=
    { zero := s.func (Language.ORing.Func.zero : Lm.Func 0) ![]
      one := s.func (Language.ORing.Func.one : Lm.Func 0) ![]
      add := fun a b ↦ s.func (Language.ORing.Func.add : Lm.Func 2) ![a, b]
      mul := fun a b ↦ s.func (Language.ORing.Func.mul : Lm.Func 2) ![a, b]
      lt := fun a b ↦ s.rel (MarkRel.lt : Lm.Rel 2) ![a, b] }
  refine ⟨inst, fun i b ↦ s.rel (MarkRel.mark i : Lm.Rel 1) ![b], ?_⟩
  apply Tarski.Structure.ext
  · funext k f v
    cases f with
    | zero => exact congrArg _ (Matrix.empty_eq v)
    | one => exact congrArg _ (Matrix.empty_eq v)
    | add => exact congrArg _ (Matrix.fun_eq_vec_two v)
    | mul => exact congrArg _ (Matrix.fun_eq_vec_two v)
  · funext k r v
    cases r with
    | eq =>
      exact propext (show s.rel (Language.Eq.eq : Lm.Rel 2) v ↔ v 0 = v 1 by simp)
    | lt => exact congrArg _ (Matrix.fun_eq_vec_two v)
    | mark i => exact congrArg _ (Matrix.fun_eq_vec_one v)

/-! ### Codes -/

instance (k) : DecidableEq (Lm.Rel k) := fun a b ↦ by
  rcases a <;> rcases b <;> simp only [reduceCtorEq, MarkRel.mark.injEq] <;> infer_instance

/-- The symbols of arithmetic have the same codes as in `ℒₒᵣ`. -/
instance (k) : Encodable (Lm.Rel k) where
  encode := fun x ↦ match x with
    | .eq => 0
    | .lt => 1
    | .mark i => i
  decode := fun e ↦ match k, e with
    | 2, 0 => some .eq
    | 2, 1 => some .lt
    | 1, 0 => some (.mark 0)
    | 1, 1 => some (.mark 1)
    | 1, 2 => some (.mark 2)
    | _, _ => none
  encodek := fun x ↦ match x with
    | .eq => rfl
    | .lt => rfl
    | .mark 0 => rfl
    | .mark 1 => rfl
    | .mark 2 => rfl

instance : Lm.LORDefinable where
  func := .mkSigma “k f. (k = 0 ∧ f = 0) ∨ (k = 0 ∧ f = 1) ∨ (k = 2 ∧ f = 0) ∨ (k = 2 ∧ f = 1)”
  rel := .mkSigma “k r. (k = 2 ∧ r = 0) ∨ (k = 2 ∧ r = 1) ∨
    (k = 1 ∧ r = 0) ∨ (k = 1 ∧ r = 1) ∨ (k = 1 ∧ r = 2)”
  func_iff {k c} := by
    simpa using! Language.ORing.of_mem_range_encode_func
  rel_iff {k c} := by
    suffices c ∈ Set.range (Encodable.encode : Lm.Rel k → ℕ) ↔
        (k = 2 ∧ c = 0) ∨ (k = 2 ∧ c = 1) ∨ (k = 1 ∧ c = 0) ∨ (k = 1 ∧ c = 1) ∨ (k = 1 ∧ c = 2) by
      simpa using! this
    constructor
    · rintro ⟨r, rfl⟩
      match r with
      | .eq => simp [Encodable.encode]
      | .lt => simp [Encodable.encode]
      | .mark 0 => simp [Encodable.encode]
      | .mark 1 => simp [Encodable.encode]
      | .mark 2 => simp [Encodable.encode]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨MarkRel.eq, rfl⟩
      · exact ⟨MarkRel.lt, rfl⟩
      · exact ⟨MarkRel.mark 0, rfl⟩
      · exact ⟨MarkRel.mark 1, rfl⟩
      · exact ⟨MarkRel.mark 2, rfl⟩

instance : Language.Primcodable Lm where
  func := (inferInstance : Language.Primcodable ℒₒᵣ).func
  rel := by
    have h : Primrec fun p : ℕ × ℕ ↦
        if (p.1 = 2 ∧ p.2 < 2) ∨ (p.1 = 1 ∧ p.2 < 3) then p.2 + 1 else 0 := by primrec
    refine h.of_eq ?_
    rintro ⟨k, e⟩
    match k, e with
    |     0,     _ => simp [Encodable.decode]
    |     1,     0 => rfl
    |     1,     1 => rfl
    |     1,     2 => rfl
    |     1, _ + 3 => simp [Encodable.decode]
    |     2,     0 => rfl
    |     2,     1 => rfl
    |     2, _ + 2 => simp [Encodable.decode]
    | _ + 3,     _ => simp [Encodable.decode]

instance : Language.Finite Lm where
  func := (inferInstance : Language.Finite ℒₒᵣ).func
  rel :=
    { elems := {⟨2, .eq⟩, ⟨2, .lt⟩, ⟨1, .mark 0⟩, ⟨1, .mark 1⟩, ⟨1, .mark 2⟩}
      complete := by
        rintro ⟨k, r⟩
        match r with
        | .eq => simp
        | .lt => simp
        | .mark 0 => simp
        | .mark 1 => simp
        | .mark 2 => simp }

instance : (𝗘𝗤 Lm).RE := Theory.RE.ofFinite Theory.Eq.finite

section

open Encodable

/-- A term of arithmetic has the same code in both languages. -/
lemma encode_term_lMap_toLm {ξ : Type*} [Encodable ξ] {n : ℕ} (t : Semiterm ℒₒᵣ ξ n) :
    encode (t.lMap toLm) = encode t := by
  simp only [Semiterm.encode_eq_toNat]
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func f v ih =>
    rw [Semiterm.lMap_func, Semiterm.toNat_func, Semiterm.toNat_func]
    simp only [Function.comp_apply, ih]
    rfl

/-- A formula of arithmetic has the same code in both languages. -/
lemma encode_lMap_toLm {ξ : Type*} [Encodable ξ] {n : ℕ} (φ : Semiformula ℒₒᵣ ξ n) :
    encode (φ.lMap toLm) = encode φ := by
  induction φ using Semiformula.rec' with
  | hverum => rfl
  | hfalsum => rfl
  | hrel r v =>
    rw [Semiformula.lMap_rel, Semiformula.encode_rel, Semiformula.encode_rel]
    simp only [Function.comp_apply, encode_term_lMap_toLm]
    cases r <;> rfl
  | hnrel r v =>
    rw [Semiformula.lMap_nrel, Semiformula.encode_nrel, Semiformula.encode_nrel]
    simp only [Function.comp_apply, encode_term_lMap_toLm]
    cases r <;> rfl
  | hand φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_and, Semiformula.encode_and,
      ← Semiformula.encode_eq_toNat, ihφ, ihψ]
  | hor φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_or, Semiformula.encode_or,
      ← Semiformula.encode_eq_toNat, ihφ, ihψ]
  | hall φ ih =>
    simp only [Semiformula.lMap_all, Semiformula.encode_all, ← Semiformula.encode_eq_toNat, ih]
  | hexs φ ih =>
    simp only [Semiformula.lMap_exs, Semiformula.encode_ex, ← Semiformula.encode_eq_toNat, ih]

end

/-! ### The formulas of arithmetic which follow from a formula of `Lm` -/

/-- `τ` holds in all structures with true equality for all tuples which satisfy `θ`. -/
def Implies {n : ℕ} (θ τ : Semisentence Lm n) : Prop :=
  ∀ (K : Type) [Nonempty K] [Tarski.Structure Lm K] [Tarski.Structure.Eq Lm K] (e : Fin n → K),
    K ⊧/e θ → K ⊧/e τ

/-- By the completeness theorem, `τ` follows from `θ` if and only if the universal closure of
`θ → τ` is provable from the axioms of equality. -/
lemma implies_iff_provable {n : ℕ} (θ τ : Semisentence Lm n) :
    Implies θ τ ↔ 𝗘𝗤 Lm ⊢ ∀¹* (θ 🡒 τ) := by
  constructor
  · intro h
    refine Theory.Proof.complete_on_eq_models.{0, 0} _ fun K _ _ _ _ ↦ ?_
    simpa [models_iff] using fun e ↦ h K e
  · intro h K _ _ _ e
    have h' : K↓[Lm] ⊧ ∀¹* (θ 🡒 τ) := consequence_iff.mp (Theory.Proof.sound h) K inferInstance
    exact (show ∀ e, K ⊧/e θ → K ⊧/e τ by simpa [models_iff] using h') e

/-- The universal closure of a formula can be computed. -/
lemma primrec_allClosure {n : ℕ} : Primrec fun φ : Semisentence Lm n ↦ (∀¹* φ : Sentence Lm) := by
  induction n with
  | zero => exact Primrec.id
  | succ n ih =>
    have h : Primrec fun φ : Semisentence Lm (n + 1) ↦ (∀¹ φ : Semisentence Lm n) :=
      Primrec.encode_iff.mp <| (show Primrec fun φ : Semisentence Lm (n + 1) ↦
        Nat.pair 6 (Encodable.encode φ) + 1 by primrec).of_eq fun φ ↦ rfl
    exact ih.comp h

/-- The formulas of arithmetic which follow from a formula `θ` of `Lm` are a recursively enumerable
set, because one can search for a proof. -/
lemma rePred_implies {n : ℕ} (θ : Semisentence Lm n) :
    REPred fun σ : Semisentence ℒₒᵣ n ↦ Implies θ (σ.lMap toLm) := by
  have h₁ : Primrec fun σ : Semisentence ℒₒᵣ n ↦ (σ.lMap toLm : Semisentence Lm n) :=
    Primrec.encode_iff.mp <| Primrec.encode.of_eq fun σ ↦ (encode_lMap_toLm σ).symm
  have h₂ : Primrec fun σ : Semisentence ℒₒᵣ n ↦ (∀¹* (θ 🡒 σ.lMap toLm) : Sentence Lm) :=
    (primrec_allClosure.comp (Semiformula.primrec₂_or.comp (Primrec.const (∼θ)) h₁)).of_eq
      fun σ ↦ by rw [Semiformula.imp_eq]
  exact ((Theory.rePred_theory (T := 𝗘𝗤 Lm)).comp h₂.to_comp).of_eq
    fun σ ↦ (implies_iff_provable θ _).symm

/-- In a recursively saturated structure some tuple satisfies all the formulas of arithmetic which
follow from `θ`, if every single one of them can be satisfied. -/
lemma exists_forall_implies {M : Type*} [ORingStructure M] (hM : RecursivelySaturated ℒₒᵣ M)
    {k m : ℕ} (θ : Semisentence Lm (k + m)) (b : Fin m → M)
    (h : ∀ σ : Semisentence ℒₒᵣ (k + m), Implies θ (σ.lMap toLm) →
      ∃ a : Fin k → M, M ⊧/(Fin.append a b) σ) :
    ∃ a : Fin k → M, ∀ σ : Semisentence ℒₒᵣ (k + m), Implies θ (σ.lMap toLm) →
      M ⊧/(Fin.append a b) σ := by
  refine exists_realizes_of_rePred hM (rePred_implies θ) b fun s hs ↦ ?_
  obtain ⟨a, ha⟩ := h s.toList.conj fun K _ _ _ e he ↦ by
    simpa [List.map_conj] using fun σ hσ ↦ hs σ hσ K e he
  exact ⟨a, by simpa using ha⟩

end P0026
