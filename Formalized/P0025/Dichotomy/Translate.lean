module

public import Formalized.P0025.Dichotomy.Syntax

/-!
# P0025: translation into the language `{0, S, +, ·, <}`

* `P0025.Fml.toFormula` translates a formula of `Formalized.P0025.Dichotomy.Syntax` into a formula
  of the language of the question. It is a `Δ₀` formula (`P0025.Fml.isDelta0_toFormula`).
* `P0025.Fml.toEx` puts a bounded existential formula into prenex form, and
  `P0025.Fml.isE₁_toE₁` says that `P0025.Fml.toE₁` is then an `E₁` formula.
* `P0025.Fml.toSentence φ` is the `∀E₁` sentence which says that `φ` is true for all values of its
  free variables.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

namespace P0025

open Question

/-! ### Terms -/

/-- The term `S(…S(0)…)` with `n` symbols `S`. -/
def numTerm {β : Type} : ℕ → lang.Term β
  | 0 => .func zeroSymb ![]
  | n + 1 => .func succSymb ![numTerm n]

/-- The translation of a term. -/
def Trm.toTerm {α β : Type} (e : α → β) : Trm α → lang.Term β
  | .var k => .var (e k)
  | .zero => numTerm 0
  | .one => numTerm 1
  | .num n => numTerm n
  | .add s t => .func addSymb ![s.toTerm e, t.toTerm e]
  | .mul s t => .func mulSymb ![s.toTerm e, t.toTerm e]

section Realize

variable {M : Type u} [PAMinus M]

attribute [local instance] lstr

theorem realize_numTerm {β : Type} (n : ℕ) (v : β → M) : (numTerm n).realize v = (n : M) := by
  induction n with
  | zero => exact Nat.cast_zero.symm
  | succ n ih => exact (congrArg (· + 1) ih).trans (Nat.cast_succ n).symm

theorem Trm.realize_toTerm {α β : Type} (e : α → β) (t : Trm α) (v : β → M) :
    (t.toTerm e).realize v = t.val (v ∘ e) := by
  induction t with
  | var k => rfl
  | zero => exact (realize_numTerm 0 v).trans Nat.cast_zero
  | one => exact (realize_numTerm 1 v).trans Nat.cast_one
  | num n => exact realize_numTerm n v
  | add s t hs ht => exact congrArg₂ (· + ·) hs ht
  | mul s t hs ht => exact congrArg₂ (· * ·) hs ht

theorem realize_succ {β : Type} (t : lang.Term β) (v : β → M) :
    (Term.func succSymb ![t]).realize v = t.realize v + 1 := rfl

theorem realize_lt {n : ℕ} (s t : lang.Term (Empty ⊕ Fin n)) (v : Empty → M) (xs : Fin n → M) :
    (ltSymb.boundedFormula₂ s t).Realize v xs ↔
      s.realize (Sum.elim v xs) < t.realize (Sum.elim v xs) := Iff.rfl

theorem realize_exLt' {n : ℕ} (t : lang.Term (Empty ⊕ Fin n))
    (φ : lang.BoundedFormula Empty (n + 1)) (v : Empty → M) (xs : Fin n → M) :
    (exLt t φ).Realize v xs ↔ ∃ x < t.realize (Sum.elim v xs), φ.Realize v (Fin.snoc xs x) :=
  realize_exLt t φ v xs

theorem realize_allLt {n : ℕ} (t : lang.Term (Empty ⊕ Fin n))
    (φ : lang.BoundedFormula Empty (n + 1)) (v : Empty → M) (xs : Fin n → M) :
    (allLt t φ).Realize v xs ↔ ∀ x < t.realize (Sum.elim v xs), φ.Realize v (Fin.snoc xs x) := by
  simp only [allLt, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_lt,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Term.realize_relabel]
  refine forall_congr' fun x => imp_congr_left (iff_of_eq (congrArg (x < ·) (congrArg
    (Term.realize · t) (funext ?_))))
  rintro (e | i)
  · exact e.elim
  · simp

end Realize

/-! ### Formulas -/

/-- The renaming of the variables under a quantifier. -/
def lift {α : Type} {n : ℕ} (e : α → Fin n) : Option α → Fin (n + 1) :=
  fun o => o.elim (Fin.last n) fun k => (e k).castSucc

theorem snoc_comp_lift {α : Type} {n : ℕ} {M : Type u} (e : α → Fin n) (xs : Fin n → M) (x : M) :
    (Fin.snoc xs x : Fin (n + 1) → M) ∘ lift e = push x (xs ∘ e) := by
  funext o
  cases o with
  | none => exact Fin.snoc_last (α := fun _ => M) x xs
  | some k => exact Fin.snoc_castSucc (α := fun _ => M) x xs (e k)

/-- The translation of a formula. -/
def Fml.toFormula : ∀ {α : Type}, Fml α → ∀ {n : ℕ}, (α → Fin n) → lang.BoundedFormula Empty n
  | _, .eq s t, _, e => .equal (s.toTerm (.inr ∘ e)) (t.toTerm (.inr ∘ e))
  | _, .le s t, _, e =>
    (ltSymb.boundedFormula₂ (t.toTerm (.inr ∘ e)) (s.toTerm (.inr ∘ e))).not
  | _, .lt s t, _, e => ltSymb.boundedFormula₂ (s.toTerm (.inr ∘ e)) (t.toTerm (.inr ∘ e))
  | _, .not φ, _, e => (φ.toFormula e).not
  | _, .and φ ψ, _, e => φ.toFormula e ⊓ ψ.toFormula e
  | _, .or φ ψ, _, e => φ.toFormula e ⊔ ψ.toFormula e
  | _, .imp φ ψ, _, e => (φ.toFormula e).imp (ψ.toFormula e)
  | _, .bex t φ, _, e => exLt (.func succSymb ![t.toTerm (.inr ∘ e)]) (φ.toFormula (lift e))
  | _, .ball t φ, _, e => allLt (.func succSymb ![t.toTerm (.inr ∘ e)]) (φ.toFormula (lift e))

theorem Fml.realize_toFormula {M : Type u} [PAMinus M] {α : Type} (φ : Fml α) :
    ∀ {n : ℕ} (e : α → Fin n) (v : Empty → M) (xs : Fin n → M),
      @BoundedFormula.Realize lang M (lstr M) Empty n (φ.toFormula e) v xs ↔
        φ.Holds (xs ∘ e) := by
  let _ := lstr M
  induction φ with
  | eq s t =>
    intro n e v xs
    exact iff_of_eq (congrArg₂ (· = ·) (Trm.realize_toTerm _ s _) (Trm.realize_toTerm _ t _))
  | le s t =>
    intro n e v xs
    exact (not_congr (iff_of_eq (congrArg₂ (· < ·) (Trm.realize_toTerm _ t _)
      (Trm.realize_toTerm _ s _)))).trans not_lt
  | lt s t =>
    intro n e v xs
    exact iff_of_eq (congrArg₂ (· < ·) (Trm.realize_toTerm _ s _) (Trm.realize_toTerm _ t _))
  | not φ h => exact fun e v xs => BoundedFormula.realize_not.trans (not_congr (h e v xs))
  | and φ ψ h h' =>
    exact fun e v xs => BoundedFormula.realize_inf.trans (and_congr (h e v xs) (h' e v xs))
  | or φ ψ h h' =>
    exact fun e v xs => BoundedFormula.realize_sup.trans (or_congr (h e v xs) (h' e v xs))
  | imp φ ψ h h' =>
    exact fun e v xs => BoundedFormula.realize_imp.trans (imp_congr (h e v xs) (h' e v xs))
  | bex t φ h =>
    intro n e v xs
    refine (realize_exLt' _ _ v xs).trans (exists_congr fun x => and_congr ?_ ?_)
    · rw [realize_succ, Trm.realize_toTerm, lt_add_one_iff]; rfl
    · rw [h, snoc_comp_lift]
  | ball t φ h =>
    intro n e v xs
    refine (realize_allLt _ _ v xs).trans (forall_congr' fun x => imp_congr ?_ ?_)
    · rw [realize_succ, Trm.realize_toTerm, lt_add_one_iff]; rfl
    · rw [h, snoc_comp_lift]

theorem isQF_lt {n : ℕ} (s t : lang.Term (Empty ⊕ Fin n)) :
    (ltSymb.boundedFormula₂ s t).IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF

theorem Fml.isQF_toFormula {α : Type} (φ : Fml α) :
    ∀ {n : ℕ} (e : α → Fin n), φ.qf → (φ.toFormula e).IsQF := by
  induction φ with
  | eq s t => exact fun e _ => (BoundedFormula.IsAtomic.equal _ _).isQF
  | le s t => exact fun e _ => (isQF_lt _ _).not
  | lt s t => exact fun e _ => isQF_lt _ _
  | not φ h => exact fun e hφ => (h e hφ).not
  | and φ ψ h h' =>
    intro n e hφ
    simp only [Fml.qf, Bool.and_eq_true] at hφ
    exact (h e hφ.1).inf (h' e hφ.2)
  | or φ ψ h h' =>
    intro n e hφ
    simp only [Fml.qf, Bool.and_eq_true] at hφ
    exact (h e hφ.1).sup (h' e hφ.2)
  | imp φ ψ h h' =>
    intro n e hφ
    simp only [Fml.qf, Bool.and_eq_true] at hφ
    exact (h e hφ.1).imp (h' e hφ.2)
  | bex t φ h => exact fun e hφ => by simp [Fml.qf] at hφ
  | ball t φ h => exact fun e hφ => by simp [Fml.qf] at hφ

theorem _root_.P0025.Question.IsDelta0.not {n : ℕ} {φ : lang.BoundedFormula Empty n}
    (h : IsDelta0 φ) : IsDelta0 φ.not :=
  h.imp (.of_isQF .falsum)

/-- The translation of a formula is a `Δ₀` formula. -/
theorem Fml.isDelta0_toFormula {α : Type} (φ : Fml α) :
    ∀ {n : ℕ} (e : α → Fin n), IsDelta0 (φ.toFormula e) := by
  induction φ with
  | eq s t => exact fun e => .of_isQF (Fml.isQF_toFormula (.eq s t) e rfl)
  | le s t => exact fun e => .of_isQF (Fml.isQF_toFormula (.le s t) e rfl)
  | lt s t => exact fun e => .of_isQF (Fml.isQF_toFormula (.lt s t) e rfl)
  | not φ h => exact fun e => (h e).not
  | and φ ψ h h' => exact fun e => ((h e).imp (h' e).not).not
  | or φ ψ h h' => exact fun e => (h e).not.imp (h' e)
  | imp φ ψ h h' => exact fun e => (h e).imp (h' e)
  | bex t φ h => exact fun e => .exLt _ (h _)
  | ball t φ h => exact fun e => .allLt _ (h _)

/-! ### Prenex form -/

/-- The renaming of the variables of a term. -/
def Trm.map {α β : Type} (e : α → β) : Trm α → Trm β
  | .var k => .var (e k)
  | .zero => .zero
  | .one => .one
  | .num n => .num n
  | .add s t => .add (s.map e) (t.map e)
  | .mul s t => .mul (s.map e) (t.map e)

/-- The renaming of the free variables of a formula. -/
def Fml.map : ∀ {α : Type}, Fml α → ∀ {β : Type}, (α → β) → Fml β
  | _, .eq s t, _, e => .eq (s.map e) (t.map e)
  | _, .le s t, _, e => .le (s.map e) (t.map e)
  | _, .lt s t, _, e => .lt (s.map e) (t.map e)
  | _, .not φ, _, e => .not (φ.map e)
  | _, .and φ ψ, _, e => .and (φ.map e) (ψ.map e)
  | _, .or φ ψ, _, e => .or (φ.map e) (ψ.map e)
  | _, .imp φ ψ, _, e => .imp (φ.map e) (ψ.map e)
  | _, .bex t φ, _, e => .bex (t.map e) (φ.map (Option.map e))
  | _, .ball t φ, _, e => .ball (t.map e) (φ.map (Option.map e))

/-- Bounded existential formulas in prenex form: a block of quantifiers `∃ x ≤ t` in front of a
formula, which should be quantifier-free. -/
inductive Ex : Type → Type 1
  | qf {α : Type} (φ : Fml α) : Ex α
  | bex {α : Type} (t : Trm α) (φ : Ex (Option α)) : Ex α

namespace Ex

/-- The renaming of the free variables. -/
def map : ∀ {α : Type}, Ex α → ∀ {β : Type}, (α → β) → Ex β
  | _, .qf φ, _, e => .qf (φ.map e)
  | _, .bex t φ, _, e => .bex (t.map e) (φ.map (Option.map e))

/-- The conjunction with a quantifier-free formula. -/
def andQf : ∀ {α : Type}, Ex α → Fml α → Ex α
  | _, .qf φ, θ => .qf (.and θ φ)
  | _, .bex t φ, θ => .bex t (φ.andQf (θ.map some))

/-- The conjunction. -/
def and : ∀ {α : Type}, Ex α → Ex α → Ex α
  | _, .qf φ, ψ => ψ.andQf φ
  | _, .bex t φ, ψ => .bex t (φ.and (ψ.map some))

/-- The disjunction with a quantifier-free formula. -/
def orQf : ∀ {α : Type}, Ex α → Fml α → Ex α
  | _, .qf φ, θ => .qf (.or θ φ)
  | _, .bex t φ, θ => .bex t (φ.orQf (θ.map some))

/-- The disjunction. -/
def or : ∀ {α : Type}, Ex α → Ex α → Ex α
  | _, .qf φ, ψ => ψ.orQf φ
  | _, .bex t φ, ψ => .bex t (φ.or (ψ.map some))

/-- The matrix is quantifier-free. -/
def ok : ∀ {α : Type}, Ex α → Bool
  | _, .qf φ => φ.qf
  | _, .bex _ φ => φ.ok

/-- The truth of a formula in prenex form. -/
def Holds {M : Type u} [PAMinus M] : ∀ {α : Type}, Ex α → (α → M) → Prop
  | _, .qf φ, v => φ.Holds v
  | _, .bex t φ, v => ∃ x ≤ t.val v, φ.Holds (push x v)

/-- The translation of a formula in prenex form. -/
def toFormula : ∀ {α : Type}, Ex α → ∀ {n : ℕ}, (α → Fin n) → lang.BoundedFormula Empty n
  | _, .qf φ, _, e => φ.toFormula e
  | _, .bex t φ, _, e => exLt (.func succSymb ![t.toTerm (.inr ∘ e)]) (φ.toFormula (lift e))

end Ex

/-- The prenex form of the bounded existential formula `φ` (for `true`), and of the negation of the
bounded universal formula `φ` (for `false`). -/
def Fml.toEx : Bool → ∀ {α : Type}, Fml α → Ex α
  | true, _, .eq s t => .qf (.eq s t)
  | false, _, .eq s t => .qf (.not (.eq s t))
  | true, _, .le s t => .qf (.le s t)
  | false, _, .le s t => .qf (.not (.le s t))
  | true, _, .lt s t => .qf (.lt s t)
  | false, _, .lt s t => .qf (.not (.lt s t))
  | b, _, .not φ => φ.toEx (!b)
  | true, _, .and φ ψ => (φ.toEx true).and (ψ.toEx true)
  | false, _, .and φ ψ => (φ.toEx false).or (ψ.toEx false)
  | true, _, .or φ ψ => (φ.toEx true).or (ψ.toEx true)
  | false, _, .or φ ψ => (φ.toEx false).and (ψ.toEx false)
  | true, _, .imp φ ψ => (φ.toEx false).or (ψ.toEx true)
  | false, _, .imp φ ψ => (φ.toEx true).and (ψ.toEx false)
  | b, _, .bex t φ => .bex t (φ.toEx b)
  | b, _, .ball t φ => .bex t (φ.toEx b)

section Prenex

variable {M : Type u} [PAMinus M]

theorem Trm.val_map {α β : Type} (e : α → β) (t : Trm α) (v : β → M) :
    (t.map e).val v = t.val (v ∘ e) := by
  induction t with
  | var k => rfl
  | zero => rfl
  | one => rfl
  | num n => rfl
  | add s t hs ht => exact congrArg₂ (· + ·) hs ht
  | mul s t hs ht => exact congrArg₂ (· * ·) hs ht

omit [PAMinus M] in
theorem push_comp_map {α β : Type} (e : α → β) (x : M) (v : β → M) :
    push x v ∘ Option.map e = push x (v ∘ e) := by
  funext o; cases o <;> rfl

theorem Fml.holds_map {α : Type} (φ : Fml α) : ∀ {β : Type} (e : α → β) (v : β → M),
    (φ.map e).Holds v ↔ φ.Holds (v ∘ e) := by
  induction φ with
  | eq s t => exact fun e v => by simp only [Fml.map, Fml.Holds, Trm.val_map]
  | le s t => exact fun e v => by simp only [Fml.map, Fml.Holds, Trm.val_map]
  | lt s t => exact fun e v => by simp only [Fml.map, Fml.Holds, Trm.val_map]
  | not φ h => exact fun e v => not_congr (h e v)
  | and φ ψ h h' => exact fun e v => and_congr (h e v) (h' e v)
  | or φ ψ h h' => exact fun e v => or_congr (h e v) (h' e v)
  | imp φ ψ h h' => exact fun e v => imp_congr (h e v) (h' e v)
  | bex t φ h => exact fun e v => by simp only [Fml.map, Fml.Holds, Trm.val_map, h, push_comp_map]
  | ball t φ h => exact fun e v => by simp only [Fml.map, Fml.Holds, Trm.val_map, h, push_comp_map]

theorem Fml.qf_map {α : Type} (φ : Fml α) : ∀ {β : Type} (e : α → β), (φ.map e).qf = φ.qf := by
  induction φ with
  | eq s t => exact fun e => rfl
  | le s t => exact fun e => rfl
  | lt s t => exact fun e => rfl
  | not φ h => exact fun e => h e
  | and φ ψ h h' => exact fun e => congrArg₂ (· && ·) (h e) (h' e)
  | or φ ψ h h' => exact fun e => congrArg₂ (· && ·) (h e) (h' e)
  | imp φ ψ h h' => exact fun e => congrArg₂ (· && ·) (h e) (h' e)
  | bex t φ h => exact fun e => rfl
  | ball t φ h => exact fun e => rfl

theorem Fml.sg_map {α : Type} (φ : Fml α) :
    ∀ (b : Bool) {β : Type} (e : α → β), (φ.map e).sg b = φ.sg b := by
  induction φ with
  | eq s t => exact fun b _ e => rfl
  | le s t => exact fun b _ e => rfl
  | lt s t => exact fun b _ e => rfl
  | not φ h => exact fun b _ e => h _ e
  | and φ ψ h h' => exact fun b _ e => congrArg₂ (· && ·) (h _ e) (h' _ e)
  | or φ ψ h h' => exact fun b _ e => congrArg₂ (· && ·) (h _ e) (h' _ e)
  | imp φ ψ h h' => exact fun b _ e => congrArg₂ (· && ·) (h _ e) (h' _ e)
  | bex t φ h => exact fun b _ e => congrArg (_ && ·) (h _ _)
  | ball t φ h => exact fun b _ e => congrArg (_ && ·) (h _ _)

namespace Ex

theorem holds_map {α : Type} (φ : Ex α) : ∀ {β : Type} (e : α → β) (v : β → M),
    (φ.map e).Holds v ↔ φ.Holds (v ∘ e) := by
  induction φ with
  | qf φ => exact fun e v => φ.holds_map e v
  | bex t φ h => exact fun e v => by simp only [map, Holds, Trm.val_map, h, push_comp_map]

theorem ok_map {α : Type} (φ : Ex α) : ∀ {β : Type} (e : α → β), (φ.map e).ok = φ.ok := by
  induction φ with
  | qf φ => exact fun e => φ.qf_map e
  | bex t φ h => exact fun e => h _

theorem holds_andQf {α : Type} (φ : Ex α) : ∀ (θ : Fml α) (v : α → M),
    (φ.andQf θ).Holds v ↔ θ.Holds v ∧ φ.Holds v := by
  induction φ with
  | qf φ => exact fun θ v => Iff.rfl
  | bex t φ h =>
    intro θ v
    simp only [andQf, Holds, h, Fml.holds_map]
    exact ⟨fun ⟨x, hx, hθ, hφ⟩ => ⟨hθ, x, hx, hφ⟩, fun ⟨hθ, x, hx, hφ⟩ => ⟨x, hx, hθ, hφ⟩⟩

theorem holds_and {α : Type} (φ : Ex α) : ∀ (ψ : Ex α) (v : α → M),
    (φ.and ψ).Holds v ↔ φ.Holds v ∧ ψ.Holds v := by
  induction φ with
  | qf φ => exact fun ψ v => ψ.holds_andQf φ v
  | bex t φ h =>
    intro ψ v
    simp only [and, Holds, h, holds_map]
    exact ⟨fun ⟨x, hx, hφ, hψ⟩ => ⟨⟨x, hx, hφ⟩, hψ⟩, fun ⟨⟨x, hx, hφ⟩, hψ⟩ => ⟨x, hx, hφ, hψ⟩⟩

theorem holds_orQf {α : Type} (φ : Ex α) : ∀ (θ : Fml α) (v : α → M),
    (φ.orQf θ).Holds v ↔ θ.Holds v ∨ φ.Holds v := by
  induction φ with
  | qf φ => exact fun θ v => Iff.rfl
  | bex t φ h =>
    intro θ v
    simp only [orQf, Holds, h, Fml.holds_map]
    exact ⟨fun ⟨x, hx, hφ⟩ => hφ.imp id fun hφ => ⟨x, hx, hφ⟩, fun hφ => hφ.elim
      (fun hθ => ⟨0, zero_le, .inl hθ⟩) fun ⟨x, hx, hφ⟩ => ⟨x, hx, .inr hφ⟩⟩

theorem holds_or {α : Type} (φ : Ex α) : ∀ (ψ : Ex α) (v : α → M),
    (φ.or ψ).Holds v ↔ φ.Holds v ∨ ψ.Holds v := by
  induction φ with
  | qf φ => exact fun ψ v => ψ.holds_orQf φ v
  | bex t φ h =>
    intro ψ v
    simp only [or, Holds, h, holds_map]
    exact ⟨fun ⟨x, hx, hφ⟩ => hφ.imp (fun hφ => ⟨x, hx, hφ⟩) id, fun hφ => hφ.elim
      (fun ⟨x, hx, hφ⟩ => ⟨x, hx, .inl hφ⟩) fun hψ => ⟨0, zero_le, .inr hψ⟩⟩

theorem ok_andQf {α : Type} (φ : Ex α) : ∀ θ : Fml α, (φ.andQf θ).ok = (θ.qf && φ.ok) := by
  induction φ with
  | qf φ => exact fun θ => rfl
  | bex t φ h => exact fun θ => (h _).trans (congrArg (· && _) (θ.qf_map _))

theorem ok_and {α : Type} (φ : Ex α) : ∀ ψ : Ex α, (φ.and ψ).ok = (φ.ok && ψ.ok) := by
  induction φ with
  | qf φ => exact fun ψ => ψ.ok_andQf φ
  | bex t φ h => exact fun ψ => (h _).trans (congrArg (_ && ·) (ψ.ok_map _))

theorem ok_orQf {α : Type} (φ : Ex α) : ∀ θ : Fml α, (φ.orQf θ).ok = (θ.qf && φ.ok) := by
  induction φ with
  | qf φ => exact fun θ => rfl
  | bex t φ h => exact fun θ => (h _).trans (congrArg (· && _) (θ.qf_map _))

theorem ok_or {α : Type} (φ : Ex α) : ∀ ψ : Ex α, (φ.or ψ).ok = (φ.ok && ψ.ok) := by
  induction φ with
  | qf φ => exact fun ψ => ψ.ok_orQf φ
  | bex t φ h => exact fun ψ => (h _).trans (congrArg (_ && ·) (ψ.ok_map _))

theorem realize_toFormula {α : Type} (φ : Ex α) :
    ∀ {n : ℕ} (e : α → Fin n) (v : Empty → M) (xs : Fin n → M),
      @BoundedFormula.Realize lang M (lstr M) Empty n (φ.toFormula e) v xs ↔
        φ.Holds (xs ∘ e) := by
  let _ := lstr M
  induction φ with
  | qf φ => exact fun e v xs => φ.realize_toFormula e v xs
  | bex t φ h =>
    intro n e v xs
    refine (realize_exLt' _ _ v xs).trans (exists_congr fun x => and_congr ?_ ?_)
    · rw [realize_succ, Trm.realize_toTerm, lt_add_one_iff]; rfl
    · rw [h, snoc_comp_lift]

theorem isE₁_toFormula {α : Type} (φ : Ex α) :
    ∀ {n : ℕ} (e : α → Fin n), φ.ok → Question.IsE₁ (φ.toFormula e) := by
  induction φ with
  | qf φ => exact fun e h => .of_isQF (φ.isQF_toFormula e h)
  | bex t φ h => exact fun e h' => .exLt _ (h _ h')

end Ex

theorem Fml.ok_toEx {α : Type} (φ : Fml α) : ∀ b : Bool, φ.sg b → (φ.toEx b).ok := by
  induction φ with
  | eq s t => exact fun b _ => by cases b <;> rfl
  | le s t => exact fun b _ => by cases b <;> rfl
  | lt s t => exact fun b _ => by cases b <;> rfl
  | not φ h => exact fun b hb => by cases b <;> exact h _ hb
  | and φ ψ h h' =>
    intro b hb
    simp only [Fml.sg, Bool.and_eq_true] at hb
    cases b <;> simp [Fml.toEx, Ex.ok_and, Ex.ok_or, h _ hb.1, h' _ hb.2]
  | or φ ψ h h' =>
    intro b hb
    simp only [Fml.sg, Bool.and_eq_true] at hb
    cases b <;> simp [Fml.toEx, Ex.ok_and, Ex.ok_or, h _ hb.1, h' _ hb.2]
  | imp φ ψ h h' =>
    intro b hb
    simp only [Fml.sg, Bool.and_eq_true] at hb
    have h₁ := h _ hb.1
    cases b <;> simp_all [Fml.toEx, Ex.ok_and, Ex.ok_or, h' _ hb.2]
  | bex t φ h =>
    intro b hb
    simp only [Fml.sg, Bool.and_eq_true] at hb
    cases b <;> exact h _ hb.2
  | ball t φ h =>
    intro b hb
    simp only [Fml.sg, Bool.and_eq_true] at hb
    cases b <;> exact h _ hb.2

theorem Fml.holds_toEx {α : Type} (φ : Fml α) : ∀ b : Bool, φ.sg b → ∀ v : α → M,
    (φ.toEx b).Holds v ↔ (φ.Holds v ↔ b = true) := by
  induction φ with
  | eq s t => exact fun b _ v => by cases b <;> simp [Fml.toEx, Ex.Holds, Fml.Holds]
  | le s t => exact fun b _ v => by cases b <;> simp [Fml.toEx, Ex.Holds, Fml.Holds]
  | lt s t => exact fun b _ v => by cases b <;> simp [Fml.toEx, Ex.Holds, Fml.Holds]
  | not φ h =>
    intro b hb v
    have := h _ hb v
    cases b <;> simp_all [Fml.toEx, Fml.Holds]
  | and φ ψ h h' =>
    intro b hb v
    simp only [Fml.sg, Bool.and_eq_true] at hb
    have h₁ := h _ hb.1 v
    have h₂ := h' _ hb.2 v
    cases b <;> simp_all [Fml.toEx, Ex.holds_and, Ex.holds_or, Fml.Holds, imp_iff_not_or]
  | or φ ψ h h' =>
    intro b hb v
    simp only [Fml.sg, Bool.and_eq_true] at hb
    have h₁ := h _ hb.1 v
    have h₂ := h' _ hb.2 v
    cases b <;> simp_all [Fml.toEx, Ex.holds_and, Ex.holds_or, Fml.Holds]
  | imp φ ψ h h' =>
    intro b hb v
    simp only [Fml.sg, Bool.and_eq_true] at hb
    have h₁ := h _ hb.1 v
    have h₂ := h' _ hb.2 v
    cases b <;> simp_all [Fml.toEx, Ex.holds_and, Ex.holds_or, Fml.Holds, imp_iff_not_or]
  | bex t φ h =>
    intro b hb v
    simp only [Fml.sg, Bool.and_eq_true] at hb
    obtain ⟨rfl, hb⟩ := hb
    simp only [Fml.toEx, Ex.Holds, Fml.Holds, h _ hb, iff_true]
  | ball t φ h =>
    intro b hb v
    simp only [Fml.sg, Bool.and_eq_true, Bool.not_eq_true'] at hb
    obtain ⟨rfl, hb⟩ := hb
    simp only [Fml.toEx, Ex.Holds, Fml.Holds, h _ hb, Bool.false_eq_true, iff_false]
    push Not
    rfl

end Prenex

/-! ### Sentences -/

/-- The translation of a bounded existential formula into an `E₁` formula. -/
def Fml.toE₁ {n : ℕ} (φ : Fml (Fin n)) : lang.BoundedFormula Empty n := (φ.toEx true).toFormula id

theorem Fml.isE₁_toE₁ {n : ℕ} {φ : Fml (Fin n)} (h : φ.sg true) : Question.IsE₁ φ.toE₁ :=
  (φ.toEx true).isE₁_toFormula id (φ.ok_toEx true h)

theorem Fml.realize_toE₁ {M : Type u} [PAMinus M] {n : ℕ} {φ : Fml (Fin n)} (h : φ.sg true)
    (v : Empty → M) (xs : Fin n → M) :
    @BoundedFormula.Realize lang M (lstr M) Empty n φ.toE₁ v xs ↔ φ.Holds xs :=
  ((φ.toEx true).realize_toFormula id v xs).trans
    ((φ.holds_toEx true h xs).trans (iff_true_right rfl))

/-- The sentence which says that the bounded existential formula `φ` is true for all values of its
free variables. -/
def Fml.toSentence {n : ℕ} (φ : Fml (Fin n)) : lang.Sentence := φ.toE₁.alls

theorem Fml.models_toSentence {M : Type u} [PAMinus M] {n : ℕ} {φ : Fml (Fin n)}
    (h : φ.sg true) : @Sentence.Realize lang M (lstr M) φ.toSentence ↔
      ∀ v : Fin n → M, φ.Holds v := by
  let _ := lstr M
  refine BoundedFormula.realize_alls.trans (forall_congr' fun xs => ?_)
  exact Fml.realize_toE₁ h _ xs

theorem Fml.toSentence_mem {n : ℕ} {φ : Fml (Fin n)} (h : φ.sg true)
    (hφ : ∀ v : Fin n → ℕ, φ.Holds v) : φ.toSentence ∈ Question.trueForallE₁ :=
  ⟨by rw [← lstr_nat]; exact (Fml.models_toSentence h).2 hφ, n, φ.toE₁, Fml.isE₁_toE₁ h, rfl⟩

end P0025
