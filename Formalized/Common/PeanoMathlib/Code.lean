module

public import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding
public import Formalized.Common.PeanoMathlib.Formula

/-!
# The Gödel number of the translation of a formula is computable

The Gödel numbers of formulas in Foundation and those of `PA.code` are different numbers. This file
shows that there is a primitive recursive function that takes the Gödel number of a formula `φ` of
Foundation to the Gödel number of its translation `PA.toFormula φ true`
(`PA.exists_primrec_code`). It also shows that different formulas have different Gödel numbers
(`PA.code_injective`).

The function is defined by recursion on the Gödel number. It has two more arguments: the sign of
the translation, and the number of the bound variables, because these are counted from the other end
in the translation. `Primrec.exists_rec` is the principle of recursion that we use.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open FFL.FirstOrder (Semiterm Semiformula)
open Encodable

/-- **Recursion on smaller arguments.** Let `l b` be a list of arguments whose measure is smaller
than that of `b`. If `m`, `l` and `g` are primitive recursive, then there is a primitive recursive
function `f` such that `f b` is computed by `g` from `b` and the values of `f` at the arguments in
`l b`. -/
theorem Primrec.exists_rec {β σ : Type*} [Primcodable β] [Primcodable σ] {m : β → ℕ}
    {l : β → List β} {g : β → List σ → σ} (hm : Primrec m) (hl : Primrec l) (hg : Primrec₂ g)
    (hlt : ∀ b, ∀ b' ∈ l b, m b' < m b) :
    ∃ f : β → σ, Primrec f ∧ ∀ b, f b = g b ((l b).map f) := by
  have wf : WellFounded (InvImage (· < ·) m) := InvImage.wf m Nat.lt_wfRel.wf
  let f : β → σ := wf.fix fun b ih =>
    g b ((l b).attach.map fun b' : {x // x ∈ l b} => ih b'.1 (hlt b b'.1 b'.2))
  have hf (b : β) : f b = g b ((l b).map f) := by
    refine (wf.fix_eq _ b).trans (congrArg (g b) ?_)
    exact List.attach_map_val (l := l b) (f := f)
  exact ⟨f, Primrec.nat_omega_rec' f (g := fun b vs => some (g b vs)) hm hl
    (Primrec.option_some.comp hg) hlt fun b => congrArg some (hf b).symm, hf⟩

namespace PA

/-! ### The parts of a Gödel number of Foundation -/

section

/-- The Gödel numbers of Foundation have the form `Nat.pair k p + 1`, where `k` tells the last step
in the construction of the term or the formula. This is the number `k`. -/
def head (c : ℕ) : ℕ := (c - 1).unpair.1

/-- The number `p` in `Nat.pair k p + 1`. -/
def tail (c : ℕ) : ℕ := (c - 1).unpair.2

/-- The number of arguments of the function symbol or the relation symbol. -/
def arity (c : ℕ) : ℕ := (tail c).unpair.1

/-- The number of the function symbol or the relation symbol. -/
def symb (c : ℕ) : ℕ := (tail c).unpair.2.unpair.1

/-- The Gödel number of the first argument of a symbol with two arguments. -/
def arg₀ (c : ℕ) : ℕ := head (tail c).unpair.2.unpair.2

/-- The Gödel number of the second argument of a symbol with two arguments. -/
def arg₁ (c : ℕ) : ℕ := head (tail (tail c).unpair.2.unpair.2)

/-- The Gödel number of a term or an atomic formula that consists of a symbol and two arguments: `k`
is the kind of the expression, `s` the number of the symbol, and `x` and `y` are the numbers of the
arguments. -/
def bin (k s x y : ℕ) : ℕ :=
  Nat.pair k (Nat.pair 2 (Nat.pair s (Nat.pair x (Nat.pair y 0 + 1) + 1))) + 1

variable (k p a s x y : ℕ)

@[simp] theorem head_pair : head (Nat.pair k p + 1) = k := by simp [head]

@[simp] theorem tail_pair : tail (Nat.pair k p + 1) = p := by simp [tail]

@[simp] theorem arity_pair : arity (Nat.pair k (Nat.pair a p) + 1) = a := by simp [arity]

@[simp] theorem symb_pair : symb (Nat.pair k (Nat.pair a (Nat.pair s p)) + 1) = s := by simp [symb]

@[simp] theorem head_bin : head (bin k s x y) = k := by simp [bin]

@[simp] theorem arity_bin : arity (bin k s x y) = 2 := by simp [bin]

@[simp] theorem symb_bin : symb (bin k s x y) = s := by simp [bin]

@[simp] theorem arg₀_bin : arg₀ (bin k s x y) = x := by simp [bin, arg₀]

@[simp] theorem arg₁_bin : arg₁ (bin k s x y) = y := by simp [bin, arg₁]

theorem head_le (c : ℕ) : head c ≤ c := (Nat.unpair_left_le _).trans (Nat.sub_le _ _)

theorem tail_le (c : ℕ) : tail c ≤ c := (Nat.unpair_right_le _).trans (Nat.sub_le _ _)

theorem tail_lt {c : ℕ} (h : head c ≠ 0) : tail c < c := by
  have h₁ : c ≠ 0 := by rintro rfl; exact h rfl
  exact ((Nat.unpair_right_le _).trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero h₁) one_pos))

theorem arg₀_lt {c : ℕ} (h : head c ≠ 0) : arg₀ c < c :=
  (((head_le _).trans (Nat.unpair_right_le _)).trans (Nat.unpair_right_le _)).trans_lt (tail_lt h)

theorem arg₁_lt {c : ℕ} (h : head c ≠ 0) : arg₁ c < c :=
  ((((head_le _).trans (tail_le _)).trans (Nat.unpair_right_le _)).trans
    (Nat.unpair_right_le _)).trans_lt (tail_lt h)

variable {α : Type*} [Primcodable α] {f : α → ℕ}

@[primrec] theorem primrec_head (hf : Primrec f) : Primrec fun a => head (f a) := by
  unfold head
  primrec

@[primrec] theorem primrec_tail (hf : Primrec f) : Primrec fun a => tail (f a) := by
  unfold tail
  primrec

@[primrec] theorem primrec_arity (hf : Primrec f) : Primrec fun a => arity (f a) := by
  unfold arity
  primrec

@[primrec] theorem primrec_symb (hf : Primrec f) : Primrec fun a => symb (f a) := by
  unfold symb
  primrec

@[primrec] theorem primrec_arg₀ (hf : Primrec f) : Primrec fun a => arg₀ (f a) := by
  unfold arg₀
  primrec

@[primrec] theorem primrec_arg₁ (hf : Primrec f) : Primrec fun a => arg₁ (f a) :=
  primrec_head (primrec_tail (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.snd.comp (Primrec.unpair.comp (primrec_tail hf))))))

end

/-! ### Terms -/

/-- The arguments of the recursion for terms. An argument consists of the number of the bound
variables and of a Gödel number. -/
def termArgs (b : ℕ × ℕ) : List (ℕ × ℕ) :=
  if head b.2 = 2 then [(b.1, arg₀ b.2), (b.1, arg₁ b.2)] else []

/-- One step of the recursion for terms. -/
def termStep (b : ℕ × ℕ) (vs : List ℕ) : ℕ :=
  if head b.2 = 0 then Nat.pair 1 (b.1 - (tail b.2 + 1))
  else if head b.2 = 1 then Nat.pair 0 (tail b.2)
  else if arity b.2 = 0 then Nat.pair (2 + symb b.2) 0
  else Nat.pair (4 + symb b.2) (Nat.pair (vs.getD 0 0) (vs.getD 1 0))

theorem primrec_termArgs : Primrec termArgs := by
  unfold termArgs
  primrec

theorem primrec_termStep : Primrec₂ termStep := by
  unfold termStep
  primrec

theorem termArgs_lt (b : ℕ × ℕ) : ∀ b' ∈ termArgs b, b'.2 < b.2 := by
  obtain ⟨n, c⟩ := b
  intro b' hb'
  by_cases h : head c = 2
  · have h' : head c ≠ 0 := by rw [h]; decide
    rw [termArgs, ite_eq_left h, List.mem_pair] at hb'
    obtain hb' | hb' := hb'
    · rw [hb']; exact (arg₀_lt h' : arg₀ c < c)
    · rw [hb']; exact (arg₁_lt h' : arg₁ c < c)
  · rw [termArgs, ite_eq_right h] at hb'
    exact absurd hb' List.not_mem_nil

/-- There is a primitive recursive function that takes the number of the bound variables and the
Gödel number of a term `t` of Foundation to the Gödel number of the translation of `t`. -/
theorem exists_primrec_termCode : ∃ f : ℕ × ℕ → ℕ, Primrec f ∧
    ∀ {m n : ℕ} (t : Semiterm ℒₒᵣ (Fin m) n), f (n, encode t) = termCode (toTerm t) := by
  obtain ⟨f, hf, h⟩ := Primrec.exists_rec Primrec.snd primrec_termArgs primrec_termStep termArgs_lt
  refine ⟨f, hf, fun {m n} t => ?_⟩
  induction t with
  | bvar i =>
    have e : encode (Semiterm.bvar i : Semiterm ℒₒᵣ (Fin m) n) = Nat.pair 0 i + 1 := rfl
    rw [h, e]
    simp [termStep, toTerm, termCode, Fin.val_rev]
  | fvar x =>
    have e : encode (Semiterm.fvar x : Semiterm ℒₒᵣ (Fin m) n) = Nat.pair 1 x + 1 := rfl
    rw [h, e]
    simp [termStep, toTerm, termCode]
  | func g v ih =>
    have bin_eq (g : (ℒₒᵣ).Func 2) (v : Fin 2 → Semiterm ℒₒᵣ (Fin m) n)
        (ih : ∀ i, f (n, encode (v i)) = termCode (toTerm (v i))) :
        f (n, encode (Semiterm.func g v)) = Nat.pair (4 + encode g)
          (Nat.pair (termCode (toTerm (v 0))) (termCode (toTerm (v 1)))) := by
      have e : encode (Semiterm.func g v) = bin 2 (encode g) (encode (v 0)) (encode (v 1)) := rfl
      rw [h, e]
      simp [termStep, termArgs, ih]
    cases g with
    | zero =>
      have e : encode (Semiterm.func .zero v : Semiterm ℒₒᵣ (Fin m) n) =
        Nat.pair 2 (Nat.pair 0 (Nat.pair 0 0)) + 1 := rfl
      rw [h, e]
      simp [termStep, toTerm, toFunc, termCode]
    | one =>
      have e : encode (Semiterm.func .one v : Semiterm ℒₒᵣ (Fin m) n) =
        Nat.pair 2 (Nat.pair 0 (Nat.pair 1 0)) + 1 := rfl
      rw [h, e]
      simp [termStep, toTerm, toFunc, termCode]
    | add => exact (bin_eq .add v ih).trans (by simp [toTerm, toFunc, termCode]; rfl)
    | mul => exact (bin_eq .mul v ih).trans (by simp [toTerm, toFunc, termCode]; rfl)

/-! ### Formulas -/

/-- The Gödel number of `PA.signed b s χ`, where `c` is the Gödel number of `χ`. -/
def signedCode (b s : Bool) (c : ℕ) : ℕ :=
  if b = s then c else Nat.pair 3 (Nat.pair c (Nat.pair 0 0))

theorem code_signed {m n : ℕ} (b s : Bool) (χ : lang.BoundedFormula (Fin m) n) :
    code (signed b s χ) = signedCode b s (code χ) := by
  unfold signed signedCode
  split_ifs
  · rfl
  · simp [code]

@[primrec] theorem primrec_signedCode {α : Type*} [Primcodable α] {b : α → Bool} {f : α → ℕ}
    (hb : Primrec b) (s : Bool) (hf : Primrec f) : Primrec fun a => signedCode (b a) s (f a) := by
  unfold signedCode
  primrec

/-- The arguments of the recursion for formulas. An argument consists of a sign, of the number of
the bound variables and of a Gödel number. -/
def formulaArgs (b : Bool × ℕ × ℕ) : List (Bool × ℕ × ℕ) :=
  if head b.2.2 = 4 then
    [(true, b.2.1, (tail b.2.2).unpair.1), (false, b.2.1, (tail b.2.2).unpair.2)]
  else if head b.2.2 = 5 then
    [(false, b.2.1, (tail b.2.2).unpair.1), (true, b.2.1, (tail b.2.2).unpair.2)]
  else if head b.2.2 = 6 then [(true, b.2.1 + 1, tail b.2.2)]
  else if head b.2.2 = 7 then [(false, b.2.1 + 1, tail b.2.2)]
  else []

/-- The Gödel number of the translation of an atomic formula, where `t` computes the Gödel numbers
of the translations of its terms. -/
def atomCode (t : ℕ × ℕ → ℕ) (n c : ℕ) : ℕ :=
  Nat.pair (1 + symb c) (Nat.pair (t (n, arg₀ c)) (t (n, arg₁ c)))

/-- One step of the recursion for formulas. -/
def formulaStep (t : ℕ × ℕ → ℕ) (b : Bool × ℕ × ℕ) (vs : List ℕ) : ℕ :=
  if head b.2.2 = 0 then signedCode b.1 true (atomCode t b.2.1 b.2.2)
  else if head b.2.2 = 1 then signedCode b.1 false (atomCode t b.2.1 b.2.2)
  else if head b.2.2 = 2 then signedCode b.1 false (Nat.pair 0 0)
  else if head b.2.2 = 3 then signedCode b.1 true (Nat.pair 0 0)
  else if head b.2.2 = 4 then
    signedCode b.1 false (Nat.pair 3 (Nat.pair (vs.getD 0 0) (vs.getD 1 0)))
  else if head b.2.2 = 5 then
    signedCode b.1 true (Nat.pair 3 (Nat.pair (vs.getD 0 0) (vs.getD 1 0)))
  else if head b.2.2 = 6 then signedCode b.1 true (Nat.pair 4 (vs.getD 0 0))
  else signedCode b.1 false (Nat.pair 4 (vs.getD 0 0))

theorem primrec_formulaArgs : Primrec formulaArgs := by
  unfold formulaArgs
  primrec

theorem primrec_formulaStep {t : ℕ × ℕ → ℕ} (ht : Primrec t) : Primrec₂ (formulaStep t) := by
  have h (b : Bool) : Primrec fun _ : (Bool × ℕ × ℕ) × List ℕ => b := Primrec.const b
  unfold formulaStep atomCode
  primrec

theorem formulaArgs_lt (b : Bool × ℕ × ℕ) : ∀ b' ∈ formulaArgs b, b'.2.2 < b.2.2 := by
  obtain ⟨s, n, c⟩ := b
  have h₁ : (tail c).unpair.1 ≤ tail c := Nat.unpair_left_le _
  have h₂ : (tail c).unpair.2 ≤ tail c := Nat.unpair_right_le _
  have h₃ : head c ≠ 0 → tail c < c := tail_lt
  intro b' hb'
  unfold formulaArgs at hb'
  split_ifs at hb' with h h h h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb' <;>
    first
    | (obtain rfl | rfl := hb' <;> exact lt_of_le_of_lt (by assumption) (h₃ (by rw [h]; decide)))
    | (subst hb'; exact h₃ (by rw [h]; decide))

/-- There is a primitive recursive function that takes the sign `b`, the number of the bound
variables and the Gödel number of a formula `φ` of Foundation to the Gödel number of the translation
of `φ`. -/
theorem exists_primrec_formulaCode : ∃ f : Bool × ℕ × ℕ → ℕ, Primrec f ∧
    ∀ {m n : ℕ} (φ : Semiformula ℒₒᵣ (Fin m) n) (b : Bool),
      f (b, n, encode φ) = code (toFormula φ b) := by
  obtain ⟨t, ht, htt⟩ := exists_primrec_termCode
  obtain ⟨f, hf, h⟩ := Primrec.exists_rec (Primrec.snd.comp Primrec.snd) primrec_formulaArgs
    (primrec_formulaStep ht) formulaArgs_lt
  refine ⟨f, hf, fun {m n} φ b => ?_⟩
  have atom_eq {n : ℕ} (R : (ℒₒᵣ).Rel 2) (v : Fin 2 → Semiterm ℒₒᵣ (Fin m) n) (k : ℕ) :
      atomCode t n (bin k (encode R) (encode (v 0)) (encode (v 1))) = code (atom R v) := by
    cases R <;> simp [atomCode, atom, code, htt] <;> rfl
  have rel_eq {n : ℕ} (R : (ℒₒᵣ).Rel 2) (v : Fin 2 → Semiterm ℒₒᵣ (Fin m) n) (b : Bool) :
      f (b, n, encode (Semiformula.rel R v)) = code (toFormula (.rel R v) b) := by
    have e : encode (Semiformula.rel R v) = bin 0 (encode R) (encode (v 0)) (encode (v 1)) := rfl
    rw [h, e, toFormula, code_signed, ← atom_eq R v 0]
    simp [formulaStep]
  have nrel_eq {n : ℕ} (R : (ℒₒᵣ).Rel 2) (v : Fin 2 → Semiterm ℒₒᵣ (Fin m) n) (b : Bool) :
      f (b, n, encode (Semiformula.nrel R v)) = code (toFormula (.nrel R v) b) := by
    have e : encode (Semiformula.nrel R v) = bin 1 (encode R) (encode (v 0)) (encode (v 1)) := rfl
    rw [h, e, toFormula, code_signed, ← atom_eq R v 1]
    simp [formulaStep]
  induction φ generalizing b with
  | @verum n =>
    have e : encode (Semiformula.verum : Semiformula ℒₒᵣ (Fin m) n) = Nat.pair 2 0 + 1 := rfl
    rw [h, e]
    simp [formulaStep, toFormula, code_signed, code]
  | @falsum n =>
    have e : encode (Semiformula.falsum : Semiformula ℒₒᵣ (Fin m) n) = Nat.pair 3 0 + 1 := rfl
    rw [h, e]
    simp [formulaStep, toFormula, code_signed, code]
  | rel R v => cases R <;> exact rel_eq _ v b
  | nrel R v => cases R <;> exact nrel_eq _ v b
  | and φ ψ ih₁ ih₂ =>
    have e : encode (Semiformula.and φ ψ) = Nat.pair 4 (Nat.pair (encode φ) (encode ψ)) + 1 := rfl
    rw [h, e]
    simp [formulaStep, formulaArgs, toFormula, code_signed, code, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    have e : encode (Semiformula.or φ ψ) = Nat.pair 5 (Nat.pair (encode φ) (encode ψ)) + 1 := rfl
    rw [h, e]
    simp [formulaStep, formulaArgs, toFormula, code_signed, code, ih₁, ih₂]
  | all φ ih =>
    have e : encode (Semiformula.all φ) = Nat.pair 6 (encode φ) + 1 := rfl
    rw [h, e]
    simp [formulaStep, formulaArgs, toFormula, code_signed, code, ih]
  | exs φ ih =>
    have e : encode (Semiformula.exs φ) = Nat.pair 7 (encode φ) + 1 := rfl
    rw [h, e]
    simp [formulaStep, formulaArgs, toFormula, code_signed, code, ih]

/-- There is a primitive recursive function that takes the Gödel number of a formula `φ` of
Foundation with `n` variables to the Gödel number of its translation. -/
theorem exists_primrec_code (n : ℕ) : ∃ f : ℕ → ℕ, Primrec f ∧
    ∀ {m : ℕ} (φ : Semiformula ℒₒᵣ (Fin m) n), f (encode φ) = code (toFormula φ true) := by
  obtain ⟨f, hf, h⟩ := exists_primrec_formulaCode
  exact ⟨fun c => f (true, n, c), hf.comp ((Primrec.const true).pair
    ((Primrec.const n).pair Primrec.id)), fun φ => h φ true⟩

/-! ### Different formulas have different Gödel numbers -/

theorem termCode_injective {m n : ℕ} :
    Function.Injective (termCode : lang.Term (Fin m ⊕ Fin n) → ℕ) := by
  intro t
  induction t with
  | var x =>
    rintro (y | ⟨g, w⟩) h
    · obtain x | x := x <;> obtain y | y := y <;>
        simp [termCode, Nat.pair_eq_pair, Fin.val_inj] at h ⊢ <;> exact h
    · obtain x | x := x <;> cases g <;> simp [termCode, Nat.pair_eq_pair] at h
  | func g v ih =>
    rintro (y | ⟨g', w⟩) h
    · obtain y | y := y <;> cases g <;> simp [termCode, Nat.pair_eq_pair] at h
    · cases g <;> cases g' <;> simp only [termCode, Nat.pair_eq_pair] at h <;>
        first
        | exact congrArg _ (Subsingleton.elim v w)
        | exact absurd h.1 (by decide)
        | exact congrArg _ (funext fun i => by
            obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
            · exact ih 0 h.2.1
            · exact ih 1 h.2.2)

theorem code_injective {m n : ℕ} :
    Function.Injective (code : lang.BoundedFormula (Fin m) n → ℕ) := by
  intro φ
  induction φ with
  | falsum =>
    rintro (_ | ⟨t₁, t₂⟩ | ⟨⟨⟩, t⟩ | ⟨ψ₁, ψ₂⟩ | ψ) h
    · rfl
    all_goals simp [code, Nat.pair_eq_pair] at h
  | equal s₁ s₂ =>
    rintro (_ | ⟨t₁, t₂⟩ | ⟨⟨⟩, t⟩ | ⟨ψ₁, ψ₂⟩ | ψ) h <;> simp [code, Nat.pair_eq_pair] at h
    rw [termCode_injective h.1, termCode_injective h.2]
  | rel R s =>
    cases R
    rintro (_ | ⟨t₁, t₂⟩ | ⟨⟨⟩, t⟩ | ⟨ψ₁, ψ₂⟩ | ψ) h <;> simp [code, Nat.pair_eq_pair] at h
    refine congrArg _ (funext fun i => ?_)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact termCode_injective h.1
    · exact termCode_injective h.2
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rintro (_ | ⟨t₁, t₂⟩ | ⟨⟨⟩, t⟩ | ⟨ψ₁, ψ₂⟩ | ψ) h <;> simp [code, Nat.pair_eq_pair] at h
    rw [ih₁ h.1, ih₂ h.2]
  | all φ ih =>
    rintro (_ | ⟨t₁, t₂⟩ | ⟨⟨⟩, t⟩ | ⟨ψ₁, ψ₂⟩ | ψ) h <;> simp [code, Nat.pair_eq_pair] at h
    rw [ih h]

end PA
