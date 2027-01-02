module

public import Formalized.P0025.Dichotomy.Models

/-!
# P0025: formulas and the relations that they define

The formulas of this file are built from equations and inequalities between terms with the
connectives and the bounded quantifiers `∃ x ≤ t` and `∀ x ≤ t`. The free variables of a formula are
indexed by a set `α`, and a quantifier binds the variable `none` of a formula with the free
variables `Option α`.

* `P0025.Trm` and `P0025.Fml` are the terms and the formulas, and `P0025.Fml.Holds` is the truth of
  a formula in a model of `PA⁻`, for models in every universe.
* `P0025.Fml.sg true` recognizes the bounded existential formulas, `P0025.Fml.sg false` the bounded
  universal formulas (both closed under conjunctions and disjunctions), and `P0025.Fml.qf` the
  quantifier-free formulas.
* `P0025.Fml.holds_comp_iff`: formulas are absolute for initial segments.
* `P0025.Fml.toFormula` translates a formula into a `Δ₀` formula of the language `{0, S, +, ·, <}`.
* `P0025.Fml.toE₁` translates a bounded existential formula into an `E₁` formula of this language.

A relation is written in ordinary notation. The tactic `reify` finds a formula that defines it, as
an element of `P0025.Defn`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v

namespace P0025

open Question

/-! ### Terms and formulas -/

/-- Terms with the variables `α`. -/
inductive Trm (α : Type) : Type
  | var (k : α) : Trm α
  | zero : Trm α
  | one : Trm α
  | num (n : ℕ) : Trm α
  | add (s t : Trm α) : Trm α
  | mul (s t : Trm α) : Trm α

/-- Formulas with bounded quantifiers and the free variables `α`. -/
inductive Fml : Type → Type 1
  | eq {α : Type} (s t : Trm α) : Fml α
  | le {α : Type} (s t : Trm α) : Fml α
  | lt {α : Type} (s t : Trm α) : Fml α
  | not {α : Type} (φ : Fml α) : Fml α
  | and {α : Type} (φ ψ : Fml α) : Fml α
  | or {α : Type} (φ ψ : Fml α) : Fml α
  | imp {α : Type} (φ ψ : Fml α) : Fml α
  | bex {α : Type} (t : Trm α) (φ : Fml (Option α)) : Fml α
  | ball {α : Type} (t : Trm α) (φ : Fml (Option α)) : Fml α

/-- The assignment that extends `v` by the value `x` of the variable `none`. -/
abbrev push {α : Type} {M : Type u} (x : M) (v : α → M) : Option α → M := fun o => o.elim x v

section Semantics

variable {M : Type u} [PAMinus M] {N : Type v} [PAMinus N]

/-- The value of a term. -/
def Trm.val {α : Type} : Trm α → (α → M) → M
  | .var k, v => v k
  | .zero, _ => 0
  | .one, _ => 1
  | .num n, _ => n
  | .add s t, v => s.val v + t.val v
  | .mul s t, v => s.val v * t.val v

/-- The truth of a formula. -/
def Fml.Holds : ∀ {α : Type}, Fml α → (α → M) → Prop
  | _, .eq s t, v => s.val v = t.val v
  | _, .le s t, v => s.val v ≤ t.val v
  | _, .lt s t, v => s.val v < t.val v
  | _, .not φ, v => ¬ φ.Holds v
  | _, .and φ ψ, v => φ.Holds v ∧ ψ.Holds v
  | _, .or φ ψ, v => φ.Holds v ∨ ψ.Holds v
  | _, .imp φ ψ, v => φ.Holds v → ψ.Holds v
  | _, .bex t φ, v => ∃ x ≤ t.val v, φ.Holds (push x v)
  | _, .ball t φ, v => ∀ x ≤ t.val v, φ.Holds (push x v)

omit [PAMinus M] [PAMinus N] in
theorem push_comp {α : Type} (f : N → M) (x : N) (v : α → N) :
    push (f x) (f ∘ v) = f ∘ push x v := by
  funext o; cases o <;> rfl

theorem Trm.val_comp {α : Type} (f : N →+* M) (t : Trm α) (v : α → N) :
    t.val (f ∘ v) = f (t.val v) := by
  induction t with
  | var k => rfl
  | zero => exact (map_zero f).symm
  | one => exact (map_one f).symm
  | num n => exact (map_natCast f n).symm
  | add s t hs ht => exact (congrArg₂ (· + ·) hs ht).trans (map_add f _ _).symm
  | mul s t hs ht => exact (congrArg₂ (· * ·) hs ht).trans (map_mul f _ _).symm

end Semantics

/-! ### Classes of formulas -/

/-- `φ.qf` says that `φ` is quantifier-free. -/
def Fml.qf : ∀ {α : Type}, Fml α → Bool
  | _, .eq _ _ => true
  | _, .le _ _ => true
  | _, .lt _ _ => true
  | _, .not φ => φ.qf
  | _, .and φ ψ => φ.qf && ψ.qf
  | _, .or φ ψ => φ.qf && ψ.qf
  | _, .imp φ ψ => φ.qf && ψ.qf
  | _, .bex _ _ => false
  | _, .ball _ _ => false

/-- `φ.sg true` says that `φ` is a bounded existential formula, and `φ.sg false` says that `φ` is a
bounded universal formula. -/
def Fml.sg : Bool → ∀ {α : Type}, Fml α → Bool
  | _, _, .eq _ _ => true
  | _, _, .le _ _ => true
  | _, _, .lt _ _ => true
  | b, _, .not φ => φ.sg (!b)
  | b, _, .and φ ψ => φ.sg b && ψ.sg b
  | b, _, .or φ ψ => φ.sg b && ψ.sg b
  | b, _, .imp φ ψ => φ.sg (!b) && ψ.sg b
  | b, _, .bex _ φ => b && φ.sg b
  | b, _, .ball _ φ => !b && φ.sg b

/-- Formulas are absolute for initial segments. -/
theorem Fml.holds_comp_iff {M : Type u} [PAMinus M] {N : Type v} [PAMinus N] {f : N →+* M}
    (hf : IsInitial f) {α : Type} (φ : Fml α) :
    ∀ v : α → N, φ.Holds (f ∘ v) ↔ φ.Holds v := by
  induction φ with
  | eq s t =>
    intro v
    simp only [Fml.Holds, Trm.val_comp, hf.strictMono.injective.eq_iff]
  | le s t => exact fun v => by simp only [Fml.Holds, Trm.val_comp, hf.strictMono.le_iff_le]
  | lt s t => exact fun v => by simp only [Fml.Holds, Trm.val_comp, hf.strictMono.lt_iff_lt]
  | not φ h => exact fun v => not_congr (h v)
  | and φ ψ h h' => exact fun v => and_congr (h v) (h' v)
  | or φ ψ h h' => exact fun v => or_congr (h v) (h' v)
  | imp φ ψ h h' => exact fun v => imp_congr (h v) (h' v)
  | bex t φ h =>
    refine fun v => ⟨fun ⟨x, hx, hφ⟩ => ?_, fun ⟨x, hx, hφ⟩ => ⟨f x, ?_, ?_⟩⟩
    · rw [Trm.val_comp] at hx
      obtain ⟨z, hz, rfl⟩ := hf.exists_le_eq hx
      exact ⟨z, hz, (h _).1 (push_comp f z v ▸ hφ)⟩
    · rw [Trm.val_comp]; exact hf.strictMono.monotone hx
    · exact push_comp f x v ▸ (h _).2 hφ
  | ball t φ h =>
    refine fun v => ⟨fun hφ x hx => (h _).1 (push_comp f x v ▸ hφ (f x) ?_), fun hφ x hx => ?_⟩
    · rw [Trm.val_comp]; exact hf.strictMono.monotone hx
    · rw [Trm.val_comp] at hx
      obtain ⟨z, hz, rfl⟩ := hf.exists_le_eq hx
      exact push_comp f z v ▸ (h _).2 (hφ z hz)

/-- Bounded existential formulas are preserved upwards, bounded universal formulas downwards. -/
theorem Fml.holds_comp_of_sg {M : Type u} [PAMinus M] {N : Type v} [PAMinus N] {f : N →+* M}
    (hf : StrictMono f) {α : Type} (φ : Fml α) : ∀ v : α → N,
    (φ.sg true → φ.Holds v → φ.Holds (f ∘ v)) ∧ (φ.sg false → φ.Holds (f ∘ v) → φ.Holds v) := by
  induction φ with
  | eq s t => exact fun v => by simp [Fml.Holds, Trm.val_comp, hf.injective.eq_iff]
  | le s t => exact fun v => by simp [Fml.Holds, Trm.val_comp, hf.le_iff_le]
  | lt s t => exact fun v => by simp [Fml.Holds, Trm.val_comp, hf.lt_iff_lt]
  | not φ h =>
    exact fun v => ⟨fun hs hv hv' => hv ((h v).2 hs hv'), fun hs hv hv' => hv ((h v).1 hs hv')⟩
  | and φ ψ h h' =>
    intro v
    simp only [Fml.sg, Bool.and_eq_true]
    exact ⟨fun hs hv => ⟨(h v).1 hs.1 hv.1, (h' v).1 hs.2 hv.2⟩, fun hs hv =>
      ⟨(h v).2 hs.1 hv.1, (h' v).2 hs.2 hv.2⟩⟩
  | or φ ψ h h' =>
    intro v
    simp only [Fml.sg, Bool.and_eq_true]
    exact ⟨fun hs hv => hv.imp ((h v).1 hs.1) ((h' v).1 hs.2), fun hs hv =>
      hv.imp ((h v).2 hs.1) ((h' v).2 hs.2)⟩
  | imp φ ψ h h' =>
    intro v
    simp only [Fml.sg, Bool.and_eq_true]
    exact ⟨fun hs hv hφ => (h' v).1 hs.2 (hv ((h v).2 hs.1 hφ)), fun hs hv hφ =>
      (h' v).2 hs.2 (hv ((h v).1 hs.1 hφ))⟩
  | bex t φ h =>
    refine fun v => ⟨fun hs ⟨x, hx, hφ⟩ => ⟨f x, ?_, ?_⟩, fun hs => by simp [Fml.sg] at hs⟩
    · rw [Trm.val_comp]; exact hf.monotone hx
    · exact push_comp f x v ▸ (h _).1 (by simpa [Fml.sg] using hs) hφ
  | ball t φ h =>
    refine fun v => ⟨fun hs => by simp [Fml.sg] at hs, fun hs hφ x hx => (h _).2
      (by simpa [Fml.sg] using hs) (push_comp f x v ▸ hφ (f x) ?_)⟩
    rw [Trm.val_comp]; exact hf.monotone hx

/-! ### Finding formulas -/

/-- A term that gives the function `f`. (The function is considered for the models in `Type`, but
the term has the same meaning in all models.) -/
structure DTrm (α : Type) (f : ∀ (M : Type) [PAMinus M], (α → M) → M) where
  /-- The term. -/
  trm : Trm α
  val_eq : ∀ (M : Type) [PAMinus M] (v : α → M), trm.val v = f M v

/-- A formula that defines the relation `R`. (The relation is considered for the models in `Type`,
but the formula has the same meaning in all models.) -/
structure Defn (α : Type) (R : ∀ (M : Type) [PAMinus M], (α → M) → Prop) where
  /-- The formula. -/
  fml : Fml α
  holds_iff : ∀ (M : Type) [PAMinus M] (v : α → M), fml.Holds v ↔ R M v

namespace DTrm

variable {α : Type} {f g : ∀ (M : Type) [PAMinus M], (α → M) → M}

/-- A variable. -/
def var (k : α) : DTrm α fun _ _ v => v k := ⟨.var k, fun _ _ _ => rfl⟩

/-- The number `0`. -/
def zero : DTrm α fun _ _ _ => 0 := ⟨.zero, fun _ _ _ => rfl⟩

/-- The number `1`. -/
def one : DTrm α fun _ _ _ => 1 := ⟨.one, fun _ _ _ => rfl⟩

/-- A numeral. -/
def ofNat (n : ℕ) [n.AtLeastTwo] : DTrm α fun _ _ _ => OfNat.ofNat n :=
  ⟨.num (OfNat.ofNat n), fun _ _ _ => rfl⟩

/-- A sum. -/
def add (hf : DTrm α f) (hg : DTrm α g) : DTrm α fun M _ v => f M v + g M v :=
  ⟨.add hf.trm hg.trm, fun M _ v => congrArg₂ (· + ·) (hf.val_eq M v) (hg.val_eq M v)⟩

/-- A product. -/
def mul (hf : DTrm α f) (hg : DTrm α g) : DTrm α fun M _ v => f M v * g M v :=
  ⟨.mul hf.trm hg.trm, fun M _ v => congrArg₂ (· * ·) (hf.val_eq M v) (hg.val_eq M v)⟩

end DTrm

namespace Defn

variable {α : Type} {f g : ∀ (M : Type) [PAMinus M], (α → M) → M}
  {P Q : ∀ (M : Type) [PAMinus M], (α → M) → Prop}

/-- An equation. -/
def eq (hf : DTrm α f) (hg : DTrm α g) : Defn α fun M _ v => f M v = g M v :=
  ⟨.eq hf.trm hg.trm, fun M _ v => by simp only [Fml.Holds, hf.val_eq, hg.val_eq]⟩

/-- An inequality `≤`. -/
def le (hf : DTrm α f) (hg : DTrm α g) : Defn α fun M _ v => f M v ≤ g M v :=
  ⟨.le hf.trm hg.trm, fun M _ v => by simp only [Fml.Holds, hf.val_eq, hg.val_eq]⟩

/-- An inequality `<`. -/
def lt (hf : DTrm α f) (hg : DTrm α g) : Defn α fun M _ v => f M v < g M v :=
  ⟨.lt hf.trm hg.trm, fun M _ v => by simp only [Fml.Holds, hf.val_eq, hg.val_eq]⟩

/-- An inequality `≠`. -/
def ne (hf : DTrm α f) (hg : DTrm α g) : Defn α fun M _ v => f M v ≠ g M v :=
  ⟨.not (.eq hf.trm hg.trm), fun M _ v => by simp only [Fml.Holds, hf.val_eq, hg.val_eq, ne_eq]⟩

/-- A negation. -/
def not (hP : Defn α P) : Defn α fun M _ v => ¬ P M v :=
  ⟨.not hP.fml, fun M _ v => not_congr (hP.holds_iff M v)⟩

/-- A conjunction. -/
def and (hP : Defn α P) (hQ : Defn α Q) : Defn α fun M _ v => P M v ∧ Q M v :=
  ⟨.and hP.fml hQ.fml, fun M _ v => and_congr (hP.holds_iff M v) (hQ.holds_iff M v)⟩

/-- A disjunction. -/
def or (hP : Defn α P) (hQ : Defn α Q) : Defn α fun M _ v => P M v ∨ Q M v :=
  ⟨.or hP.fml hQ.fml, fun M _ v => or_congr (hP.holds_iff M v) (hQ.holds_iff M v)⟩

/-- An implication. -/
def imp (hP : Defn α P) (hQ : Defn α Q) : Defn α fun M _ v => P M v → Q M v :=
  ⟨.imp hP.fml hQ.fml, fun M _ v => imp_congr (hP.holds_iff M v) (hQ.holds_iff M v)⟩

variable {R : ∀ (M : Type) [PAMinus M], M → (α → M) → Prop}

/-- A bounded existential quantifier. -/
def bex (hf : DTrm α f) (hR : Defn (Option α) fun M _ w => R M (w none) fun k => w (some k)) :
    Defn α fun M _ v => ∃ x ≤ f M v, R M x v :=
  ⟨.bex hf.trm hR.fml, fun M _ v => by simp only [Fml.Holds, hf.val_eq, hR.holds_iff]; rfl⟩

/-- A bounded universal quantifier. -/
def ball (hf : DTrm α f) (hR : Defn (Option α) fun M _ w => R M (w none) fun k => w (some k)) :
    Defn α fun M _ v => ∀ x ≤ f M v, R M x v :=
  ⟨.ball hf.trm hR.fml, fun M _ v => by simp only [Fml.Holds, hf.val_eq, hR.holds_iff]; rfl⟩

end Defn

/-- The tactic `reify` finds a formula that defines a relation which is written in ordinary
notation. It can be given rules for relations and functions that are defined by the user:
`reify [rule₁, rule₂]`. -/
syntax "reify" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| reify) => `(tactic| reify [])
  | `(tactic| reify [$ts,*]) => do
    let ts := ts.getElems
    `(tactic| repeat' (with_reducible first
      $[| apply $ts]*
      | exact DTrm.var _ | exact DTrm.zero | exact DTrm.one | exact DTrm.ofNat _
      | apply DTrm.add | apply DTrm.mul
      | apply Defn.bex | apply Defn.ball | apply Defn.and | apply Defn.or | apply Defn.eq
      | apply Defn.ne | apply Defn.le | apply Defn.lt | apply Defn.not | apply Defn.imp))

example : Defn (Fin 2) fun _ _ v => ∀ x ≤ v 0 + 2, x * x ≤ v 1 → ∃ y ≤ x, y + v 1 = 3 * x := by
  reify

end P0025
