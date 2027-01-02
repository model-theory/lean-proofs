module

public import Formalized.P0025.Dichotomy.Main
public import Mathlib.Algebra.BigOperators.Fin
import Formalized.P0025.Sentences.Overspill
import Formalized.P0025.Tennenbaum.Code

/-!
# P0025: relations that are given by bounded formulas

Let `M` be a model of `PA⁻`. We say that a function on `M` is given by a term, or that a relation on
`M` is given by a bounded formula, if there are such a term and such a formula (`P0025.IsTrm`,
`P0025.IsExpr`). We prove the closure properties that we need in order to see this for relations
that are written in ordinary notation, with blocks of quantifiers and sums of a fixed length.

If `M` satisfies induction, then the least number principle (`P0025.IsExpr.exists_least`) and
overspill (`P0025.IsExpr.overspill`) are true for these relations.
-/

@[expose] public section

open FirstOrder

universe u

namespace P0025

open Question

variable {M : Type u} [PAMinus M] {α β : Type}

/-- The function `F` is given by a term. -/
def IsTrm (F : (α → M) → M) : Prop := ∃ t : Trm α, ∀ v, t.val v = F v

/-- The relation `R` is given by a bounded formula. -/
def IsExpr (R : (α → M) → Prop) : Prop := ∃ φ : Fml α, ∀ v, φ.Holds v ↔ R v

namespace IsTrm

variable {F G : (α → M) → M}

theorem var (a : α) : IsTrm fun v : α → M => v a := ⟨.var a, fun _ => rfl⟩

theorem natCast (n : ℕ) : IsTrm fun _ : α → M => (n : M) := ⟨.num n, fun _ => rfl⟩

theorem zero : IsTrm fun _ : α → M => (0 : M) := ⟨.zero, fun _ => rfl⟩

theorem one : IsTrm fun _ : α → M => (1 : M) := ⟨.one, fun _ => rfl⟩

theorem ofNat (n : ℕ) [n.AtLeastTwo] : IsTrm fun _ : α → M => (OfNat.ofNat n : M) :=
  ⟨.num (OfNat.ofNat n), fun _ => rfl⟩

theorem add (hF : IsTrm F) (hG : IsTrm G) : IsTrm fun v => F v + G v := by
  obtain ⟨s, hs⟩ := hF
  obtain ⟨t, ht⟩ := hG
  exact ⟨.add s t, fun v => congrArg₂ (· + ·) (hs v) (ht v)⟩

theorem mul (hF : IsTrm F) (hG : IsTrm G) : IsTrm fun v => F v * G v := by
  obtain ⟨s, hs⟩ := hF
  obtain ⟨t, ht⟩ := hG
  exact ⟨.mul s t, fun v => congrArg₂ (· * ·) (hs v) (ht v)⟩

theorem sum : ∀ {k : ℕ} {F : Fin k → (α → M) → M}, (∀ i, IsTrm (F i)) →
    IsTrm fun v => ∑ i, F i v
  | 0, _, _ => by simpa using zero
  | k + 1, F, h => by
    simp only [Fin.sum_univ_succ]
    exact (h 0).add (sum fun i => h i.succ)

/-- Renaming of variables. -/
theorem rename (hF : IsTrm F) (e : α → β) : IsTrm fun w : β → M => F fun a => w (e a) := by
  obtain ⟨t, ht⟩ := hF
  exact ⟨t.map e, fun w => (Trm.val_map _ _ _).trans (ht _)⟩

/-- A term, considered as a term with one more variable. -/
theorem weaken (hF : IsTrm F) : IsTrm fun w : Option α → M => F fun a => w (some a) :=
  hF.rename some

end IsTrm

namespace IsExpr

variable {F G : (α → M) → M} {R S : (α → M) → Prop}

theorem eq (hF : IsTrm F) (hG : IsTrm G) : IsExpr fun v => F v = G v := by
  obtain ⟨s, hs⟩ := hF
  obtain ⟨t, ht⟩ := hG
  exact ⟨.eq s t, fun v => by rw [Fml.Holds, hs, ht]⟩

theorem le (hF : IsTrm F) (hG : IsTrm G) : IsExpr fun v => F v ≤ G v := by
  obtain ⟨s, hs⟩ := hF
  obtain ⟨t, ht⟩ := hG
  exact ⟨.le s t, fun v => by rw [Fml.Holds, hs, ht]⟩

theorem not (hR : IsExpr R) : IsExpr fun v => ¬ R v := by
  obtain ⟨φ, hφ⟩ := hR
  exact ⟨.not φ, fun v => not_congr (hφ v)⟩

theorem and (hR : IsExpr R) (hS : IsExpr S) : IsExpr fun v => R v ∧ S v := by
  obtain ⟨φ, hφ⟩ := hR
  obtain ⟨ψ, hψ⟩ := hS
  exact ⟨.and φ ψ, fun v => and_congr (hφ v) (hψ v)⟩

theorem or (hR : IsExpr R) (hS : IsExpr S) : IsExpr fun v => R v ∨ S v := by
  obtain ⟨φ, hφ⟩ := hR
  obtain ⟨ψ, hψ⟩ := hS
  exact ⟨.or φ ψ, fun v => or_congr (hφ v) (hψ v)⟩

theorem imp (hR : IsExpr R) (hS : IsExpr S) : IsExpr fun v => R v → S v := by
  obtain ⟨φ, hφ⟩ := hR
  obtain ⟨ψ, hψ⟩ := hS
  exact ⟨.imp φ ψ, fun v => imp_congr (hφ v) (hψ v)⟩

/-- Renaming of variables. -/
theorem comp (hR : IsExpr R) (e : α → β) : IsExpr fun v : β → M => R (v ∘ e) := by
  obtain ⟨φ, hφ⟩ := hR
  exact ⟨φ.map e, fun v => (φ.holds_map e v).trans (hφ _)⟩

theorem bex {R : M → (α → M) → Prop} (hF : IsTrm F)
    (hR : IsExpr fun w : Option α → M => R (w none) fun a => w (some a)) :
    IsExpr fun v => ∃ x ≤ F v, R x v := by
  obtain ⟨t, ht⟩ := hF
  obtain ⟨φ, hφ⟩ := hR
  refine ⟨.bex t φ, fun v => ?_⟩
  rw [Fml.Holds, ht]
  exact exists_congr fun x => and_congr Iff.rfl (hφ (push x v))

theorem ball {R : M → (α → M) → Prop} (hF : IsTrm F)
    (hR : IsExpr fun w : Option α → M => R (w none) fun a => w (some a)) :
    IsExpr fun v => ∀ x ≤ F v, R x v := by
  obtain ⟨t, ht⟩ := hF
  obtain ⟨φ, hφ⟩ := hR
  refine ⟨.ball t φ, fun v => ?_⟩
  rw [Fml.Holds, ht]
  exact forall_congr' fun x => imp_congr Iff.rfl (hφ (push x v))

/-- A block of `k` quantifiers. -/
theorem bexFin {k : ℕ} {R : (Fin k → M) → (α → M) → Prop} (hF : IsTrm F)
    (hR : IsExpr fun w : α ⊕ Fin k → M => R (fun i => w (.inr i)) fun a => w (.inl a)) :
    IsExpr fun v => ∃ y : Fin k → M, (∀ i, y i ≤ F v) ∧ R y v := by
  obtain ⟨t, ht⟩ := hF
  obtain ⟨φ, hφ⟩ := hR
  refine ⟨.exFin k t φ, fun v => ?_⟩
  rw [Fml.holds_exFin, ht]
  exact exists_congr fun y => and_congr Iff.rfl (hφ (Sum.elim v y))

end IsExpr

/-- This tactic shows that a relation in ordinary notation is given by a bounded formula. The
optional arguments are facts about the relations and functions that occur in it. -/
syntax "express" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| express) => `(tactic| express [])
  | `(tactic| express [$ts,*]) => do
    let ts := ts.getElems
    `(tactic| repeat' (with_reducible first
      $[| apply $ts]*
      | exact IsTrm.var _ | exact IsTrm.zero | exact IsTrm.one | exact IsTrm.ofNat _
      | exact IsTrm.natCast _ | apply IsTrm.add | apply IsTrm.mul
      | apply IsExpr.bex | apply IsExpr.ball | apply IsExpr.and | apply IsExpr.or
      | apply IsExpr.eq | apply IsExpr.le | apply IsExpr.not | apply IsExpr.imp))

namespace IsExpr

/-- The relation `R(x, v)`, for a fixed tuple `v`, as a formula with parameters. -/
theorem exists_fin [Finite α] {R : (Option α → M) → Prop} (hR : IsExpr R) (v : α → M) :
    ∃ (n : ℕ) (φ : Fml (Fin (n + 1))) (a : Fin n → M),
      ∀ x, φ.Holds (Fin.snoc a x : Fin (n + 1) → M) ↔ R (push x v) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨φ, hφ⟩ := hR
  refine ⟨n, φ.map fun o => o.elim (Fin.last n) fun a => (e a).castSucc, v ∘ e.symm, fun x => ?_⟩
  rw [Fml.holds_map, ← hφ]
  refine iff_of_eq (congrArg φ.Holds (funext fun o => ?_))
  cases o with
  | none => exact Fin.snoc_last _ _
  | some a =>
    refine (Fin.snoc_castSucc _ _ _).trans ?_
    exact congrArg v (e.symm_apply_apply a)

variable (hind : ∀ (n : ℕ) (φ : lang.BoundedFormula Empty (n + 1)),
  @SatisfiesInduction M (lstr M) n φ)

include hind

/-- Overspill. -/
theorem overspill {x : M} (hx : ∀ k : ℕ, (k : M) < x) [Finite α] {R : (Option α → M) → Prop}
    (hR : IsExpr R) (v : α → M) (h : ∀ k : ℕ, R (push (k : M) v)) :
    ∃ y : M, (∀ k : ℕ, (k : M) < y) ∧ R (push y v) := by
  obtain ⟨n, φ, a, hφ⟩ := hR.exists_fin v
  obtain ⟨y, hy, hy'⟩ := overspill_fml hind hx φ a fun k => (hφ k).2 (h k)
  exact ⟨y, hy, (hφ y).1 hy'⟩

/-- The least number principle. -/
theorem exists_least [Finite α] {R : (Option α → M) → Prop} (hR : IsExpr R) (v : α → M)
    (h : ∃ x, R (push x v)) : ∃ x, R (push x v) ∧ ∀ y < x, ¬ R (push y v) := by
  by_contra! hn
  obtain ⟨x, hx⟩ := h
  have h₁ : IsExpr fun w : Option α → M => ∀ y ≤ w none, ¬ R (push y (w ∘ some)) := by
    refine ball (R := fun y w => ¬ R (push y (w ∘ some))) (IsTrm.var _) (not ?_)
    refine (congrArg IsExpr (funext fun w => congrArg R (funext fun o => ?_))).mp
      (hR.comp fun o : Option α => o.elim none (some ∘ some))
    cases o <;> rfl
  obtain ⟨n, φ, a, hφ⟩ := h₁.exists_fin v
  refine (hφ x).1 (induction_fml hind φ a ((hφ 0).2 fun y hy hy' => ?_) (fun y hy => ?_) x) x
    le_rfl hx
  · obtain ⟨z, hz, -⟩ := hn y hy'
    exact not_lt_zero (hz.trans_le hy)
  · refine (hφ _).2 fun z hz hz' => ?_
    obtain ⟨z', h₂, h₃⟩ := hn z hz'
    exact (hφ y).1 hy z' (lt_add_one_iff.1 (h₂.trans_le hz)) h₃

end IsExpr

end P0025
