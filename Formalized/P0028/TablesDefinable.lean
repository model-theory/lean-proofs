module

public import Formalized.P0028.Basic

/-!
# P0028: relations that are given by the same formula in two structures

The proof in `Formalized.P0028.Tables` needs many formulas. Most of them are not written down there.
Instead, we show that they exist, in the following way. Let `R` be a relation on a structure `M`,
and let `R'` be a relation on a structure `N` for the same language. We say that `R` and `R'` are
*given by the same formula* (`P0028.Tables.SameFormula`), with the parameters `p` in `M` and `q` in
`N`, if one formula defines `R` in `M` with the parameters `p`, and `R'` in `N` with the parameters
`q`. The tactic `same_formula` proves such statements for relations that are built from terms and
formulas with `=`, `≤`, `<`, Boolean combinations and quantifiers.

There are two uses. For `N = M` we see that a relation is definable (`P0028.Tables.IsDefinable`). If
`N` is an elementary extension of `M`, then we see that a statement is true in `M` if and only if it
is true in `N` (`P0028.Tables.SameFormula.transfer`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0028.Tables

variable {L : Language.{0, 0}} {κ α M N : Type} [L.Structure M] [L.Structure N]

/-- The relations `R` on `M` and `R'` on `N` are given by the same formula, with the parameters `p`
in `M` and the parameters `q` in `N`. -/
def SameFormula (L : Language.{0, 0}) [L.Structure M] [L.Structure N] (p : κ → M) (q : κ → N)
    (R : (α → M) → Prop) (R' : (α → N) → Prop) : Prop :=
  ∃ φ : L.Formula (κ ⊕ α), (∀ v, φ.Realize (Sum.elim p v) ↔ R v) ∧
    ∀ v, φ.Realize (Sum.elim q v) ↔ R' v

/-- The functions `f` on `M` and `f'` on `N` are given by the same term, with the parameters `p` in
`M` and the parameters `q` in `N`. -/
def SameTerm (L : Language.{0, 0}) [L.Structure M] [L.Structure N] (p : κ → M) (q : κ → N)
    (f : (α → M) → M) (f' : (α → N) → N) : Prop :=
  ∃ t : L.Term (κ ⊕ α), (∀ v, t.realize (Sum.elim p v) = f v) ∧
    ∀ v, t.realize (Sum.elim q v) = f' v

/-- The relation `R` on `M` is definable with parameters. -/
abbrev IsDefinable (L : Language.{0, 0}) [L.Structure M] (R : (α → M) → Prop) : Prop :=
  SameFormula L (id : M → M) (id : M → M) R R

variable {p : κ → M} {q : κ → N} {R S : (α → M) → Prop} {R' S' : (α → N) → Prop}
  {f g h : (α → M) → M} {f' g' h' : (α → N) → N}

/-! ### Terms -/

namespace SameTerm

theorem var (a : α) : SameTerm L p q (fun v => v a) fun v => v a :=
  ⟨Term.var (Sum.inr a), fun _ => rfl, fun _ => rfl⟩

theorem const (k : κ) : SameTerm (α := α) L p q (fun _ => p k) fun _ => q k :=
  ⟨Term.var (Sum.inl k), fun _ => rfl, fun _ => rfl⟩

theorem app (hf : SameTerm L p q f f') (hg : SameTerm L p q g g') (F : L.Functions 2) :
    SameTerm L p q (fun v => ap F (f v) (g v)) fun v => ap F (f' v) (g' v) := by
  obtain ⟨s, hs, hs'⟩ := hf
  obtain ⟨t, ht, ht'⟩ := hg
  exact ⟨F.apply₂ s t, fun v => by rw [Term.realize_functions_apply₂, hs, ht],
    fun v => by rw [Term.realize_functions_apply₂, hs', ht']⟩

theorem term (hf : SameTerm L p q f f') (t : L.Term (κ ⊕ Unit)) :
    SameTerm L p q (fun v => t.realize (Sum.elim p fun _ => f v))
      fun v => t.realize (Sum.elim q fun _ => f' v) := by
  obtain ⟨s, hs, hs'⟩ := hf
  have key {X : Type} [L.Structure X] (r : κ → X) (v : α → X) :
      (t.subst (Sum.elim (fun k => Term.var (Sum.inl k)) fun _ => s)).realize (Sum.elim r v) =
        t.realize (Sum.elim r fun _ => s.realize (Sum.elim r v)) := by
    rw [Term.realize_subst]
    congr 1
    ext (k | k) <;> rfl
  exact ⟨_, fun v => by rw [key, hs], fun v => by rw [key, hs']⟩

end SameTerm

namespace SameFormula

/-! ### Atomic formulas and given formulas -/

theorem formula₁ (hf : SameTerm L p q f f') (φ : L.Formula (Fin 1)) :
    SameFormula L p q (fun v => φ.Realize ![f v]) fun v => φ.Realize ![f' v] := by
  obtain ⟨s, hs, hs'⟩ := hf
  have key {X : Type} [L.Structure X] (v : κ ⊕ α → X) :
      Formula.Realize (φ.subst ![s]) v ↔ φ.Realize ![s.realize v] :=
    BoundedFormula.realize_subst.trans (iff_of_eq (congrArg₂ _ (funext fun | 0 => rfl) rfl))
  exact ⟨φ.subst ![s], fun v => by rw [key, hs], fun v => by rw [key, hs']⟩

theorem formula₂ (hf : SameTerm L p q f f') (hg : SameTerm L p q g g') (φ : L.Formula (Fin 2)) :
    SameFormula L p q (fun v => φ.Realize ![f v, g v]) fun v => φ.Realize ![f' v, g' v] := by
  obtain ⟨s, hs, hs'⟩ := hf
  obtain ⟨t, ht, ht'⟩ := hg
  have key {X : Type} [L.Structure X] (v : κ ⊕ α → X) :
      Formula.Realize (φ.subst ![s, t]) v ↔ φ.Realize ![s.realize v, t.realize v] :=
    BoundedFormula.realize_subst.trans
      (iff_of_eq (congrArg₂ _ (funext fun | 0 => rfl | 1 => rfl) rfl))
  exact ⟨φ.subst ![s, t], fun v => by rw [key, hs, ht], fun v => by rw [key, hs', ht']⟩

theorem formula₃ (hf : SameTerm L p q f f') (hg : SameTerm L p q g g') (hh : SameTerm L p q h h')
    (φ : L.Formula (Fin 3)) : SameFormula L p q (fun v => φ.Realize ![f v, g v, h v])
      fun v => φ.Realize ![f' v, g' v, h' v] := by
  obtain ⟨s, hs, hs'⟩ := hf
  obtain ⟨t, ht, ht'⟩ := hg
  obtain ⟨u, hu, hu'⟩ := hh
  have key {X : Type} [L.Structure X] (v : κ ⊕ α → X) :
      Formula.Realize (φ.subst ![s, t, u]) v ↔
        φ.Realize ![s.realize v, t.realize v, u.realize v] :=
    BoundedFormula.realize_subst.trans
      (iff_of_eq (congrArg₂ _ (funext fun | 0 => rfl | 1 => rfl | 2 => rfl) rfl))
  exact ⟨φ.subst ![s, t, u], fun v => by rw [key, hs, ht, hu],
    fun v => by rw [key, hs', ht', hu']⟩

theorem eq (hf : SameTerm L p q f f') (hg : SameTerm L p q g g') :
    SameFormula L p q (fun v => f v = g v) fun v => f' v = g' v := by
  obtain ⟨s, hs, hs'⟩ := hf
  obtain ⟨t, ht, ht'⟩ := hg
  exact ⟨s.equal t, fun v => by rw [Formula.realize_equal, hs, ht],
    fun v => by rw [Formula.realize_equal, hs', ht']⟩

/-! ### Boolean combinations -/

theorem not (hR : SameFormula L p q R R') :
    SameFormula L p q (fun v => ¬ R v) fun v => ¬ R' v := by
  obtain ⟨φ, hφ, hφ'⟩ := hR
  exact ⟨φ.not, fun v => by rw [Formula.realize_not, hφ], fun v => by rw [Formula.realize_not, hφ']⟩

theorem and (hR : SameFormula L p q R R') (hS : SameFormula L p q S S') :
    SameFormula L p q (fun v => R v ∧ S v) fun v => R' v ∧ S' v := by
  obtain ⟨φ, hφ, hφ'⟩ := hR
  obtain ⟨ψ, hψ, hψ'⟩ := hS
  exact ⟨φ ⊓ ψ, fun v => by rw [Formula.realize_inf, hφ, hψ],
    fun v => by rw [Formula.realize_inf, hφ', hψ']⟩

theorem or (hR : SameFormula L p q R R') (hS : SameFormula L p q S S') :
    SameFormula L p q (fun v => R v ∨ S v) fun v => R' v ∨ S' v := by
  obtain ⟨φ, hφ, hφ'⟩ := hR
  obtain ⟨ψ, hψ, hψ'⟩ := hS
  exact ⟨φ ⊔ ψ, fun v => by rw [Formula.realize_sup, hφ, hψ],
    fun v => by rw [Formula.realize_sup, hφ', hψ']⟩

theorem imp (hR : SameFormula L p q R R') (hS : SameFormula L p q S S') :
    SameFormula L p q (fun v => R v → S v) fun v => R' v → S' v := by
  obtain ⟨φ, hφ, hφ'⟩ := hR
  obtain ⟨ψ, hψ, hψ'⟩ := hS
  exact ⟨φ.imp ψ, fun v => by rw [Formula.realize_imp, hφ, hψ],
    fun v => by rw [Formula.realize_imp, hφ', hψ']⟩

theorem iff (hR : SameFormula L p q R R') (hS : SameFormula L p q S S') :
    SameFormula L p q (fun v => R v ↔ S v) fun v => R' v ↔ S' v := by
  obtain ⟨φ, hφ, hφ'⟩ := hR
  obtain ⟨ψ, hψ, hψ'⟩ := hS
  exact ⟨φ.iff ψ, fun v => by rw [Formula.realize_iff, hφ, hψ],
    fun v => by rw [Formula.realize_iff, hφ', hψ']⟩

/-! ### Quantifiers

The new variable is the element `none` of `Option α`. -/

theorem all {R : (α → M) → M → Prop} {R' : (α → N) → N → Prop}
    (hR : SameFormula L p q (fun v : Option α → M => R (fun a => v (some a)) (v none))
      fun v : Option α → N => R' (fun a => v (some a)) (v none)) :
    SameFormula L p q (fun v => ∀ y, R v y) fun v => ∀ y, R' v y := by
  obtain ⟨φ, hφ, hφ'⟩ := hR
  let σ : κ ⊕ Option α → (κ ⊕ α) ⊕ Unit := Sum.elim (fun k => Sum.inl (Sum.inl k))
    fun o => o.elim (Sum.inr ()) fun a => Sum.inl (Sum.inr a)
  have key {X : Type} [L.Structure X] (r : κ → X) (v : α → X) :
      ((φ.relabel σ).iAlls Unit).Realize (Sum.elim r v) ↔
        ∀ y, φ.Realize (Sum.elim r fun o => o.elim y v) := by
    have hσ (i : Unit → X) :
        Sum.elim (Sum.elim r v) i ∘ σ = Sum.elim r fun o => o.elim (i ()) v := by
      ext (k | (_ | a)) <;> rfl
    rw [Formula.realize_iAlls]
    simp only [Formula.realize_relabel, hσ]
    exact ⟨fun h y => h fun _ => y, fun h i => h (i ())⟩
  exact ⟨(φ.relabel σ).iAlls Unit, fun v => (key p v).trans (forall_congr' fun _ => hφ _),
    fun v => (key q v).trans (forall_congr' fun _ => hφ' _)⟩

theorem ex {R : (α → M) → M → Prop} {R' : (α → N) → N → Prop}
    (hR : SameFormula L p q (fun v : Option α → M => R (fun a => v (some a)) (v none))
      fun v : Option α → N => R' (fun a => v (some a)) (v none)) :
    SameFormula L p q (fun v => ∃ y, R v y) fun v => ∃ y, R' v y := by
  obtain ⟨φ, hφ, hφ'⟩ := (all (R := fun v y => ¬ R v y) (R' := fun v y => ¬ R' v y) hR.not).not
  exact ⟨φ, fun v => (hφ v).trans (by simp), fun v => (hφ' v).trans (by simp)⟩

/-! ### The order -/

section Order

variable [L.IsOrdered] [LinearOrder M] [L.OrderedStructure M] [LinearOrder N]
  [L.OrderedStructure N]

theorem le (hf : SameTerm L p q f f') (hg : SameTerm L p q g g') :
    SameFormula L p q (fun v => f v ≤ g v) fun v => f' v ≤ g' v := by
  obtain ⟨s, hs, hs'⟩ := hf
  obtain ⟨t, ht, ht'⟩ := hg
  exact ⟨leSymb.formula₂ s t,
    fun v => by rw [Formula.realize_rel₂, hs, ht, relMap_leSymb]; rfl,
    fun v => by rw [Formula.realize_rel₂, hs', ht', relMap_leSymb]; rfl⟩

theorem lt (hf : SameTerm L p q f f') (hg : SameTerm L p q g g') :
    SameFormula L p q (fun v => f v < g v) fun v => f' v < g' v := by
  obtain ⟨φ, hφ, hφ'⟩ := (le hg hf).not
  exact ⟨φ, fun v => (hφ v).trans not_le, fun v => (hφ' v).trans not_le⟩

end Order

/-! ### Elementary embeddings -/

/-- An elementary embedding preserves statements that are given by the same formula. -/
theorem transfer (J : M ↪ₑ[L] N) {A B : Prop}
    (h : SameFormula L id J (fun _ : Empty → M => A) fun _ : Empty → N => B) : A ↔ B := by
  obtain ⟨φ, hφ, hφ'⟩ := h
  refine (hφ Empty.elim).symm.trans (Iff.trans ?_ (hφ' Empty.elim))
  rw [← J.map_formula φ]
  refine iff_of_eq (congrArg _ ?_)
  ext (k | k)
  · rfl
  · exact k.elim

end SameFormula

/-- The tactic `same_formula` proves that two relations are given by the same formula. It works by
recursion on the form of the relations. -/
scoped macro "same_formula" : tactic => `(tactic| repeat' first
  | exact SameTerm.var _
  | exact SameTerm.const _
  | exact SameTerm.const ()
  | with_reducible refine SameTerm.app ?_ ?_ _
  | with_reducible refine SameTerm.term ?_ _
  | with_reducible refine SameFormula.formula₁ ?_ _
  | with_reducible refine SameFormula.formula₂ ?_ ?_ _
  | with_reducible refine SameFormula.formula₃ ?_ ?_ ?_ _
  | with_reducible refine SameFormula.le ?_ ?_
  | with_reducible refine SameFormula.lt ?_ ?_
  | with_reducible refine SameFormula.eq ?_ ?_
  | with_reducible refine SameFormula.iff ?_ ?_
  | with_reducible refine SameFormula.and ?_ ?_
  | with_reducible refine SameFormula.or ?_ ?_
  | with_reducible refine SameFormula.not ?_
  | with_reducible refine SameFormula.imp ?_ ?_
  | with_reducible refine SameFormula.ex ?_
  | with_reducible refine SameFormula.all ?_)

end P0028.Tables
