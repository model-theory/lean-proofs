module

public import Formalized.Common.UniformlyDefinableOver
public import Formalized.P0028.Basic

/-!
# P0028: definable properties in models of an arithmetic theory

This file contains a calculus for definable properties and first consequences of the axioms of an
arithmetic theory:

* definable sets have least elements (`P0028.Homogeneous.exists_min`), and these elements are the
  values of terms (`P0028.Homogeneous.exists_term`);
* one can prove definable properties by induction (`P0028.Homogeneous.strong_induction`,
  `P0028.Homogeneous.succ_induction`);
* functions that are given by terms are bounded on bounded intervals
  (`P0028.Homogeneous.exists_ge`);
* finite tuples have codes (`P0028.Homogeneous.exists_tupleCode`);
* the standard elements are the values of closed terms (`P0028.Homogeneous.exists_closedTerm`,
  `P0028.Homogeneous.exists_eq_of_isStandard`).

A property of tuples from the structures `M i`, for `i ∈ I`, is definable over the parameters `c i`
if one formula expresses it in all these structures
(`FirstOrder.Language.UniformlyDefinableOver`). We use two cases of this notion: one structure with
all its elements as parameters (`P0028.Homogeneous.Dfn₁`), and all models of a theory without
parameters (`P0028.Homogeneous.DfnAll`). The tactic `dfn` proves that a property is definable, if it
is built from terms, equations, inequalities and formulas with connectives and quantifiers.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0028.Homogeneous

variable {L : Language.{0, 0}}

section Calculus

variable {I : Type*} {M : I → Type} [∀ i, L.Structure (M i)] {π α β γ : Type*}

variable (L) in
/-- A function on tuples from the structures `M i` that is given by one term with parameters. -/
def TermFun (c : ∀ i, π → M i) (f : ∀ i, (α → M i) → M i) : Prop :=
  ∃ t : L.Term (α ⊕ π), ∀ i v, t.realize (Sum.elim v (c i)) = f i v

namespace TermFun

variable {c : ∀ i, π → M i}

theorem var (a : α) : TermFun L c fun _ v => v a := ⟨.var (.inl a), fun _ _ => rfl⟩

theorem param (p : π) : TermFun L c fun i (_ : α → M i) => c i p := ⟨.var (.inr p), fun _ _ => rfl⟩

/-- All elements of one structure are parameters. -/
theorem const {N : Type} [L.Structure N] (a : N) :
    TermFun L (fun _ : Unit => (id : N → N)) fun _ (_ : α → N) => a :=
  param (c := fun _ : Unit => (id : N → N)) a

theorem term (t : L.Term β) {g : ∀ i, (α → M i) → β → M i}
    (hg : ∀ b, TermFun L c fun i v => g i v b) : TermFun L c fun i v => t.realize (g i v) := by
  choose s hs using hg
  refine ⟨t.subst s, fun i v => Term.realize_subst.trans ?_⟩
  exact congrArg (fun x => t.realize x) (funext (hs · i v))

theorem ap {app : L.Functions 2} {f g : ∀ i, (α → M i) → M i} (hf : TermFun L c f)
    (hg : TermFun L c g) : TermFun L c fun i v => ap app (f i v) (g i v) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨Functions.apply₂ app s t, fun i v => ?_⟩
  rw [Term.realize_functions_apply₂, hs, ht]

theorem sumElim {f : ∀ i, (α → M i) → β → M i} {g : ∀ i, (α → M i) → γ → M i}
    (hf : ∀ b, TermFun L c fun i v => f i v b) (hg : ∀ b, TermFun L c fun i v => g i v b) :
    ∀ x, TermFun L c fun i v => Sum.elim (f i v) (g i v) x :=
  Sum.rec hf hg

end TermFun

namespace Dfn

variable {c : ∀ i, π → M i}

theorem formula (φ : L.Formula β) {g : ∀ i, (α → M i) → β → M i}
    (hg : ∀ b, TermFun L c fun i v => g i v b) :
    L.UniformlyDefinableOver c fun i v => φ.Realize (g i v) := by
  choose s hs using hg
  refine ⟨φ.subst s, fun i v => ?_⟩
  rw [Formula.Realize, BoundedFormula.realize_subst]
  exact iff_of_eq (congrArg (fun x => BoundedFormula.Realize φ x _) (funext (hs · i v)))

theorem eq {f g : ∀ i, (α → M i) → M i} (hf : TermFun L c f) (hg : TermFun L c g) :
    L.UniformlyDefinableOver c fun i v => f i v = g i v := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  exact ⟨s.equal t, fun i v => by rw [Formula.realize_equal, hs, ht]⟩

theorem all {P : ∀ i, (α → M i) → M i → Prop} (h : L.UniformlyDefinableOver c
      fun i (v : α ⊕ Unit → M i) => P i (fun a => v (.inl a)) (v (.inr ()))) :
    L.UniformlyDefinableOver c fun i v => ∀ x, P i v x :=
  h.forall_tuple.congr fun _ _ => ⟨fun hx x => hx fun _ => x, fun hx x => hx (x ())⟩

theorem ex {P : ∀ i, (α → M i) → M i → Prop} (h : L.UniformlyDefinableOver c
      fun i (v : α ⊕ Unit → M i) => P i (fun a => v (.inl a)) (v (.inr ()))) :
    L.UniformlyDefinableOver c fun i v => ∃ x, P i v x :=
  h.exists_tuple.congr fun _ _ => ⟨fun ⟨x, hx⟩ => ⟨x (), hx⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

variable [L.IsOrdered] [∀ i, LinearOrder (M i)] [∀ i, L.OrderedStructure (M i)]

theorem le {f g : ∀ i, (α → M i) → M i} (hf : TermFun L c f) (hg : TermFun L c g) :
    L.UniformlyDefinableOver c fun i v => f i v ≤ g i v := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨Relations.formula₂ leSymb s t, fun i v => ?_⟩
  rw [Formula.realize_rel₂, relMap_leSymb]
  exact iff_of_eq (congrArg₂ _ (hs i v) (ht i v))

theorem lt {f g : ∀ i, (α → M i) → M i} (hf : TermFun L c f) (hg : TermFun L c g) :
    L.UniformlyDefinableOver c fun i v => f i v < g i v :=
  (le hg hf).not.congr fun _ _ => not_le

end Dfn

/-- Proves that a property is definable, if it is built from terms, equations, inequalities and
formulas with connectives and quantifiers. -/
macro "dfn" : tactic => `(tactic| repeat' first
  | exact TermFun.var _
  | exact TermFun.const _
  | with_reducible apply Dfn.formula
  | with_reducible apply Dfn.eq
  | with_reducible apply Dfn.le
  | with_reducible apply Dfn.lt
  | with_reducible apply UniformlyDefinableOver.not
  | with_reducible apply UniformlyDefinableOver.and
  | with_reducible apply UniformlyDefinableOver.or
  | with_reducible apply UniformlyDefinableOver.iff
  | with_reducible apply UniformlyDefinableOver.forall_finite
  | with_reducible apply UniformlyDefinableOver.imp
  | with_reducible apply Dfn.all
  | with_reducible apply Dfn.ex
  | with_reducible apply TermFun.ap
  | with_reducible apply TermFun.term
  | with_reducible apply TermFun.sumElim
  | intro _)

end Calculus

variable [L.IsOrdered] {T : L.Theory} {app : L.Functions 2}

/-! ### Uniformly definable properties and Skolem functions -/

/-- A model of `T` with its order. -/
structure OrdModel (T : L.Theory) where
  /-- The set of the elements of the model. -/
  carrier : Type
  [str : L.Structure carrier]
  [ord : LinearOrder carrier]
  [ordered : L.OrderedStructure carrier]
  [model : carrier ⊨ T]

attribute [instance] OrdModel.str OrdModel.ord OrdModel.ordered OrdModel.model

/-- A property of tuples that one formula without parameters expresses in all models of `T`. -/
abbrev DfnAll (T : L.Theory) {α : Type} (P : ∀ M : OrdModel T, (α → M.carrier) → Prop) : Prop :=
  L.UniformlyDefinableOver (M := fun M : OrdModel T => M.carrier) (π := Empty)
    (fun _ => Empty.elim) P

theorem DfnAll.exists_formula {α : Type} {P : ∀ M : OrdModel T, (α → M.carrier) → Prop}
    (h : DfnAll T P) : ∃ φ : L.Formula α, ∀ M v, φ.Realize v ↔ P M v := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.relabel (Sum.elim id Empty.elim), fun M v => ?_⟩
  rw [Formula.realize_relabel, ← hφ]
  refine iff_of_eq (congrArg _ (funext fun x => ?_))
  rcases x with _ | x
  exacts [rfl, x.elim]

/-- **Skolem functions.** If the property `P M v y` is definable without parameters, uniformly in
all models of `T`, then the least `y` with `P M v y` is the value of a term at `v`. -/
theorem exists_term (hT : IsArithmetic T app) {α : Type}
    {P : ∀ M : OrdModel T, (α → M.carrier) → M.carrier → Prop}
    (h : DfnAll T fun M (v : α ⊕ Unit → M.carrier) =>
      P M (fun a => v (.inl a)) (v (.inr ()))) :
    ∃ f : L.Term α, ∀ M v y, P M v y → P M v (f.realize v) ∧ f.realize v ≤ y := by
  obtain ⟨φ, hφ⟩ := h.exists_formula
  obtain ⟨f, hf⟩ := hT.exists_least φ
  refine ⟨f, fun M v y hy => ?_⟩
  obtain ⟨h₁, h₂⟩ := hf M.carrier v y ((hφ M _).2 hy)
  exact ⟨(hφ M _).1 h₁, h₂⟩

/-! ### Least elements and induction in one model -/

variable {N : Type} [L.Structure N]

variable (L) in
/-- A property of the elements of a structure that is definable with parameters. -/
abbrev Dfn₁ (Q : N → Prop) : Prop :=
  L.UniformlyDefinableOver (M := fun _ : Unit => N) (fun _ => id) fun _ (v : Unit → N) => Q (v ())

variable [LinearOrder N] [L.OrderedStructure N] [N ⊨ T]

/-- Every nonempty definable set has a least element. -/
theorem exists_min (hT : IsArithmetic T app) {Q : N → Prop} (hQ : Dfn₁ L Q) (h : ∃ x, Q x) :
    ∃ x, Q x ∧ ∀ y, Q y → x ≤ y := by
  obtain ⟨φ, hφ⟩ := hQ
  obtain ⟨f, hf⟩ := hT.exists_least (φ.relabel Sum.swap)
  have key (y : N) : (φ.relabel Sum.swap).Realize (Sum.elim id fun _ => y) ↔ Q y := by
    rw [Formula.realize_relabel]
    refine Iff.trans (iff_of_eq (congrArg _ (funext ?_))) (hφ () fun _ => y)
    exact Sum.rec (fun _ => rfl) fun _ => rfl
  obtain ⟨y, hy⟩ := h
  exact ⟨f.realize id, (key _).1 (hf N id y ((key y).2 hy)).1,
    fun z hz => (hf N id z ((key z).2 hz)).2⟩

/-- Induction for definable properties, where the hypothesis is assumed for all smaller elements. -/
theorem strong_induction (hT : IsArithmetic T app) {Q : N → Prop} (hQ : Dfn₁ L Q)
    (h : ∀ x, (∀ y < x, Q y) → Q x) (x : N) : Q x := by
  by_contra hx
  obtain ⟨y, hy, hmin⟩ := exists_min hT (Q := fun x => ¬ Q x) hQ.not ⟨x, hx⟩
  exact hy (h y fun z hz => by_contra fun hz' => (hmin z hz').not_gt hz)

/-- Induction for definable properties, from an element to its successor. -/
theorem succ_induction (hT : IsArithmetic T app) {Q : N → Prop} (hQ : Dfn₁ L Q)
    (h₀ : ∀ x, (∀ y, ¬ y < x) → Q x) (h : ∀ x y, y < x → (∀ z < x, z ≤ y) → Q y → Q x)
    (x : N) : Q x := by
  refine strong_induction hT hQ (fun x ih => ?_) x
  by_cases hx : ∃ y, y < x
  · obtain ⟨y, hy⟩ := hx
    obtain ⟨z, hz, hz'⟩ := hT.exists_pred N hy
    exact h x z hz hz' (ih z hz)
  · exact h₀ x (not_exists.1 hx)

/-- Definable functions on bounded intervals have codes. -/
theorem exists_code (hT : IsArithmetic T app) {Q : N → N → Prop}
    (hQ : L.UniformlyDefinableOver (M := fun _ : Unit => N) (fun _ => id)
      fun _ (v : Bool → N) => Q (v false) (v true)) {b : N} (h : ∀ i < b, ∃ y, Q i y) :
    ∃ s : N, ∀ i < b, Q i (ap app s i) := by
  obtain ⟨φ, hφ⟩ := hQ
  let g : Bool ⊕ N → N ⊕ Fin 2 := Sum.elim (fun k => .inr (bif k then 1 else 0)) .inl
  have key (i y : N) : (φ.relabel g).Realize (Sum.elim id ![i, y]) ↔ Q i y := by
    rw [Formula.realize_relabel]
    refine Iff.trans (iff_of_eq (congrArg _ (funext ?_))) (hφ () fun k => bif k then y else i)
    exact Sum.rec (Bool.rec rfl rfl) fun _ => rfl
  obtain ⟨s, hs⟩ := hT.exists_code N (φ.relabel g) id b
    fun i hi => (h i hi).imp fun y hy => (key i y).2 hy
  exact ⟨s, fun i hi => (key i _).1 (hs i hi)⟩

/-- Finite tuples have codes: if `τ 0 < τ 1 < …` and if `g` is injective on the finite set `s`, then
there is an `x` such that `app x (τ (g b)) = a b` for all `b ∈ s`. -/
theorem exists_tupleCode (hT : IsArithmetic T app) {τ : ℕ → N} (hτ : StrictMono τ) {β : Type*}
    (s : Finset β) {g : β → ℕ} (hg : Set.InjOn g s) (a : β → N) :
    ∃ x : N, ∀ b ∈ s, ap app x (τ (g b)) = a b := by
  obtain ⟨x, hx⟩ := exists_code hT (Q := fun i y => ∀ b : s, i = τ (g b) → y = a b) (by dfn)
    (b := τ (s.sup g + 1)) fun i _ => by
      by_cases h : ∃ b : s, i = τ (g b)
      · obtain ⟨b, hb⟩ := h
        refine ⟨a b, fun b' hb' => congrArg a ?_⟩
        exact hg b.2 b'.2 (hτ.injective (hb.symm.trans hb'))
      · exact ⟨i, fun b hb => (h ⟨b, hb⟩).elim⟩
  exact ⟨x, fun b hb => hx _ (hτ (Nat.lt_succ_of_le (Finset.le_sup hb))) ⟨b, hb⟩ rfl⟩

/-- A function that is given by a term with parameters is bounded on every bounded interval. -/
theorem exists_ge (hT : IsArithmetic T app) (f : L.Term (N ⊕ Unit)) (d : N) :
    ∃ z, ∀ x < d, f.realize (Sum.elim id fun _ => x) ≤ z := by
  refine succ_induction hT
    (Q := fun d => ∃ z, ∀ x < d, f.realize (Sum.elim id fun _ => x) ≤ z) (by dfn) ?_ ?_ d
  · exact fun x hx => ⟨x, fun y hy => (hx y hy).elim⟩
  · rintro x y - hy ⟨z, hz⟩
    refine ⟨max z (f.realize (Sum.elim id fun _ => y)), fun w hw => ?_⟩
    rcases (hy w hw).lt_or_eq with h | rfl
    exacts [(hz w h).trans (le_max_left _ _), le_max_right _ _]

/-! ### Closed terms for the first elements -/

/-- There are closed terms `t 0`, `t 1`, … for the first elements of the order: `t 0` is the least
element, and `t (n + 1)` is the successor of `t n`, in all models of `T`. -/
theorem exists_closedTerm (hT : IsArithmetic T app) : ∃ t : ℕ → L.Term Empty, ∀ M : OrdModel T,
    (∀ x : M.carrier, (t 0).realize default ≤ x) ∧
      ∀ n, (t n).realize (default : Empty → M.carrier) < (t (n + 1)).realize default ∧
        ∀ x : M.carrier, (t n).realize default < x → (t (n + 1)).realize default ≤ x := by
  obtain ⟨t₀, ht₀⟩ := exists_term hT (T := T) (α := Empty) (P := fun _ _ _ => True) (.const _)
  have (t : L.Term Empty) := exists_term hT (T := T) (α := Empty)
    (P := fun _ v y => t.realize v < y) (by dfn)
  choose f hf using this
  refine ⟨fun n => f^[n] t₀, fun M => ⟨fun x => (ht₀ M default x trivial).2, fun n => ?_⟩⟩
  simp only [Function.iterate_succ_apply']
  obtain ⟨y, hy⟩ := hT.exists_gt M.carrier ((f^[n] t₀).realize default)
  exact ⟨(hf _ M default y hy).1, fun x hx => (hf _ M default x hx).2⟩

omit [L.IsOrdered] [L.OrderedStructure N] [N ⊨ T] [L.Structure N] in
/-- If a sequence begins with the least element and goes from each element to its successor, then it
contains all standard elements. -/
theorem exists_eq_of_isStandard {t : ℕ → N} (h₀ : ∀ x, t 0 ≤ x)
    (h : ∀ n, t n < t (n + 1) ∧ ∀ x, t n < x → t (n + 1) ≤ x) {x : N} (hx : IsStandard x) :
    ∃ n, t n = x := by
  by_contra! hne
  have hlt (n : ℕ) : t n < x := by
    induction n with
    | zero => exact (h₀ x).lt_of_ne (hne 0)
    | succ n ih => exact ((h n).2 x ih).lt_of_ne (hne _)
  exact Set.infinite_range_of_injective (strictMono_nat_of_lt_succ fun n => (h n).1).injective
    (hx.subset (Set.range_subset_iff.2 hlt))

end P0028.Homogeneous
