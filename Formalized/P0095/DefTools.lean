module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.Order.Filter.Cofinite
public import TauCeti.ModelTheory.Definability.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# P0095: minimal structures, and tools for definable sets in a field

* `FirstOrder.Language.IsMinimal L M`: the structure `M` is minimal, that is, it is infinite and
  every subset of `M` that is definable with parameters is finite or cofinite. This is a condition
  on `M` alone. The definition is word for word the one of PaperLib
  (<https://github.com/google-deepmind/formal-papers>, `ModelTheory/Stability/DefinableClosure`,
  Apache License 2.0).
* `P0095.Def` and `P0095.DefFun`: definable sets of tuples of elements of a field `K`, and definable
  functions. Definable always means definable in the field `K`, in the language of rings, with
  parameters in `K`.
* Functions built from polynomials are definable; the tactic `fun_prop` proves this. Sets that are
  given by a first-order condition are definable; the tactic `def_tac` proves this.
* `P0095.eventually_iff_exists_translate`, `P0095.def_eventually`: in a minimal field, the
  quantifier "for all but finitely many" preserves definability. It is written
  `∀ᶠ x in cofinite, p x`, as in Mathlib.
* `P0095.eventually_exists_eval_eq`: in a minimal field, a polynomial function that is not constant
  takes all but finitely many values.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter

namespace FirstOrder.Language

universe u v w

/-- A structure `M` is *minimal* if it is infinite and if every subset of `M` that is definable with
parameters in `M` is finite or cofinite. -/
def IsMinimal (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  Infinite M ∧ ∀ D : Set M, (Set.univ : Set M).Definable₁ L D → D.Finite ∨ Dᶜ.Finite

theorem IsMinimal.infinite {L : Language.{u, v}} {M : Type w} [L.Structure M] (h : L.IsMinimal M) :
    Infinite M :=
  h.1

end FirstOrder.Language

namespace P0095

universe u

variable {K : Type u} [Field K] [CompatibleRing K] {α β : Type*}

/-- A set of tuples of elements of the field `K` is definable. "Definable" always means: definable
in the language of rings with parameters in `K`. -/
abbrev Def (s : Set (α → K)) : Prop := (Set.univ : Set K).Definable Language.ring s

/-- A function is definable if its graph is definable with parameters in the field `K`. The tactic
`fun_prop` proves that functions built from polynomials are definable. -/
@[fun_prop]
def DefFun (f : (α → K) → K) : Prop := (Set.univ : Set K).DefinableFun Language.ring f

/-! ### Definable functions -/

/-- Substitution of definable functions into a definable function. -/
theorem defFun_comp [Finite β] {f : (β → K) → K} (hf : DefFun f) {F : β → (α → K) → K}
    (hF : ∀ i, DefFun (F i)) : DefFun fun v => f fun i => F i v :=
  Set.DefinableFun.comp (g := fun v i => F i v) hF hf

/-- Renaming the variables of a definable function. -/
theorem defFun_relabel {f : (α → K) → K} (hf : DefFun f) (g : α → β) :
    DefFun fun v : β → K => f (v ∘ g) :=
  Set.Definable.preimage_comp (Option.map g) hf

/-- The value of a term in two variables at two definable functions is a definable function. -/
theorem defFun_term₂ (t : Language.ring.Term (Fin 2)) {f g : (α → K) → K} (hf : DefFun f)
    (hg : DefFun g) : DefFun fun v => t.realize ![f v, g v] := by
  refine Set.DefinableFun.comp (g := fun v => ![f v, g v]) (fun i => ?_)
    (t.definableFun_realize (M := K)).of_empty
  fin_cases i
  · exact hf
  · exact hg

@[fun_prop]
theorem defFun_const (a : K) : DefFun fun _ : α → K => a :=
  definableFun_const Language.ring α (Set.mem_univ a)

@[fun_prop]
theorem defFun_var (i : α) : DefFun fun v : α → K => v i :=
  Set.DefinableFun.proj Language.ring

@[fun_prop]
theorem defFun_add {f g : (α → K) → K} (hf : DefFun f) (hg : DefFun g) :
    DefFun fun v => f v + g v := by
  have h := defFun_term₂ (Term.var 0 + Term.var 1) hf hg
  simpa using h

@[fun_prop]
theorem defFun_mul {f g : (α → K) → K} (hf : DefFun f) (hg : DefFun g) :
    DefFun fun v => f v * g v := by
  have h := defFun_term₂ (Term.var 0 * Term.var 1) hf hg
  simpa using h

@[fun_prop]
theorem defFun_neg {f : (α → K) → K} (hf : DefFun f) : DefFun fun v => -f v := by
  have h := defFun_term₂ (-Term.var 0) hf hf
  simpa using h

@[fun_prop]
theorem defFun_sub {f g : (α → K) → K} (hf : DefFun f) (hg : DefFun g) :
    DefFun fun v => f v - g v := by
  simpa only [sub_eq_add_neg] using defFun_add hf (defFun_neg hg)

@[fun_prop]
theorem defFun_pow {f : (α → K) → K} (hf : DefFun f) (n : ℕ) : DefFun fun v => f v ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using defFun_const 1
  | succ n ih => simpa only [pow_succ] using defFun_mul ih hf

theorem defFun_sum {ι : Type*} (s : Finset ι) {f : ι → (α → K) → K}
    (hf : ∀ i ∈ s, DefFun (f i)) : DefFun fun v => ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using defFun_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact defFun_add (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

/-- Polynomial functions are definable. -/
@[fun_prop]
theorem defFun_mvPolynomial (F : MvPolynomial α K) : DefFun fun v => MvPolynomial.eval v F := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using defFun_const a
  | add F G hF hG => simpa using defFun_add hF hG
  | mul_X F i hF => simpa using defFun_mul hF (defFun_var i)

/-- The value of a polynomial in one variable at a definable function is a definable function. -/
@[fun_prop]
theorem defFun_eval (f : Polynomial K) {g : (α → K) → K} (hg : DefFun g) :
    DefFun fun v => f.eval (g v) := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  exact defFun_sum _ fun i _ => defFun_mul (defFun_const _) (defFun_pow hg i)

/-! ### Sets given by first-order conditions -/

theorem def_const (c : Prop) : Def {_v : α → K | c} := by
  by_cases hc : c <;> simp [hc]

theorem def_eq {f g : (α → K) → K} (hf : DefFun f) (hg : DefFun g) : Def {v | f v = g v} :=
  Set.DefinableFun.ofPred_eq hf hg

theorem def_not {p : (α → K) → Prop} (hp : Def {v | p v}) : Def {v | ¬p v} :=
  hp.compl

theorem def_ne {f g : (α → K) → K} (hf : DefFun f) (hg : DefFun g) : Def {v | f v ≠ g v} :=
  def_not (def_eq hf hg)

theorem def_and {p q : (α → K) → Prop} (hp : Def {v | p v}) (hq : Def {v | q v}) :
    Def {v | p v ∧ q v} :=
  hp.inter hq

theorem def_or {p q : (α → K) → Prop} (hp : Def {v | p v}) (hq : Def {v | q v}) :
    Def {v | p v ∨ q v} :=
  hp.union hq

theorem def_imp {p q : (α → K) → Prop} (hp : Def {v | p v}) (hq : Def {v | q v}) :
    Def {v | p v → q v} :=
  hp.ofPred_imp hq

theorem def_iff {p q : (α → K) → Prop} (hp : Def {v | p v}) (hq : Def {v | q v}) :
    Def {v | p v ↔ q v} :=
  hp.ofPred_iff hq

/-- A relation `p v x` between a tuple `v` and one more element `x` is regarded as a set of tuples
that are indexed by `α ⊕ Unit`; the last entry is `x`. -/
theorem def_exists {p : (α → K) → K → Prop}
    (hp : Def {w : α ⊕ Unit → K | p (w ∘ Sum.inl) (w (Sum.inr ()))}) : Def {v | ∃ x, p v x} :=
  hp.ofPred_exists

theorem def_forall {p : (α → K) → K → Prop}
    (hp : Def {w : α ⊕ Unit → K | p (w ∘ Sum.inl) (w (Sum.inr ()))}) : Def {v | ∀ x, p v x} :=
  hp.ofPred_forall

/-- Substitution of definable functions into a definable set. -/
theorem def_subst [Finite β] {S : Set (β → K)} (hS : Def S) {F : β → (α → K) → K}
    (hF : ∀ i, DefFun (F i)) : Def {v | (fun i => F i v) ∈ S} :=
  Set.Definable.preimage_map (F := fun v i => F i v) hF hS

/-- Substitution of a definable function into a definable set in one variable. -/
theorem def_subst₁ {p : K → Prop} (hp : Def {v : Unit → K | p (v ())}) {f : (α → K) → K}
    (hf : DefFun f) : Def {v | p (f v)} :=
  def_subst hp (F := fun _ => f) fun _ => hf

/-- Substitution of definable functions into a definable binary relation. -/
theorem def_subst₂ {R : K → K → Prop} (hR : Def {v : Fin 2 → K | R (v 0) (v 1)})
    {f g : (α → K) → K} (hf : DefFun f) (hg : DefFun g) : Def {v | R (f v) (g v)} := by
  have h := def_subst hR (F := ![f, g]) fun i => by fin_cases i <;> assumption
  simpa using h

/-- Substitution of a definable function for the last variable, with a renaming of the others. -/
theorem def_subst_last {p : (α → K) → K → Prop}
    (hp : Def {w : α ⊕ Unit → K | p (w ∘ Sum.inl) (w (Sum.inr ()))}) {g : α → β}
    {f : (β → K) → K} (hf : DefFun f) : Def {v | p (v ∘ g) (f v)} := by
  have h : Def {v | ∃ x, x = f v ∧ p (v ∘ g) x} :=
    def_exists (def_and (def_eq (defFun_var _) (defFun_relabel hf _))
      (hp.preimage_comp (Sum.map g id)))
  simpa using h

/-- Fixing some of the coordinates of a definable set gives a definable set. -/
theorem def_fibre {S : Set (α ⊕ β → K)} (hS : Def S) (v : α → K) :
    Def {u : β → K | Sum.elim v u ∈ S} := by
  obtain ⟨φ, rfl⟩ := hS
  refine ⟨φ.subst (Sum.elim
    (fun i => (Language.ring.con (⟨v i, trivial⟩ : (Set.univ : Set K))).term) Term.var), ?_⟩
  ext u
  simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_subst]
  refine iff_of_eq (congrArg (fun w => φ.Realize w) ?_)
  ext i
  rcases i with i | i <;> simp

/-! ### Definable subsets of the field -/

theorem definable₁_iff_def {p : K → Prop} :
    (Set.univ : Set K).Definable₁ Language.ring {x | p x} ↔ Def {v : Unit → K | p (v ())} :=
  ⟨fun h => h.preimage_comp fun _ => (), fun h => h.preimage_comp fun _ => 0⟩

theorem definable₁_of_def {p : K → Prop} (hp : Def {v : Unit → K | p (v ())}) :
    (Set.univ : Set K).Definable₁ Language.ring {x | p x} :=
  definable₁_iff_def.2 hp

/-- The range of a polynomial function is definable. -/
theorem definable₁_range_eval (f : Polynomial K) :
    (Set.univ : Set K).Definable₁ Language.ring (Set.range fun x => f.eval x) :=
  definable₁_of_def (p := fun y => ∃ x, f.eval x = y)
    (def_exists (def_eq (by fun_prop) (by fun_prop)))

/-! ### Minimal fields, and the quantifier "for all but finitely many"

For a condition `p` on the elements of `K`, Mathlib's `∀ᶠ x in cofinite, p x` says that `p x` holds
for all but finitely many `x`. -/

theorem eventually_or_finite (h : Language.ring.IsMinimal K) {p : K → Prop}
    (hp : Def {v : Unit → K | p (v ())}) : (∀ᶠ x in cofinite, p x) ∨ {x | p x}.Finite :=
  (h.2 _ (definable₁_of_def hp)).symm

theorem eventually_iff_infinite (h : Language.ring.IsMinimal K) {p : K → Prop}
    (hp : Def {v : Unit → K | p (v ())}) : (∀ᶠ x in cofinite, p x) ↔ {x | p x}.Infinite := by
  have := h.infinite
  refine ⟨fun hev hfin => ?_, fun hinf => (eventually_or_finite h hp).resolve_right hinf⟩
  obtain ⟨x, hx, hx'⟩ := (hev.and hfin.eventually_cofinite_notMem).exists
  exact hx' hx

theorem not_eventually_iff (h : Language.ring.IsMinimal K) {p : K → Prop}
    (hp : Def {v : Unit → K | p (v ())}) :
    (¬∀ᶠ x in cofinite, p x) ↔ ∀ᶠ x in cofinite, ¬p x := by
  rw [eventually_iff_infinite h hp, Set.not_infinite, eventually_cofinite]
  simp

theorem eventually_or_iff (h : Language.ring.IsMinimal K) {p q : K → Prop}
    (hp : Def {v : Unit → K | p (v ())}) (hq : Def {v : Unit → K | q (v ())}) :
    (∀ᶠ x in cofinite, p x ∨ q x) ↔ (∀ᶠ x in cofinite, p x) ∨ ∀ᶠ x in cofinite, q x := by
  rw [eventually_iff_infinite h hp, eventually_iff_infinite h hq,
    eventually_iff_infinite h (def_or hp hq), ← Set.infinite_union]
  rfl

/-- A definable condition holds for all but finitely many elements if and only if the set that it
defines and one of its translates cover the field. -/
theorem eventually_iff_exists_translate (h : Language.ring.IsMinimal K) {p : K → Prop}
    (hp : Def {v : Unit → K | p (v ())}) :
    (∀ᶠ x in cofinite, p x) ↔ ∃ t, ∀ x, p x ∨ p (x - t) := by
  have := h.infinite
  constructor
  · intro hev
    have hfin : {x | ¬p x}.Finite := hev
    obtain ⟨t, ht⟩ := (hfin.image2 (fun a b => a - b) hfin).exists_notMem
    refine ⟨t, fun x => ?_⟩
    by_contra! hc
    exact ht ⟨x, hc.1, x - t, hc.2, sub_sub_cancel x t⟩
  · rintro ⟨t, ht⟩
    refine (eventually_or_finite h hp).resolve_right fun hfin => Set.infinite_univ (α := K) ?_
    refine (hfin.union (hfin.image fun x => x + t)).subset fun x _ => ?_
    rcases ht x with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨x - t, hx, sub_add_cancel x t⟩

/-- The quantifier "for all but finitely many" preserves definability in a minimal field. -/
theorem def_eventually (h : Language.ring.IsMinimal K) {p : (α → K) → K → Prop}
    (hp : Def {w : α ⊕ Unit → K | p (w ∘ Sum.inl) (w (Sum.inr ()))}) :
    Def {v | ∀ᶠ x in cofinite, p v x} := by
  have key : ∀ v, (∀ᶠ x in cofinite, p v x) ↔ ∃ t, ∀ x, p v x ∨ p v (x - t) := fun v =>
    eventually_iff_exists_translate h (by simpa using def_fibre hp v)
  simp only [key]
  exact def_exists (def_forall (def_or
    (def_subst_last hp (g := Sum.inl ∘ Sum.inl) (defFun_var (Sum.inr ())))
    (def_subst_last hp (g := Sum.inl ∘ Sum.inl)
      (defFun_sub (defFun_var (Sum.inr ())) (defFun_var (Sum.inl (Sum.inr ())))))))

/-! ### Values of polynomials -/

/-- A polynomial function that is not constant takes infinitely many values on an infinite field. -/
theorem infinite_range_eval {K : Type*} [Field K] [Infinite K] (f : Polynomial K)
    (hf : 0 < f.natDegree) : (Set.range fun x => f.eval x).Infinite := by
  intro hfin
  have hpre := hfin.preimage' (f := fun x => f.eval x) fun b _ => ?_
  · exact Set.infinite_univ (α := K) (by simpa using hpre)
  · have hne : f - Polynomial.C b ≠ 0 := fun h => by
      have hdeg := Polynomial.natDegree_sub_C (p := f) (a := b)
      rw [h, Polynomial.natDegree_zero] at hdeg
      omega
    exact (Polynomial.finite_setOfPred_isRoot hne).subset fun x hx => by
      simpa [sub_eq_zero] using hx

/-- In a minimal field, a polynomial function that is not constant takes all but finitely many
values. -/
theorem eventually_exists_eval_eq (h : Language.ring.IsMinimal K) (f : Polynomial K)
    (hf : 0 < f.natDegree) : ∀ᶠ y in cofinite, ∃ x, f.eval x = y := by
  have := h.infinite
  exact (eventually_iff_infinite h (p := fun y => ∃ x, f.eval x = y)
    (def_exists (def_eq (by fun_prop) (by fun_prop)))).2 (infinite_range_eval f hf)

/-! ### A tactic -/

/-- `def_tac` proves goals `Def {v | …}` whose condition is built with connectives, quantifiers over
the elements of the field (also "for all but finitely many", if the hypothesis that the field is
minimal is in the context) and equations between definable functions. With `def_tac [h₁, …, hₙ]` the
condition may also contain the unary and binary relations of the hypotheses `hᵢ`, which have the
form `Def {v : Unit → K | p (v ())}` or `Def {v : Fin 2 → K | R (v 0) (v 1)}`. The parts that the
tactic cannot prove remain as goals. -/
syntax "def_tac" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| def_tac) => `(tactic| def_tac [])
  | `(tactic| def_tac [$ts,*]) => do
    let mut atom ← `(tactic| fail)
    for t in ts.getElems do
      atom ← `(tactic| first
        | $atom:tactic
        | with_reducible refine def_subst₁ $t ?_
        | with_reducible refine def_subst₂ $t ?_ ?_)
    `(tactic| repeat' first
      | with_reducible assumption
      | $atom:tactic
      | fun_prop
      | with_reducible refine def_const _
      | with_reducible refine def_eq ?_ ?_
      | with_reducible refine def_and ?_ ?_
      | with_reducible refine def_or ?_ ?_
      | with_reducible refine def_not ?_
      | with_reducible refine def_iff ?_ ?_
      | with_reducible refine def_exists ?_
      | with_reducible refine def_eventually (by assumption) ?_
      | with_reducible refine def_imp ?_ ?_
      | with_reducible refine def_forall ?_)

example (h : Language.ring.IsMinimal K) (R : K → K → Prop) (T : Set K)
    (hR : Def {v : Fin 2 → K | R (v 0) (v 1)}) (hT : Def {v : Unit → K | v () ∈ T}) (a : K) :
    Def {v : Unit → K | ∃ y ∉ T, (∀ᶠ x in cofinite, R x (a * y)) ∧ ∀ x, R x (y + 1) → x = v ()} :=
  by def_tac [hR, hT]

end P0095
