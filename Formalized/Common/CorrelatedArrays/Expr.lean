module

public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.W.Cardinal
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Expressions for sets of natural numbers

Let `Φ k`, for `k` in an index set `K`, be binary operations on the family of all sets of natural
numbers. An *expression* is built from variables with these operations (`CorrelatedArrays.Expr`). If
the values of the variables are given, then it has a value (`CorrelatedArrays.Expr.eval`), which
depends only on the variables that occur in the expression. These form its *support*
(`CorrelatedArrays.Expr.supp`).

* If all operations are Borel functions, then the value of an expression is a Borel function of the
  values of the variables (`CorrelatedArrays.Expr.measurable_eval`).
* If there are only countably many operations and countably many variables, then there are only
  countably many expressions.
* We can replace the variables by others (`CorrelatedArrays.Expr.map`).
-/

@[expose] public section

open scoped Cardinal

open Cardinal

namespace CorrelatedArrays

/-- **Expressions** with the variables `var i`, for `i` in `ι`, and the binary operations with the
names `k` in `K`. -/
inductive Expr (K ι : Type) : Type
  | var (i : ι) : Expr K ι
  | app (k : K) (c d : Expr K ι) : Expr K ι

namespace Expr

variable {K ι κ : Type}

/-- The value of an expression, if `W i` is the value of the variable `i` and `Φ k` is the operation
with the name `k`. -/
def eval (Φ : K → Set ℕ → Set ℕ → Set ℕ) (W : ι → Set ℕ) : Expr K ι → Set ℕ
  | var i => W i
  | app k c d => Φ k (c.eval Φ W) (d.eval Φ W)

/-- The expression in which every variable `i` is replaced by `e i`. -/
def map (e : ι → κ) : Expr K ι → Expr K κ
  | var i => var (e i)
  | app k c d => app k (c.map e) (d.map e)

theorem eval_map (Φ : K → Set ℕ → Set ℕ → Set ℕ) (W : κ → Set ℕ) (e : ι → κ) (c : Expr K ι) :
    (c.map e).eval Φ W = c.eval Φ (W ∘ e) := by
  induction c with
  | var i => rfl
  | app k c d hc hd => simp only [map, eval, hc, hd]

section Support

variable [DecidableEq ι] [DecidableEq κ]

/-- The **support** of an expression: the finite set of all variables that occur in it. -/
def supp : Expr K ι → Finset ι
  | var i => {i}
  | app _ c d => c.supp ∪ d.supp

/-- The value of an expression depends only on the values of the variables in the support. -/
theorem eval_congr (Φ : K → Set ℕ → Set ℕ → Set ℕ) {W W' : ι → Set ℕ} {c : Expr K ι}
    (h : ∀ i ∈ c.supp, W i = W' i) : c.eval Φ W = c.eval Φ W' := by
  induction c with
  | var i => exact h i (Finset.mem_singleton_self i)
  | app k c d hc hd =>
    simp only [eval, hc fun i hi => h i (Finset.mem_union_left _ hi),
      hd fun i hi => h i (Finset.mem_union_right _ hi)]

theorem supp_map (e : ι → κ) (c : Expr K ι) : (c.map e).supp = c.supp.image e := by
  induction c with
  | var i => simp [map, supp]
  | app k c d hc hd => simp only [map, supp, hc, hd, Finset.image_union]

omit [DecidableEq ι] in
/-- If all variables of an expression are of the form `e j`, then it arises from an expression with
the variables `j`. -/
theorem exists_map_eq (e : ι → κ) {c : Expr K κ} (h : ∀ i ∈ c.supp, ∃ j, e j = i) :
    ∃ c' : Expr K ι, c'.map e = c := by
  induction c with
  | var i =>
    obtain ⟨j, rfl⟩ := h i (Finset.mem_singleton_self i)
    exact ⟨var j, rfl⟩
  | app k c d hc hd =>
    obtain ⟨c', rfl⟩ := hc fun i hi => h i (Finset.mem_union_left _ hi)
    obtain ⟨d', rfl⟩ := hd fun i hi => h i (Finset.mem_union_right _ hi)
    exact ⟨app k c' d', rfl⟩

end Support

/-- If all operations are Borel functions, then the value of an expression is a Borel function of
the values of the variables. -/
theorem measurable_eval {Φ : K → Set ℕ → Set ℕ → Set ℕ}
    (hΦ : ∀ k, Measurable fun p : Set ℕ × Set ℕ => Φ k p.1 p.2) (c : Expr K ι) :
    Measurable fun W : ι → Set ℕ => c.eval Φ W := by
  induction c with
  | var i => exact measurable_pi_apply i
  | app k c d hc hd => exact (hΦ k).comp (hc.prodMk hd)

/-- An expression as a tree: every node is a variable without successors, or the name of an
operation with two successors. -/
def toTree : Expr K ι → WType (Sum.elim (fun _ : ι => Empty) fun _ : K => Bool)
  | var i => ⟨.inl i, Empty.elim⟩
  | app k c d => ⟨.inr k, fun b : Bool => cond b c.toTree d.toTree⟩

theorem toTree_injective : Function.Injective (toTree : Expr K ι → _) := by
  intro c
  induction c with
  | var i =>
    rintro (j | ⟨k, c, d⟩) h
    · injection h with h
      injection h with h
      rw [h]
    · injection h with h
      cases h
  | app k c d hc hd =>
    rintro (j | ⟨k', c', d'⟩) h
    · injection h with h
      cases h
    · injection h with h h'
      injection h with h
      subst h
      have h := congrFun h'
      rw [hc (h true), hd (h false)]

/-- If there are countably many operations, then the number of expressions is at most the number of
variables, or `ℵ₀`. -/
theorem mk_le [Countable K] : #(Expr K ι) ≤ max #ι ℵ₀ := by
  have (a : ι ⊕ K) : Finite (Sum.elim (fun _ : ι => Empty) (fun _ : K => Bool) a) := by
    rcases a with a | a
    exacts [inferInstanceAs (Finite Empty), inferInstanceAs (Finite Bool)]
  refine (mk_le_of_injective toTree_injective).trans
    (WType.cardinalMk_le_max_aleph0_of_finite.trans ?_)
  rw [mk_sum, lift_id, lift_id]
  refine max_le (add_le_of_le (le_max_right _ _) (le_max_left _ _) ?_) (le_max_right _ _)
  exact (mk_le_aleph0_iff.2 inferInstance).trans (le_max_right _ _)

instance [Countable K] [Countable ι] : Countable (Expr K ι) :=
  mk_le_aleph0_iff.1 (mk_le.trans (max_le (mk_le_aleph0_iff.2 inferInstance) le_rfl))

end Expr

end CorrelatedArrays
