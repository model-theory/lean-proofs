module

public import Formalized.Common.GaugedLogic.Bound

/-!
# Unbounded continuous logic: the translation of axioms into theories

See `Formalized.Common.GaugedLogic.Basic` for the logic and for the source [BDHS].

A statement "for all tuples `x` we have `φ(x) = 0`" is not a condition of unbounded continuous
logic, because the quantifiers contain cut-offs. But it is equivalent to the set of the conditions
`sup_x fₖ(ht x) · |φ(x)| = 0` for all natural numbers `k`, where `fₖ` is the cut-off between `k` and
`k + 1` [BDHS, Example 11.7]. In the same way, a statement "for all `x` there is `y` with
`φ(x, y) = 0`" is equivalent to a set of conditions if the values of `φ` are `0` and `1` only and if
the gauge of `y` can be bounded in terms of the gauge of `x`.

## Main definitions and results

* `GaugedLogic.forallTheory φ` and `GaugedLogic.models_forallTheory`: the theory of the statement
  "`φ(x) = 0` for all `x`".
* `GaugedLogic.forallExistsTheory R φ` and `GaugedLogic.models_forallExistsTheory`: the theory of
  the statement "for all `x` there is `y` with `φ(x, y) = 0`". The two directions are stated
  separately under weaker hypotheses in `GaugedLogic.exists_of_models_forallExistsTheory` and
  `GaugedLogic.models_forallExistsTheory_of_forall`.
-/

@[expose] public section

open FirstOrder
open scoped CompactlySupported

universe u v w w' w''

namespace GaugedLogic

variable {L : Language.{u, v}} {Δ : Moduli L} {M : Type w} [Structure L M] {α : Type w'}
  {β : Type w''} [Finite α] [Finite β]

/-- The theory of the statement "`φ(x) = 0` for all tuples `x`": it consists of the conditions
`sup_x fₖ(ht x) · |φ(x)| = 0` for all natural numbers `k`, where `fₖ` is the cut-off between `k` and
`k + 1` [BDHS, Example 11.7]. -/
noncomputable def forallTheory (φ : Formula L α) : Theory L :=
  Set.range fun k : ℕ => φ.abs.supAll (cutoff k 1 one_pos)

/-- The models of the theory of the statement "`φ(x) = 0` for all tuples `x`" are the structures
that satisfy the statement. -/
theorem models_forallTheory (hM : IsGauged Δ M) (φ : Formula L α) :
    Models M (forallTheory φ) ↔ ∀ x : α → M, φ.value x = 0 := by
  rw [Models, forallTheory, Set.forall_mem_range]
  simp only [Formula.valueIn_supAll_eq_zero_iff hM, Formula.value_abs]
  refine ⟨fun h x => ?_, fun h k x => by simp [h x]⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (tupleGauge L x)
  have h1 := h k x
  rw [cutoff_eq_one one_pos (by rwa [abs_of_nonneg (hM.tupleGauge_nonneg x)]), one_mul] at h1
  exact abs_nonpos_iff.1 h1

/-- The theory of the statement "for all tuples `x` there is a tuple `y` with `φ(x, y) = 0`": it
consists of the conditions `sup_x fₖ(ht x) · (1 - sup_y gₖ(ht y) · (1 - φ(x, y))) = 0` for all
natural numbers `k`, where `fₖ` is the cut-off between `k` and `k + 1` and `gₖ` is the cut-off
between `R (k + 1)` and `R (k + 1) + 1`. This makes sense only for formulas `φ` with the values `0`
and `1`, and the function `R` has to be a bound for the gauge of `y` in terms of the gauge
of `x`. -/
noncomputable def forallExistsTheory (R : ℝ → ℝ) (φ : Formula L (α ⊕ β)) : Theory L :=
  Set.range fun k : ℕ => (1 - Formula.sup (cutoff (R (k + 1)) 1 one_pos) (1 - φ)).supAll
    (cutoff k 1 one_pos)

/-- In a model of the theory of the statement "for all tuples `x` there is a tuple `y` with
`φ(x, y) = 0`" the statement is true, if `φ` has only the values `0` and `1`. -/
theorem exists_of_models_forallExistsTheory (hM : IsGauged Δ M) {R : ℝ → ℝ}
    {φ : Formula L (α ⊕ β)} (h : Models M (forallExistsTheory R φ))
    (hφ : ∀ (x : α → M) (y : β → M), φ.value (Sum.elim x y) = 0 ∨ φ.value (Sum.elim x y) = 1)
    (x : α → M) : ∃ y : β → M, φ.value (Sum.elim x y) = 0 := by
  rw [Models, forallExistsTheory, Set.forall_mem_range] at h
  simp only [Formula.valueIn_supAll_eq_zero_iff hM, Formula.value_sub, Formula.value_one] at h
  obtain ⟨k, hk⟩ := exists_nat_ge (tupleGauge L x)
  have h1 := h k x
  rw [cutoff_eq_one one_pos (by rwa [abs_of_nonneg (hM.tupleGauge_nonneg x)]), one_mul] at h1
  obtain ⟨y, h2⟩ := Formula.exists_lt_of_lt_value_sup (c := 0) le_rfl (by linarith)
  refine ⟨y, (hφ x y).resolve_right fun h3 => ?_⟩
  rw [Formula.value_sub, Formula.value_one, h3, sub_self, mul_zero] at h2
  exact h2.false

/-- If for every tuple `x` there is a tuple `y` with `φ(x, y) = 0` whose gauge is bounded in terms
of the gauge of `x` by a monotone function `R`, then the structure is a model of the theory of the
statement "for all tuples `x` there is a tuple `y` with `φ(x, y) = 0`". -/
theorem models_forallExistsTheory_of_forall (hM : IsGauged Δ M) {R : ℝ → ℝ} (hR : Monotone R)
    {φ : Formula L (α ⊕ β)} (h : ∀ x : α → M, ∃ y : β → M, φ.value (Sum.elim x y) = 0 ∧
      tupleGauge L y ≤ R (tupleGauge L x)) : Models M (forallExistsTheory R φ) := by
  rw [Models, forallExistsTheory, Set.forall_mem_range]
  simp only [Formula.valueIn_supAll_eq_zero_iff hM, Formula.value_sub, Formula.value_one]
  intro k x
  by_cases hx : cutoff (k : ℝ) 1 one_pos (tupleGauge L x) = 0
  · rw [hx, zero_mul]
  · refine mul_nonpos_of_nonneg_of_nonpos (cutoff_nonneg one_pos) ?_
    obtain ⟨y, h1, hy⟩ := h x
    have h2 := Formula.le_value_sup (cutoff (R (k + 1)) 1 one_pos) (1 - φ) x hM y
    have h3 : tupleGauge L y ≤ R (k + 1) :=
      hy.trans (hR ((le_abs_self _).trans (abs_lt_of_cutoff_ne_zero one_pos hx).le))
    rw [cutoff_eq_one one_pos (by rwa [abs_of_nonneg (hM.tupleGauge_nonneg y)]), one_mul,
      Formula.value_sub, Formula.value_one, h1, sub_zero] at h2
    linarith

/-- The models of the theory of the statement "for all tuples `x` there is a tuple `y` with
`φ(x, y) = 0`" are the structures that satisfy the statement, if `φ` has only the values `0` and `1`
and if the gauge of `y` is bounded in terms of the gauge of `x` by a monotone function `R`. -/
theorem models_forallExistsTheory (hM : IsGauged Δ M) {R : ℝ → ℝ} (hR : Monotone R)
    (φ : Formula L (α ⊕ β)) (hφ : ∀ (x : α → M) (y : β → M), φ.value (Sum.elim x y) = 0 ∨
      φ.value (Sum.elim x y) = 1)
    (hy : ∀ (x : α → M) (y : β → M), φ.value (Sum.elim x y) = 0 →
      tupleGauge L y ≤ R (tupleGauge L x)) :
    Models M (forallExistsTheory R φ) ↔
      ∀ x : α → M, ∃ y : β → M, φ.value (Sum.elim x y) = 0 :=
  ⟨fun h => exists_of_models_forallExistsTheory hM h hφ, fun h =>
    models_forallExistsTheory_of_forall hM hR fun x => (h x).imp fun y h => ⟨h, hy x y h⟩⟩

end GaugedLogic
