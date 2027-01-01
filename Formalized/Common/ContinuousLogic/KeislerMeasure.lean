module

public import Formalized.Common.ContinuousLogic.Types
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Keisler measures in continuous logic

Let `N` be a structure of continuous logic. The set of the global types in the variables `x` is a
topological space, whose topology is the coarsest one for which all formulas are continuous
functions. A *global Keisler measure* is a regular Borel probability measure on this space.

* `ContinuousLogic.KeislerMeasure L N x`: the global Keisler measures in the variables `x`.
* `ContinuousLogic.KeislerMeasure.eval μ φ c`: the number `μ(φ(x, c))`, that is, the integral of the
  formula `φ(x, c)` with respect to `μ`.
* `ContinuousLogic.KeislerMeasure.IsDefinable μ M`: for every formula `φ(x, y)`, the function
  `b ↦ μ(φ(x, b))` is a uniform limit of formulas with parameters from `M`. If `N` is a monster
  model and `M` is small, then this means that the number `μ(φ(x, b))` depends only on the type of
  `b` over `M`, and that it is a continuous function of this type.
* `ContinuousLogic.KeislerMeasure.morleyPow μ n`: the `n`-th Morley power `μ⁽ⁿ⁾(x₁, …, xₙ)` of a
  definable measure `μ`, which is defined by `μ⁽ⁿ⁺¹⁾(x₁, …, xₙ₊₁) = μ(x₁) ⊗ μ⁽ⁿ⁾(x₂, …, xₙ₊₁)`.
* `ContinuousLogic.KeislerMeasure.IsFim μ M`: the measure `μ` is a *frequency interpretation
  measure* over `M`. This means that `μ` is definable over `M`, and that long random samples
  approximate `μ` uniformly: the expected value of
  `sup_b |(φ(x₁, b) + ⋯ + φ(xₙ, b)) / n - μ(φ(x, b))|` with respect to `μ⁽ⁿ⁾` tends to zero.

The Morley powers have to be evaluated at functions that are not formulas, but uniform limits of
formulas. Therefore we extend `μ` from formulas to all functions on the `x`-tuples from `N` by an
upper integral (`ContinuousLogic.KeislerMeasure.integral`). For a uniform limit of formulas, this
is the usual integral of the corresponding continuous function on the space of types, since both are
continuous with respect to uniform convergence
(`ContinuousLogic.KeislerMeasure.abs_integral_sub_eval_le`).

The notion of a frequency interpretation measure is due to E. Hrushovski, A. Pillay and P. Simon,
*Generically stable and smooth measures in NIP theories*. Their definition is formulated in a
different way; the present form is from G. Conant, K. Gannon and J. E. Hanson, *Generic stability,
randomizations and NIP formulas*, where the equivalence is proved. A formal proof of the equivalence
is in `Formalized.P0140.Original`.
-/

@[expose] public section

open FirstOrder Set Filter Topology MeasureTheory

universe u v w w'

namespace ContinuousLogic

variable {L : Language.{u, v}} {N : Type w} [Structure L N] {x : Type}

namespace GlobalType

/-- The logic topology on the space of the global types. -/
instance : TopologicalSpace (GlobalType L N x) := .induced val inferInstance

instance : MeasurableSpace (GlobalType L N x) := borel _

instance : BorelSpace (GlobalType L N x) := ⟨rfl⟩

theorem continuous_eval {η : Type w'} (φ : Formula L (x ⊕ η)) (c : η → N) :
    Continuous fun p : GlobalType L N x => p.eval φ c :=
  (continuous_apply _).comp continuous_induced_dom

theorem eval_mono (p : GlobalType L N x) {η η' : Type*} {φ : Formula L (x ⊕ η)}
    {ψ : Formula L (x ⊕ η')} {c : η → N} {c' : η' → N}
    (h : ∀ a, φ.realize (Sum.elim a c) ≤ ψ.realize (Sum.elim a c')) :
    p.eval φ c ≤ p.eval ψ c' := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩ := p.finSat {φ.relabel (Sum.map id c), ψ.relabel (Sum.map id c')} (ε / 2)
    (half_pos hε)
  have h1 := abs_lt.1 (ha _ (Finset.mem_insert_self _ _))
  have h2 := abs_lt.1 (ha _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  simp only [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, Function.id_comp]
    at h1 h2
  simp only [eval]
  linarith [h a]

end GlobalType

variable (L N x) in
/-- A global Keisler measure: a regular Borel probability measure on the space of the global
types. -/
structure KeislerMeasure where
  /-- The measure on the space of the global types. -/
  toMeasure : Measure (GlobalType L N x)
  isProbabilityMeasure : IsProbabilityMeasure toMeasure
  regular : toMeasure.Regular

namespace KeislerMeasure

variable (μ : KeislerMeasure L N x) {M : Set N}

/-- The number `μ(φ(x, c))`: the integral of the formula `φ(x, c)` with respect to `μ`. -/
noncomputable def eval {η : Type w'} (φ : Formula L (x ⊕ η)) (c : η → N) : ℝ :=
  ∫ p, p.eval φ c ∂μ.toMeasure

/-- The measure `μ` is definable over `M`: for every formula `φ(x, y)`, the function
`b ↦ μ(φ(x, b))` is a uniform limit of formulas with parameters from `M`. -/
def IsDefinable (M : Set N) : Prop :=
  ∀ (m : ℕ) (φ : Formula L (x ⊕ Fin m)) (ε : ℝ), 0 < ε →
    ∃ θ : Formula L (Fin m ⊕ M), ∀ b : Fin m → N, |μ.eval φ b - θ.realize (Sum.elim b (↑))| ≤ ε

/-- The integral of a function `F` on the `x`-tuples from `N`: the infimum of the numbers `μ(ψ)` for
the formulas `ψ` over `N` with `F ≤ ψ`. If `F` is a uniform limit of formulas, then this is the
usual integral of the corresponding continuous function on the space of types. -/
noncomputable def integral (F : (x → N) → ℝ) : ℝ :=
  sInf {r | ∃ ψ : Formula L (x ⊕ N), (∀ a, F a ≤ ψ.realize (Sum.elim a id)) ∧ r = μ.eval ψ id}

/-- The Morley power `μ⁽ⁿ⁾(x₁, …, xₙ)`, regarded as a functional: `μ⁽ⁿ⁺¹⁾(F)` is the value of `μ⁽ⁿ⁾`
at the function that maps `(c₂, …, cₙ₊₁)` to the integral of `F(x₁, c₂, …, cₙ₊₁)` with respect
to `μ`. -/
noncomputable def morleyPow : ∀ n : ℕ, ((Fin n → x → N) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | n + 1, F => morleyPow n fun c => μ.integral fun a => F (Fin.cons a c)

/-- The largest difference between the measure `μ(φ(x, b))` and the average of the values
`φ(a i, b)`, over all parameters `b`. -/
noncomputable def sampleError {m : ℕ} (φ : Formula L (x ⊕ Fin m)) (n : ℕ) (a : Fin n → x → N) : ℝ :=
  ⨆ b : Fin m → N, |(n : ℝ)⁻¹ * ∑ i, φ.realize (Sum.elim (a i) b) - μ.eval φ b|

/-- The measure `μ` is a frequency interpretation measure over `M`: it is definable over `M`, and
for every formula, the expected error of a random sample of length `n` with respect to the Morley
power `μ⁽ⁿ⁾` tends to zero. -/
structure IsFim (M : Set N) : Prop where
  isDefinable : μ.IsDefinable M
  tendsto : ∀ (m : ℕ) (φ : Formula L (x ⊕ Fin m)),
    Tendsto (fun n => μ.morleyPow n (μ.sampleError φ n)) atTop (𝓝 0)

/-! ### Elementary properties -/

theorem eval_relabel {η : Type w'} {θ : Type*} (φ : Formula L (x ⊕ η)) (g : η → θ) (c : θ → N) :
    μ.eval (φ.relabel (Sum.map id g)) c = μ.eval φ (c ∘ g) := by
  simp only [eval, GlobalType.eval_relabel]

variable [Nonempty N]

theorem integrable_eval {η : Type w'} (φ : Formula L (x ⊕ η)) (c : η → N) :
    Integrable (fun p : GlobalType L N x => p.eval φ c) μ.toMeasure := by
  have := μ.isProbabilityMeasure
  obtain ⟨C, hC⟩ := φ.exists_abs_realize_le (N := N)
  exact (integrable_const C).mono'
    (GlobalType.continuous_eval φ c).measurable.aestronglyMeasurable
    (Eventually.of_forall fun p => p.abs_eval_le fun a => hC _)

theorem eval_mono {η η' : Type*} {φ : Formula L (x ⊕ η)} {ψ : Formula L (x ⊕ η')} {c : η → N}
    {c' : η' → N} (h : ∀ a, φ.realize (Sum.elim a c) ≤ ψ.realize (Sum.elim a c')) :
    μ.eval φ c ≤ μ.eval ψ c' :=
  integral_mono (μ.integrable_eval φ c) (μ.integrable_eval ψ c') fun p => p.eval_mono h

theorem eval_add_const {η : Type w'} (φ : Formula L (x ⊕ η)) (r : ℝ) (c : η → N) :
    μ.eval (φ + .const r) c = μ.eval φ c + r := by
  have := μ.isProbabilityMeasure
  have h : ∀ p : GlobalType L N x, p.eval (φ + .const r) c = p.eval φ c + r := fun p => by
    refine (p.eval_conn _ _ _).trans ?_
    simp
  simp only [eval, h]
  rw [integral_add (μ.integrable_eval φ c) (integrable_const r)]
  simp

/-- If `F` is close to a formula, then the integral of `F` is close to the value of the formula. In
particular, `μ.integral` agrees with `μ.eval` at formulas, and at uniform limits of formulas it is
the limit of the values of `μ.eval`. -/
theorem abs_integral_sub_eval_le {F : (x → N) → ℝ} {η : Type w'} {φ : Formula L (x ⊕ η)}
    {c : η → N} {ε : ℝ} (h : ∀ a, |F a - φ.realize (Sum.elim a c)| ≤ ε) :
    |μ.integral F - μ.eval φ c| ≤ ε := by
  let φ' : Formula L (x ⊕ N) := φ.relabel (Sum.map id c)
  have h1 : ∀ a, φ'.realize (Sum.elim a id) = φ.realize (Sum.elim a c) := fun a => by
    simp [φ', Sum.elim_comp_map]
  have h2 : μ.eval φ' id = μ.eval φ c := by rw [eval_relabel, Function.id_comp]
  have h3 : ∀ r ∈ {r | ∃ ψ : Formula L (x ⊕ N), (∀ a, F a ≤ ψ.realize (Sum.elim a id)) ∧
      r = μ.eval ψ id}, μ.eval φ c - ε ≤ r := by
    rintro _ ⟨ψ, hψ, rfl⟩
    have h4 := μ.eval_mono (φ := φ' + .const (-ε)) (ψ := ψ) (c := id) (c' := id) fun a => by
      rw [Formula.realize_add, Formula.realize_const, h1]
      linarith [hψ a, (abs_le.1 (h a)).1]
    rw [eval_add_const, h2] at h4
    linarith
  have h5 : μ.eval φ c + ε ∈ {r | ∃ ψ : Formula L (x ⊕ N),
      (∀ a, F a ≤ ψ.realize (Sum.elim a id)) ∧ r = μ.eval ψ id} := by
    refine ⟨φ' + .const ε, fun a => ?_, by rw [eval_add_const, h2]⟩
    rw [Formula.realize_add, Formula.realize_const, h1]
    linarith [(abs_le.1 (h a)).2]
  have h6 : μ.eval φ c - ε ≤ μ.integral F := le_csInf ⟨_, h5⟩ h3
  have h7 : μ.integral F ≤ μ.eval φ c + ε := csInf_le ⟨_, h3⟩ h5
  rw [abs_le]
  constructor <;> linarith

end KeislerMeasure

end ContinuousLogic
