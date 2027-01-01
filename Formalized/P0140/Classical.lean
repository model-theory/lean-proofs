module

public import Formalized.Common.ContinuousLogic.Classical
public import Formalized.P0140.Original

/-!
# Frequency interpretation measures in classical logic

Let `U` be a structure of classical logic. We regard it as a structure of continuous logic whose
relations have the values `0` and `1` (`Formalized.Common.ContinuousLogic.Classical`). Here we
state the original definition of frequency interpretation measures with classical formulas.

* `P0140.prob μ φ b`: the number `μ(φ(x, b))` for a classical formula `φ(x, y)`. This is the measure
  of the set of the types that contain the formula `φ(x, b)`.
* `P0140.IsFimClassical μ M`: the definition of frequency interpretation measures over `M` with
  classical formulas.
* `P0140.IsFimOriginal.isFimClassical`: if `μ` is a frequency interpretation measure over `M` in the
  sense of continuous logic, then also in the sense of classical logic.
-/

public section

open FirstOrder Set Filter Topology MeasureTheory ContinuousLogic

universe u v w w'

namespace P0140

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {x : Type}

/-- The measure of the set of all global types that contain the classical formula `φ(x, b)`. -/
@[expose] noncomputable def prob (μ : KeislerMeasure (classical L) U x) {η : Type w'}
    (φ : L.Formula (x ⊕ η)) (b : η → U) : ℝ :=
  μ.toMeasure.real {p | p.eval (ofFormula φ) b = 1}

open Classical in
/-- The definition of frequency interpretation measures over `M` in classical logic.

* The measure `μ` is definable over `M`: for every formula `φ(x, y)` and every `ε > 0` there are
  finitely many formulas `ψᵣ(y)` over `M` that cover the set of the tuples `b`, such that the number
  `μ(φ(x, b))` differs from `r` by at most `ε` if `b` satisfies `ψᵣ`.
* For every formula `φ(x, y)` there are formulas `θₙ(x₁, …, xₙ)` over `M` such that `μ⁽ⁿ⁾(θₙ)` tends
  to `1`, and such that, for every `ε > 0` and all sufficiently large `n`, if `(a₁, …, aₙ)`
  satisfies `θₙ`, then for every `b` the proportion of the indices `i` with `φ(aᵢ, b)` differs from
  `μ(φ(x, b))` by at most `ε`. -/
@[expose] def IsFimClassical (μ : KeislerMeasure (classical L) U x) (M : Set U) : Prop :=
  (∀ (e : ℕ) (φ : L.Formula (x ⊕ Fin e)) (ε : ℝ), 0 < ε →
    ∃ (S : Finset ℝ) (ψ : ℝ → L.Formula (Fin e ⊕ M)), ∀ b : Fin e → U,
      (∃ r ∈ S, (ψ r).Realize (Sum.elim b (↑))) ∧
        ∀ r, (ψ r).Realize (Sum.elim b (↑)) → |prob μ φ b - r| ≤ ε) ∧
  ∀ (e : ℕ) (φ : L.Formula (x ⊕ Fin e)), ∃ θ : ∀ n : ℕ, L.Formula ((Fin n × x) ⊕ M),
    Tendsto (fun n => μ.morleyPow n fun a =>
      if (θ n).Realize (Sum.elim (fun z => a z.1 z.2) (↑)) then 1 else 0) atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ a : Fin n → x → U,
      (θ n).Realize (Sum.elim (fun z => a z.1 z.2) (↑)) → ∀ b : Fin e → U,
        |(Nat.card {i // φ.Realize (Sum.elim (a i) b)} : ℝ) / n - prob μ φ b| ≤ ε

variable [Nonempty U]

/-- A classical formula has the value `0` or `1` at every global type. -/
theorem eval_ofFormula_mem (p : GlobalType (classical L) U x) {η : Type w'}
    (φ : L.Formula (x ⊕ η)) (b : η → U) : p.eval (ofFormula φ) b ∈ ({0, 1} : Set ℝ) := by
  classical
  rw [← (toFinite ({0, 1} : Set ℝ)).isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, ha⟩ := p.finSat {(ofFormula φ).relabel (Sum.map id b)} ε hε
  have h1 := ha _ (Finset.mem_singleton_self _)
  refine ⟨_, ?_, by rwa [dist_comm, Real.dist_eq]⟩
  rw [Formula.realize_relabel, realize_ofFormula]
  split_ifs <;> simp

/-- The integral of a classical formula with respect to a Keisler measure is the measure of the set
of the types that contain this formula. -/
theorem eval_ofFormula (μ : KeislerMeasure (classical L) U x) {η : Type w'}
    (φ : L.Formula (x ⊕ η)) (b : η → U) : μ.eval (ofFormula φ) b = prob μ φ b := by
  have h1 : MeasurableSet {p : GlobalType (classical L) U x | p.eval (ofFormula φ) b = 1} :=
    (isClosed_eq (GlobalType.continuous_eval _ _) continuous_const).measurableSet
  rw [prob, ← integral_indicator_one h1, KeislerMeasure.eval]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  rcases eval_ofFormula_mem p φ b with h | h
  · simp [indicator, h]
  · simp [indicator, show p.eval (ofFormula φ) b = 1 from h]

/-- If `μ` is a frequency interpretation measure over `M` in the sense of continuous logic, then
also in the sense of classical logic. -/
theorem IsFimOriginal.isFimClassical [Finite x] {μ : KeislerMeasure (classical L) U x} {M : Set U}
    (h : IsFimOriginal μ M) : IsFimClassical μ M := by
  classical
  refine ⟨fun e φ ε hε => ?_, fun e φ => ?_⟩
  · obtain ⟨θ, hθ⟩ := h.1 e (ofFormula φ) ε hε
    obtain ⟨S, ψ, hψ⟩ := exists_finset_formula.{u, v, w, w} θ
    refine ⟨S, ψ, fun b => ⟨⟨_, (hψ U _).1, ((hψ U _).2 _).2 rfl⟩, fun r hr => ?_⟩⟩
    rw [← eval_ofFormula, ← ((hψ U _).2 r).1 hr]
    exact hθ b
  · obtain ⟨θ, hθ01, hθ, hN⟩ := h.2 e (ofFormula φ)
    choose S ψ hψ using fun n => exists_finset_formula.{u, v, w, w} (θ n)
    let χ : ∀ n, L.Formula ((Fin n × x) ⊕ M) := fun n =>
      Language.Formula.iSup fun s : {s : S n // 0 < (s : ℝ)} => ψ n s
    have hχ : ∀ n (a : (Fin n × x) ⊕ M → U), (χ n).Realize a ↔ 0 < (θ n).realize a := by
      intro n a
      simp only [χ, Language.Formula.realize_iSup, (hψ n U a).2]
      constructor
      · rintro ⟨s, hs⟩
        exact hs ▸ s.2
      · exact fun h => ⟨⟨⟨_, (hψ n U a).1⟩, h⟩, rfl⟩
    refine ⟨χ, ?_, fun ε hε => ?_⟩
    · obtain ⟨m, hm⟩ := exists_mean μ
      have hm' : ∀ {η : Type} [Finite η] (φ : Formula (classical L) (x ⊕ η)) (b : η → U),
          μ.eval φ b = m fun a => φ.realize (Sum.elim a b) := fun φ b => hm φ b
      simp only [fun n => morleyPow_eq_pow hm' h.1 (isPredicate_formula (θ n))] at hθ
      have h1 : ∀ n, IsPredicate (classical L) fun a : Fin n → x → U =>
          if (χ n).Realize (Sum.elim (fun z => a z.1 z.2) (↑)) then (1 : ℝ) else 0 := fun n => by
        simpa only [realize_ofFormula] using isPredicate_formula (U := U) (ofFormula (χ n))
      simp only [fun n => morleyPow_eq_pow hm' h.1 (h1 n)]
      have h2 : ∀ n (a : Fin n → x → U),
          |if (χ n).Realize (Sum.elim (fun z => a z.1 z.2) (↑)) then (1 : ℝ) else 0| ≤ 1 :=
        fun n a => by split_ifs <;> simp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hθ tendsto_const_nhds (fun n => ?_)
        fun n => (abs_le.1 ((m.pow n).abs_map_le (h2 n))).2
      refine (m.pow n).mono (C := 1) (D := 1) (fun a => ?_) (h2 n) fun a => ?_
      · rw [abs_of_nonneg (hθ01 n _).1]
        exact (hθ01 n _).2
      · split_ifs with h3
        · exact (hθ01 n _).2
        · exact not_lt.1 fun h4 => h3 ((hχ n _).2 h4)
    · obtain ⟨N, hN⟩ := hN ε hε
      refine ⟨N, fun n hn a ha b => ?_⟩
      have h1 := hN n hn a ((hχ n _).1 ha) b
      simp only [realize_ofFormula, eval_ofFormula] at h1
      rwa [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        inv_mul_eq_div] at h1

end P0140
