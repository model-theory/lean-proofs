module

public import Formalized.P0140.Link
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The original definition of frequency interpretation measures

Let `μ` be a global Keisler measure that is definable over `M`. We have defined that `μ` is a
frequency interpretation measure over `M` if the expected error of a random sample tends to zero.
The original definition is due to E. Hrushovski, A. Pillay and P. Simon (*Generically stable and
smooth measures in NIP theories*, Definition 2.7), for classical logic. For continuous logic see
G. Conant, K. Gannon and J. E. Hanson (*Generic stability, randomizations and NIP formulas*,
Definition 3.3). Here we show that our definition is equivalent to the original one
(`P0140.isFim_iff`). This says that for every formula `φ(x, y)` there are formulas `θₙ(x₁, …, xₙ)`
over `M` with values in `[0, 1]`, such that `μ⁽ⁿ⁾(θₙ)` tends to `1`, and such that for every `ε > 0`
and all sufficiently large `n` the average over every tuple `(a₁, …, aₙ)` with
`θₙ(a₁, …, aₙ) > 0` approximates `μ` up to `ε` for all formulas `φ(x, b)`. If `θₙ` is a formula of
classical logic, then it has only the values `0` and `1`, and `θₙ(a₁, …, aₙ) > 0` means that
`(a₁, …, aₙ)` satisfies `θₙ`.

For the proof we use that `μ` has the same values as a mean on the set of the `x`-tuples from the
model (`P0140.exists_mean`). Therefore the Morley powers of `μ` are linear and monotone on the
uniform limits of formulas.
-/

public section

open FirstOrder Set Filter Topology MeasureTheory ContinuousLogic

universe u v w w'

namespace P0140

variable {L : Language.{u, v}} {U : Type w} [Structure L U] [Nonempty U] {x : Type}

namespace Mean

variable {X ι : Type*} {F : ι → X → ℝ}

/-- The set of the families of values that means have at given functions. -/
@[expose] def values (F : ι → X → ℝ) : Set (ι → ℝ) := {v | ∃ m : Mean X, ∀ i, v i = m (F i)}

theorem convex_values (F : ι → X → ℝ) : Convex ℝ (values F) := by
  rintro v ⟨m, hm⟩ v' ⟨m', hm'⟩ a b ha hb hab
  refine ⟨⟨a • m.toLinearMap + b • m'.toLinearMap, fun G hG hG0 => ?_, ?_⟩, fun i => ?_⟩
  · exact add_nonneg (mul_nonneg ha (m.nonneg' G hG hG0)) (mul_nonneg hb (m'.nonneg' G hG hG0))
  · change a * m.toLinearMap 1 + b * m'.toLinearMap 1 = 1
    rw [m.one', m'.one', mul_one, mul_one, hab]
  · change a * v i + b * v' i = a * m (F i) + b * m' (F i)
    rw [hm, hm']

theorem isClosed_values [Nonempty X] (hF : ∀ i, ∃ C, ∀ x, |F i x| ≤ C) : IsClosed (values F) := by
  classical
  refine isClosed_iff_ultrafilter.2 fun v V hV hS => ?_
  let n : (ι → ℝ) → Mean X := fun w =>
    if h : w ∈ values F then h.choose else dirac (Classical.arbitrary X)
  obtain ⟨m, hm⟩ := exists_tendsto V n
  refine ⟨m, fun i => tendsto_nhds_unique (((continuous_apply i).tendsto v).comp hV) ?_⟩
  refine (hm (F i) (hF i)).congr' ?_
  filter_upwards [hS] with w hw
  simp only [n, dite_eq_left hw]
  exact (hw.choose_spec i).symm

end Mean

/-- The values of a global type at finitely many formulas are the values of a mean. -/
theorem val_mem_values {ι : Type} [Finite ι] (φ : ι → Formula L (x ⊕ U)) (p : GlobalType L U x) :
    (fun i => p.val (φ i)) ∈ Mean.values fun i (a : x → U) => (φ i).realize (Sum.elim a id) := by
  classical
  have := Fintype.ofFinite ι
  have h1 := Mean.isClosed_values (X := x → U)
    (F := fun i (a : x → U) => (φ i).realize (Sum.elim a id)) fun i => by
      obtain ⟨C, hC⟩ := (φ i).exists_abs_realize_le (N := U)
      exact ⟨C, fun a => hC _⟩
  rw [← h1.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, ha⟩ := p.finSat (finite_range φ).toFinset ε hε
  refine ⟨fun i => (φ i).realize (Sum.elim a id), ⟨Mean.dirac a, fun i => rfl⟩, ?_⟩
  rw [dist_comm, dist_pi_lt_iff hε]
  exact fun i => ha (φ i) (by simp)

/-- For every global Keisler measure there is a mean with the same values at all formulas. -/
theorem exists_mean (μ : KeislerMeasure L U x) : ∃ m : Mean (x → U), ∀ {η : Type w'}
    (φ : Formula L (x ⊕ η)) (c : η → U), μ.eval φ c = m fun a => φ.realize (Sum.elim a c) := by
  classical
  have := μ.isProbabilityMeasure
  -- first for finitely many formulas over `U`
  have h1 : ∀ s : Finset (Formula L (x ⊕ U)), ∃ m : Mean (x → U), ∀ φ ∈ s,
      μ.eval φ id = m fun a => φ.realize (Sum.elim a id) := by
    intro s
    let φ : Fin s.card → Formula L (x ⊕ U) := fun i => s.equivFin.symm i
    have hφ : ∀ (i : Fin s.card) (p : GlobalType L U x), p.eval (φ i) id = p.val (φ i) := by
      intro i p
      rw [GlobalType.eval, Sum.map_id_id, Formula.relabel_id]
    have hint : Integrable (fun p : GlobalType L U x => fun i => p.val (φ i)) μ.toMeasure :=
      integrable_pi_iff.2 fun i => (μ.integrable_eval (φ i) id).congr
        (Eventually.of_forall fun p => hφ i p)
    obtain ⟨m, hm⟩ := (Mean.convex_values _).integral_mem
      (Mean.isClosed_values fun i => by
        obtain ⟨C, hC⟩ := (φ i).exists_abs_realize_le (N := U)
        exact ⟨C, fun a => hC _⟩)
      (Eventually.of_forall fun p => val_mem_values φ p) hint
    refine ⟨m, fun ψ hψ => ?_⟩
    have h2 := hm (s.equivFin ⟨ψ, hψ⟩)
    have h3 : φ (s.equivFin ⟨ψ, hψ⟩) = ψ := by simp [φ]
    rw [eval_integral (integrable_pi_iff.1 hint)] at h2
    simp only [h3] at h2
    rw [← h2, KeislerMeasure.eval]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have := hφ (s.equivFin ⟨ψ, hψ⟩) p
    rwa [h3] at this
  choose n hn using h1
  let V : Ultrafilter (Finset (Formula L (x ⊕ U))) := Ultrafilter.of atTop
  have hV : (V : Filter (Finset (Formula L (x ⊕ U)))) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨m, hm⟩ := Mean.exists_tendsto V n
  refine ⟨m, fun {η} φ c => ?_⟩
  let ψ : Formula L (x ⊕ U) := φ.relabel (Sum.map id c)
  have h2 : ∀ a : x → U, ψ.realize (Sum.elim a id) = φ.realize (Sum.elim a c) := fun a => by
    simp [ψ, Sum.elim_comp_map]
  have h3 : μ.eval ψ id = μ.eval φ c := by rw [μ.eval_relabel, Function.id_comp]
  rw [← h3]
  simp only [← h2]
  obtain ⟨C, hC⟩ := ψ.exists_abs_realize_le (N := U)
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hm _ ⟨C, fun a => hC _⟩)
  filter_upwards [hV (Ici_mem_atTop {ψ})] with s hs
  exact hn s ψ (hs (Finset.mem_singleton_self ψ))

variable {μ : KeislerMeasure L U x} {M : Set U}

/-- The measure `μ` is a frequency interpretation measure over `M` in the original sense. For every
formula `φ(x, y)` there are formulas `θₙ(x₁, …, xₙ)` over `M` with values in `[0, 1]`, such that
`μ⁽ⁿ⁾(θₙ)` tends to `1`, and such that the realizations of `θₙ` for large `n` approximate `μ`
uniformly at the formulas `φ(x, b)`. -/
@[expose] def IsFimOriginal (μ : KeislerMeasure L U x) (M : Set U) : Prop :=
  μ.IsDefinable M ∧ ∀ (e : ℕ) (φ : Formula L (x ⊕ Fin e)),
    ∃ θ : ∀ n : ℕ, Formula L ((Fin n × x) ⊕ M),
      (∀ n (a : (Fin n × x) ⊕ M → U), (θ n).realize a ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun n => μ.morleyPow n fun a =>
        (θ n).realize (Sum.elim (fun z => a z.1 z.2) (↑))) atTop (𝓝 1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ a : Fin n → x → U,
        0 < (θ n).realize (Sum.elim (fun z => a z.1 z.2) (↑)) → ∀ b : Fin e → U,
          |(n : ℝ)⁻¹ * ∑ i, φ.realize (Sum.elim (a i) b) - μ.eval φ b| ≤ ε

omit [Nonempty U] in
theorem isPredicate_formula {n : ℕ} (θ : Formula L ((Fin n × x) ⊕ M)) :
    IsPredicate L fun a : Fin n → x → U => θ.realize (Sum.elim (fun z => a z.1 z.2) (↑)) := by
  intro ε hε
  refine ⟨θ.relabel (Sum.map id (↑)), fun a => ?_⟩
  rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, Function.id_comp, sub_self,
    abs_zero]
  exact hε.le

theorem bddAbove_sampleError (μ : KeislerMeasure L U x) {e : ℕ} (φ : Formula L (x ⊕ Fin e)) :
    ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) (a : Fin n → x → U) (b : Fin e → U),
      |(n : ℝ)⁻¹ * ∑ i, φ.realize (Sum.elim (a i) b) - μ.eval φ b| ≤ C := by
  obtain ⟨C, hC⟩ := φ.exists_abs_realize_le (N := U)
  obtain ⟨m, hm⟩ := exists_mean μ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary _))
  refine ⟨C + C, add_nonneg hC0 hC0, fun n a b => (abs_sub _ _).trans (add_le_add ?_ ?_)⟩
  · rcases n.eq_zero_or_pos with rfl | hn
    · simpa using hC0
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      rw [abs_mul, abs_of_pos (inv_pos.2 hn'), inv_mul_le_iff₀ hn']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C
        fun i _ => hC _).trans (le_of_eq ?_))
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [hm]
    exact m.abs_map_le fun a => hC _

/-- The two definitions of frequency interpretation measures are equivalent. -/
theorem isFim_iff [Finite x] : μ.IsFim M ↔ IsFimOriginal μ M := by
  obtain ⟨m, hm⟩ := exists_mean μ
  have hm' : ∀ {η : Type} [Finite η] (φ : Formula L (x ⊕ η)) (b : η → U),
      μ.eval φ b = m fun a => φ.realize (Sum.elim a b) := fun φ b => hm φ b
  constructor
  · rintro ⟨hμ, h⟩
    refine ⟨hμ, fun e φ => ?_⟩
    obtain ⟨C, hC0, hC⟩ := bddAbove_sampleError μ φ
    have h0 : ∀ n a, 0 ≤ μ.sampleError φ n a := fun n a => Real.iSup_nonneg fun b => abs_nonneg _
    have h1 : ∀ (n : ℕ) (a : Fin n → x → U) (b : Fin e → U),
        |(n : ℝ)⁻¹ * ∑ i, φ.realize (Sum.elim (a i) b) - μ.eval φ b| ≤
          μ.sampleError φ n a := fun n a b =>
      le_ciSup (f := fun b => |(n : ℝ)⁻¹ * ∑ i, φ.realize (Sum.elim (a i) b) - μ.eval φ b|)
        ⟨C, by rintro _ ⟨b, rfl⟩; exact hC n a b⟩ b
    have h2 : ∀ n a, |μ.sampleError φ n a| ≤ C := fun n a => by
      rw [abs_of_nonneg (h0 n a)]
      exact ciSup_le (hC n a)
    -- the expected error and the bound for the errors
    let t : ℕ → ℝ := fun n => m.pow n (μ.sampleError φ n)
    have ht : Tendsto t atTop (𝓝 0) := (h e φ).congr fun n =>
      morleyPow_eq_pow hm' hμ (isPredicate_sampleError hμ φ n)
    have ht0 : ∀ n, 0 ≤ t n := fun n => (m.pow n).nonneg (h0 n) (h2 n)
    let δ : ℕ → ℝ := fun n => √(t n) + 1 / ((n : ℝ) + 1)
    have hδ : ∀ n, 0 < δ n := fun n => add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
    have hδt : Tendsto δ atTop (𝓝 0) := by
      have h3 := (Real.continuous_sqrt.tendsto 0).comp ht
      rw [Real.sqrt_zero] at h3
      have h4 := h3.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [add_zero] at h4
    choose ψ hψ using fun n => exists_formula_sampleError hμ φ n (pow_pos (hδ n) 2)
    let θ : ∀ n, Formula L ((Fin n × x) ⊕ M) := fun n =>
      .conn (ι := Unit) ⟨fun s => max 0 (1 - |s ()| / δ n), by fun_prop⟩ fun _ => ψ n
    have hθ : ∀ n (a : (Fin n × x) ⊕ M → U),
        (θ n).realize a = max 0 (1 - |(ψ n).realize a| / δ n) := fun n a => rfl
    have hθ01 : ∀ n (a : (Fin n × x) ⊕ M → U), (θ n).realize a ∈ Icc (0 : ℝ) 1 := by
      intro n a
      rw [hθ]
      have : 0 ≤ |(ψ n).realize a| / δ n := div_nonneg (abs_nonneg _) (hδ n).le
      exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
    refine ⟨θ, hθ01, ?_, fun ε hε => ?_⟩
    · have h3 : ∀ n, 1 - √(t n) - δ n ≤ m.pow n fun a =>
          (θ n).realize (Sum.elim (fun z => a z.1 z.2) (↑)) := by
        intro n
        have h4 : ∀ a : Fin n → x → U, 1 + -1 * (δ n + (δ n)⁻¹ * μ.sampleError φ n a) ≤
            (θ n).realize (Sum.elim (fun z => a z.1 z.2) (↑)) := by
          intro a
          rw [hθ]
          refine le_trans ?_ (le_max_right _ _)
          have h5 := abs_le.1 (hψ n a)
          have h6 : |(ψ n).realize (Sum.elim (fun z => a z.1 z.2) (↑))| ≤
              μ.sampleError φ n a + δ n ^ 2 := abs_le.2 ⟨by linarith [h0 n a], by linarith⟩
          have h7 : |(ψ n).realize (Sum.elim (fun z => a z.1 z.2) (↑))| / δ n ≤
              δ n + (δ n)⁻¹ * μ.sampleError φ n a := by
            rw [div_le_iff₀ (hδ n), add_mul, mul_right_comm, inv_mul_cancel₀ (hδ n).ne', one_mul]
            linarith
          linarith
        have h5 := (m.pow n).mono (C := 1 + (δ n + (δ n)⁻¹ * C)) (D := 1) (fun a => ?_)
          (fun a => ?_) h4
        · rw [Mean.map_fun_add, Mean.map_const, Mean.map_const_mul, Mean.map_fun_add,
            Mean.map_const, Mean.map_const_mul] at h5
          refine le_trans ?_ h5
          have h6 : (δ n)⁻¹ * t n ≤ √(t n) := by
            rw [inv_mul_le_iff₀ (hδ n)]
            nth_rw 1 [← Real.mul_self_sqrt (ht0 n)]
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            exact le_add_of_nonneg_right (by positivity)
          change _ ≤ 1 + -1 * (δ n + (δ n)⁻¹ * t n)
          linarith
        · refine (abs_add_le _ _).trans (add_le_add (abs_one).le ?_)
          rw [neg_one_mul, abs_neg]
          refine (abs_add_le _ _).trans (add_le_add (abs_of_pos (hδ n)).le ?_)
          rw [abs_mul, abs_of_pos (inv_pos.2 (hδ n))]
          exact mul_le_mul_of_nonneg_left (h2 n a) (inv_pos.2 (hδ n)).le
        · rw [abs_of_nonneg (hθ01 n _).1]
          exact (hθ01 n _).2
      have h4 : Tendsto (fun n => 1 - √(t n) - δ n) atTop (𝓝 1) := by
        have h5 := (Real.continuous_sqrt.tendsto 0).comp ht
        rw [Real.sqrt_zero] at h5
        simpa using (h5.const_sub 1).sub hδt
      simp only [fun n => morleyPow_eq_pow hm' hμ (isPredicate_formula (θ n))]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h4 tendsto_const_nhds h3 fun n => ?_
      exact (abs_le.1 ((m.pow n).abs_map_le (C := 1) fun a => by
        rw [abs_of_nonneg (hθ01 n _).1]
        exact (hθ01 n _).2)).2
    · have h3 : Tendsto (fun n => δ n + δ n ^ 2) atTop (𝓝 0) := by
        simpa using hδt.add (hδt.pow 2)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h3.eventually_le_const hε)
      refine ⟨N, fun n hn a ha b => (h1 n a b).trans (le_trans ?_ (hN n hn))⟩
      rw [hθ, lt_max_iff, or_iff_right (lt_irrefl _), sub_pos, div_lt_one (hδ n)] at ha
      have h4 := abs_le.1 (hψ n a)
      linarith [(abs_lt.1 ha).2]
  · rintro ⟨hμ, h⟩
    refine ⟨hμ, fun e φ => ?_⟩
    obtain ⟨θ, hθ01, hθ, hN⟩ := h e φ
    obtain ⟨C, hC0, hC⟩ := bddAbove_sampleError μ φ
    simp only [fun n => morleyPow_eq_pow hm' hμ (isPredicate_formula (θ n))] at hθ
    simp only [fun n => morleyPow_eq_pow hm' hμ (isPredicate_sampleError hμ φ n)]
    have h0 : ∀ n a, 0 ≤ μ.sampleError φ n a := fun n a => Real.iSup_nonneg fun b => abs_nonneg _
    have h2 : ∀ n a, |μ.sampleError φ n a| ≤ C := fun n a => by
      rw [abs_of_nonneg (h0 n a)]
      exact ciSup_le (hC n a)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hN (ε / 2) (half_pos hε)
    have h3 : Tendsto (fun n => C * (1 - m.pow n fun a =>
        (θ n).realize (Sum.elim (fun z => a z.1 z.2) (↑)))) atTop (𝓝 0) := by
      simpa using (hθ.const_sub 1).const_mul C
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (h3.eventually_lt_const (half_pos hε))
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h4 := hN₂ n ((le_max_right _ _).trans hn)
    have h5 : ∀ a : Fin n → x → U, μ.sampleError φ n a ≤
        ε / 2 + C * (1 + -1 * (θ n).realize (Sum.elim (fun z => a z.1 z.2) (↑))) := by
      intro a
      have h6 := hθ01 n (Sum.elim (fun z => a z.1 z.2) (↑))
      rcases h6.1.eq_or_lt with h7 | h7
      · rw [← h7]
        linarith [(abs_le.1 (h2 n a)).2]
      · have h8 : μ.sampleError φ n a ≤ ε / 2 := ciSup_le (hN₁ n ((le_max_left _ _).trans hn) a h7)
        have h9 := mul_nonneg hC0 (sub_nonneg.2 h6.2)
        linarith
    have h6 := (m.pow n).mono (h2 n) (D := ε / 2 + C) (fun a => ?_) h5
    · rw [Mean.map_fun_add, Mean.map_const, Mean.map_const_mul, Mean.map_fun_add, Mean.map_const,
        Mean.map_const_mul] at h6
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ((m.pow n).nonneg (h0 n) (h2 n))]
      linarith
    · have h6 := hθ01 n (Sum.elim (fun z => a z.1 z.2) (↑))
      have h7 := mul_nonneg hC0 (sub_nonneg.2 h6.2)
      have h8 := mul_nonneg hC0 h6.1
      rw [abs_of_nonneg (by linarith)]
      linarith

end P0140
