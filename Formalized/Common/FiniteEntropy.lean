module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# Entropy of random variables on a finite probability space

A finite probability space is a finite type `Ω` with a function `p : Ω → ℝ` whose values are not
negative and have the sum `1`. A random variable is a function `X : Ω → α` into any type. This file
contains the entropy of Shannon and its first properties, with elementary proofs by finite sums.

* `FiniteEntropy.pmf p X x`: the probability of `X = x`.
* `FiniteEntropy.entropy p X`: the entropy `H(X)`, with natural logarithms. It is defined as the
  mean value of `-log (pmf p X (X ω))`; `FiniteEntropy.entropy_eq_sum_negMulLog` is the usual
  formula `∑ x, -P(x) log P(x)`.
* `FiniteEntropy.entropy_congr`: the entropy depends only on the partition of `Ω` that is given
  by `X`.
* `FiniteEntropy.entropy_comp_le`: `H(f(X)) ≤ H(X)`.
* `FiniteEntropy.entropy_add_entropy_le`: `H(X, Y, Z) + H(Z) ≤ H(X, Z) + H(Y, Z)`. This says that
  the conditional mutual information `I(X; Y | Z)` is not negative.
-/

@[expose] public section

open Finset

namespace FiniteEntropy

variable {Ω α β γ κ : Type*} [Fintype Ω]

open Classical in
/-- The probability of the event `X = x`. -/
noncomputable def pmf (p : Ω → ℝ) (X : Ω → α) (x : α) : ℝ := ∑ ω with X ω = x, p ω

/-- The entropy of the random variable `X`. -/
noncomputable def entropy (p : Ω → ℝ) (X : Ω → α) : ℝ := ∑ ω, p ω * -Real.log (pmf p X (X ω))

variable {p : Ω → ℝ} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}

theorem pmf_nonneg (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (x : α) : 0 ≤ pmf p X x :=
  sum_nonneg fun ω _ => hp ω

theorem le_pmf (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (ω : Ω) : p ω ≤ pmf p X (X ω) := by
  classical
  exact single_le_sum (f := p) (fun ω' _ => hp ω') (mem_filter.2 ⟨mem_univ ω, rfl⟩)

theorem pmf_pos (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) {ω : Ω} (hω : 0 < p ω) : 0 < pmf p X (X ω) :=
  hω.trans_le (le_pmf hp X ω)

theorem pmf_le_sum (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (x : α) : pmf p X x ≤ ∑ ω, p ω := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hp ω

/-- The probability of `X = x` is at most the probability of `f(X) = f(x)`. -/
theorem pmf_le_pmf_comp (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (f : α → β) (x : α) :
    pmf p X x ≤ pmf p (f ∘ X) (f x) := by
  classical
  refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hp ω
  rw [mem_filter] at hω ⊢
  exact ⟨hω.1, congrArg f hω.2⟩

/-- If `X` and `X'` give the same partition of `Ω`, then they have the same probabilities. -/
theorem pmf_congr {X' : Ω → β} (h : ∀ ω ω', X ω = X ω' ↔ X' ω = X' ω') (ω : Ω) :
    pmf p X (X ω) = pmf p X' (X' ω) := by
  classical
  refine sum_congr (Finset.ext fun ω' => ?_) fun _ _ => rfl
  rw [mem_filter, mem_filter, h ω' ω]

/-- The entropy depends only on the partition of `Ω` that is given by the random variable. -/
theorem entropy_congr {X' : Ω → β} (h : ∀ ω ω', X ω = X ω' ↔ X' ω = X' ω') :
    entropy p X = entropy p X' :=
  sum_congr rfl fun ω _ => by rw [pmf_congr h ω]

/-- A mean value of a function of `X` is a sum over the values of `X`. -/
theorem sum_mul_comp [DecidableEq α] (p : Ω → ℝ) (X : Ω → α) (g : α → ℝ) :
    ∑ ω, p ω * g (X ω) = ∑ x ∈ univ.image X, pmf p X x * g x := by
  rw [← sum_fiberwise_of_maps_to (g := X) (t := univ.image X) fun ω _ => mem_image_of_mem X
    (mem_univ ω)]
  refine sum_congr rfl fun x _ => ?_
  rw [pmf, sum_mul]
  refine sum_congr (by ext ω; simp only [mem_filter]) fun ω hω => ?_
  have hx : X ω = x := by simpa using hω
  rw [hx]

theorem sum_pmf_image [DecidableEq α] (p : Ω → ℝ) (X : Ω → α) :
    ∑ x ∈ univ.image X, pmf p X x = ∑ ω, p ω := by
  have := sum_mul_comp p X fun _ => 1
  simpa using this.symm

/-- The usual formula for the entropy. -/
theorem entropy_eq_sum_negMulLog [DecidableEq α] (p : Ω → ℝ) (X : Ω → α) :
    entropy p X = ∑ x ∈ univ.image X, Real.negMulLog (pmf p X x) := by
  rw [entropy, sum_mul_comp p X fun x => -Real.log (pmf p X x)]
  exact sum_congr rfl fun x _ => by rw [Real.negMulLog]; ring

theorem entropy_nonneg (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (X : Ω → α) :
    0 ≤ entropy p X := by
  refine sum_nonneg fun ω _ => mul_nonneg (hp ω) ?_
  rw [neg_nonneg]
  exact Real.log_nonpos (pmf_nonneg hp X _) (hp1 ▸ pmf_le_sum hp X _)

/-- `H(f(X)) ≤ H(X)`. -/
theorem entropy_comp_le (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (f : α → β) :
    entropy p (f ∘ X) ≤ entropy p X := by
  refine sum_le_sum fun ω _ => ?_
  rcases (hp ω).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left (neg_le_neg ?_) h.le
    exact Real.log_le_log (pmf_pos hp X h) (pmf_le_pmf_comp hp X f (X ω))

/-- **The inequality of Gibbs**, in a form for two positive functions on `Ω`. -/
theorem sum_mul_log_div_nonneg (hp : ∀ ω, 0 ≤ p ω) {a b : Ω → ℝ} (ha : ∀ ω, 0 < p ω → 0 < a ω)
    (hb : ∀ ω, 0 < p ω → 0 < b ω) (h : ∑ ω, p ω * (b ω / a ω) ≤ ∑ ω, p ω) :
    0 ≤ ∑ ω, p ω * Real.log (a ω / b ω) := by
  have h1 : ∑ ω, p ω * (1 - b ω / a ω) ≤ ∑ ω, p ω * Real.log (a ω / b ω) := by
    refine sum_le_sum fun ω _ => ?_
    rcases (hp ω).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ h0.le
      have := Real.log_le_sub_one_of_pos (div_pos (hb ω h0) (ha ω h0))
      rw [Real.log_div (hb ω h0).ne' (ha ω h0).ne'] at this
      rw [Real.log_div (ha ω h0).ne' (hb ω h0).ne']
      linarith
  have h2 : ∑ ω, p ω * (1 - b ω / a ω) = ∑ ω, p ω - ∑ ω, p ω * (b ω / a ω) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  linarith

/-- **Subadditivity**: `H(X, Y) ≤ H(X) + H(Y)`. -/
theorem entropy_pair_le (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (X : Ω → α) (Y : Ω → β) :
    entropy p (fun ω => (X ω, Y ω)) ≤ entropy p X + entropy p Y := by
  classical
  have key : ∑ ω, p ω * (pmf p X (X ω) * pmf p Y (Y ω) / pmf p (fun ω => (X ω, Y ω)) (X ω, Y ω)) ≤
      ∑ ω, p ω := by
    rw [sum_mul_comp p (fun ω => (X ω, Y ω))
      fun w => pmf p X w.1 * pmf p Y w.2 / pmf p (fun ω => (X ω, Y ω)) w]
    calc ∑ w ∈ univ.image fun ω => (X ω, Y ω), pmf p (fun ω => (X ω, Y ω)) w *
          (pmf p X w.1 * pmf p Y w.2 / pmf p (fun ω => (X ω, Y ω)) w)
        ≤ ∑ w ∈ univ.image fun ω => (X ω, Y ω), pmf p X w.1 * pmf p Y w.2 := by
          refine sum_le_sum fun w _ => ?_
          have h0 := mul_nonneg (pmf_nonneg hp X w.1) (pmf_nonneg hp Y w.2)
          rcases (pmf_nonneg hp (fun ω => (X ω, Y ω)) w).eq_or_lt with h | h
          · rw [← h, zero_mul]
            exact h0
          · rw [mul_div_cancel₀ _ h.ne']
      _ ≤ ∑ w ∈ univ.image X ×ˢ univ.image Y, pmf p X w.1 * pmf p Y w.2 := by
          refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ =>
            mul_nonneg (pmf_nonneg hp X w.1) (pmf_nonneg hp Y w.2)
          obtain ⟨ω, -, rfl⟩ := mem_image.1 hw
          exact mem_product.2 ⟨mem_image_of_mem X (mem_univ ω), mem_image_of_mem Y (mem_univ ω)⟩
      _ = (∑ x ∈ univ.image X, pmf p X x) * ∑ y ∈ univ.image Y, pmf p Y y := by
          rw [sum_product, sum_mul_sum]
      _ = ∑ ω, p ω := by rw [sum_pmf_image, sum_pmf_image, hp1, mul_one]
  have h := sum_mul_log_div_nonneg hp (a := fun ω => pmf p (fun ω => (X ω, Y ω)) (X ω, Y ω))
    (b := fun ω => pmf p X (X ω) * pmf p Y (Y ω))
    (fun ω hω => pmf_pos hp (fun ω => (X ω, Y ω)) hω)
    (fun ω hω => mul_pos (pmf_pos hp X hω) (pmf_pos hp Y hω)) key
  have heq : ∑ ω, p ω * Real.log (pmf p (fun ω => (X ω, Y ω)) (X ω, Y ω) /
      (pmf p X (X ω) * pmf p Y (Y ω))) =
      entropy p X + entropy p Y - entropy p fun ω => (X ω, Y ω) := by
    simp only [entropy]
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hp ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_div (pmf_pos hp (fun ω => (X ω, Y ω)) h0).ne'
        (mul_pos (pmf_pos hp X h0) (pmf_pos hp Y h0)).ne',
        Real.log_mul (pmf_pos hp X h0).ne' (pmf_pos hp Y h0).ne']
      ring
  linarith

/-! ### Conditional distributions and conditional entropy -/

open Classical in
/-- The conditional distribution given the event `J = z`. -/
noncomputable def cond (p : Ω → ℝ) (J : Ω → κ) (z : κ) : Ω → ℝ :=
  fun ω => if J ω = z then p ω / pmf p J z else 0

/-- The conditional entropy `H(X | J) = H(X, J) - H(J)`. -/
noncomputable def condEntropy (p : Ω → ℝ) (X : Ω → α) (J : Ω → κ) : ℝ :=
  entropy p (fun ω => (X ω, J ω)) - entropy p J

variable {J : Ω → κ}

theorem cond_nonneg (hp : ∀ ω, 0 ≤ p ω) (J : Ω → κ) (z : κ) (ω : Ω) : 0 ≤ cond p J z ω := by
  classical
  rw [cond]
  split_ifs
  · exact div_nonneg (hp ω) (pmf_nonneg hp J z)
  · exact le_rfl

theorem sum_cond {z : κ} (hz : pmf p J z ≠ 0) : ∑ ω, cond p J z ω = 1 := by
  classical
  simp only [cond]
  rw [← sum_filter, ← sum_div]
  exact div_self hz

/-- The product of the probability of `J = z` and the conditional distribution. -/
theorem pmf_mul_cond (hp : ∀ ω, 0 ≤ p ω) (J : Ω → κ) (z : κ) (ω : Ω) [Decidable (J ω = z)] :
    pmf p J z * cond p J z ω = if J ω = z then p ω else 0 := by
  classical
  rw [cond]
  by_cases h : J ω = z
  · simp only [h, ↓reduceIte]
    rcases (pmf_nonneg hp J z).eq_or_lt with h0 | h0
    · have : p ω = 0 := le_antisymm (by rw [h0, ← h]; exact le_pmf hp J ω) (hp ω)
      rw [← h0, zero_mul, this]
    · rw [mul_div_cancel₀ _ h0.ne']
  · simp [h]

theorem pmf_cond (p : Ω → ℝ) (X : Ω → α) (J : Ω → κ) (x : α) (z : κ) :
    pmf (cond p J z) X x = pmf p (fun ω => (X ω, J ω)) (x, z) / pmf p J z := by
  classical
  simp only [pmf, cond]
  rw [sum_div, ← sum_filter, filter_filter]
  refine sum_congr (Finset.ext fun ω => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]

/-- **The conditional entropy is a mean value** of entropies for the conditional distributions. -/
theorem sum_pmf_mul_entropy_cond [DecidableEq κ] (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (J : Ω → κ) :
    ∑ z ∈ univ.image J, pmf p J z * entropy (cond p J z) X = condEntropy p X J := by
  classical
  have h1 : ∀ z, pmf p J z * entropy (cond p J z) X = ∑ ω, (if J ω = z then p ω else 0) *
      -Real.log (pmf p (fun ω => (X ω, J ω)) (X ω, z) / pmf p J z) := by
    intro z
    rw [entropy, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [← mul_assoc, pmf_mul_cond hp, pmf_cond]
  simp only [h1]
  rw [sum_comm]
  simp only [condEntropy, entropy]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single_of_mem (J ω) (mem_image_of_mem J (mem_univ ω))
    fun z _ hz => by rw [ite_eq_right (Ne.symm hz), zero_mul]]
  rw [ite_eq_left rfl]
  rcases (hp ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [Real.log_div (pmf_pos hp (fun ω => (X ω, J ω)) h0).ne' (pmf_pos hp J h0).ne']
    ring

theorem condEntropy_nonneg (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (J : Ω → κ) :
    0 ≤ condEntropy p X J :=
  sub_nonneg.2 (entropy_comp_le hp (fun ω => (X ω, J ω)) Prod.snd)

/-- `H(X | J) ≤ H(X)`. -/
theorem condEntropy_le_entropy (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (X : Ω → α)
    (J : Ω → κ) : condEntropy p X J ≤ entropy p X := by
  have := entropy_pair_le hp hp1 X J
  rw [condEntropy]
  linarith

/-- `H(X, Y | J) ≤ H(X | J) + H(Y | J)`. -/
theorem condEntropy_pair_le (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) (J : Ω → κ) :
    condEntropy p (fun ω => (X ω, Y ω)) J ≤ condEntropy p X J + condEntropy p Y J := by
  classical
  rw [← sum_pmf_mul_entropy_cond hp, ← sum_pmf_mul_entropy_cond hp, ← sum_pmf_mul_entropy_cond hp,
    ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_add]
  rcases (pmf_nonneg hp J z).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (entropy_pair_le (cond_nonneg hp J z) (sum_cond h0.ne') X Y) h0.le

/-- **Submodularity**: `H(X, Y, Z) + H(Z) ≤ H(X, Z) + H(Y, Z)`. -/
theorem entropy_add_entropy_le (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    entropy p (fun ω => (X ω, Y ω, Z ω)) + entropy p Z ≤
      entropy p (fun ω => (X ω, Z ω)) + entropy p fun ω => (Y ω, Z ω) := by
  have h := condEntropy_pair_le hp X Y Z
  simp only [condEntropy] at h
  have h2 : entropy p (fun ω => ((X ω, Y ω), Z ω)) = entropy p fun ω => (X ω, Y ω, Z ω) :=
    entropy_congr fun ω ω' => by simp only [Prod.mk.injEq, and_assoc]
  rw [h2] at h
  linarith

/-- Conditioning on more information does not increase the entropy: `H(X | Y, Z) ≤ H(X | Z)`. -/
theorem condEntropy_pair_right_le (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropy p X (fun ω => (Y ω, Z ω)) ≤ condEntropy p X Z := by
  have h := entropy_add_entropy_le hp X Y Z
  simp only [condEntropy]
  linarith

/-! ### The entropy and the number of values -/

/-- If `X = x` has positive probability, then `X ω = x` for some `ω` of positive probability. -/
theorem exists_of_pmf_pos (hp : ∀ ω, 0 ≤ p ω) {x : α} (hx : 0 < pmf p X x) :
    ∃ ω, 0 < p ω ∧ X ω = x := by
  classical
  by_contra h
  push Not at h
  refine hx.ne' (sum_eq_zero fun ω hω => ?_)
  by_contra h0
  exact h ω ((hp ω).lt_of_ne' h0) (mem_filter.1 hω).2

/-- **The entropy is at most the logarithm of the number of values.** -/
theorem entropy_le_log_card (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {s : Finset α}
    (hs : ∀ ω, 0 < p ω → X ω ∈ s) : entropy p X ≤ Real.log s.card := by
  classical
  have hne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : ∑ ω, p ω = 0 := sum_eq_zero fun ω _ => by
      by_contra h0
      exact absurd (hs ω ((hp ω).lt_of_ne' h0)) (h ▸ notMem_empty _)
    rw [hp1] at this
    exact one_ne_zero this
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  have key : ∑ ω, p ω * ((s.card : ℝ)⁻¹ / pmf p X (X ω)) ≤ ∑ ω, p ω := by
    rw [sum_mul_comp p X fun x => (s.card : ℝ)⁻¹ / pmf p X x, hp1]
    calc ∑ x ∈ univ.image X, pmf p X x * ((s.card : ℝ)⁻¹ / pmf p X x)
        = ∑ x ∈ (univ.image X).filter (fun x => pmf p X x ≠ 0),
            pmf p X x * ((s.card : ℝ)⁻¹ / pmf p X x) := by
          rw [sum_filter]
          refine sum_congr rfl fun x _ => ?_
          by_cases h : pmf p X x = 0 <;> simp [h]
      _ = ∑ x ∈ (univ.image X).filter (fun x => pmf p X x ≠ 0), (s.card : ℝ)⁻¹ := by
          refine sum_congr rfl fun x hx => ?_
          rw [mul_div_cancel₀ _ (mem_filter.1 hx).2]
      _ ≤ ∑ x ∈ s, (s.card : ℝ)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
          obtain ⟨ω, hω, rfl⟩ := exists_of_pmf_pos hp
            ((pmf_nonneg hp X x).lt_of_ne' (mem_filter.1 hx).2)
          exact hs ω hω
      _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have h := sum_mul_log_div_nonneg hp (a := fun ω => pmf p X (X ω))
    (b := fun _ => (s.card : ℝ)⁻¹) (fun ω hω => pmf_pos hp X hω) (fun _ _ => by positivity) key
  have heq : ∑ ω, p ω * Real.log (pmf p X (X ω) / (s.card : ℝ)⁻¹) =
      Real.log s.card - entropy p X := by
    rw [entropy, ← mul_one (Real.log s.card), ← hp1, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hp ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [div_inv_eq_mul, Real.log_mul (pmf_pos hp X h0).ne' hn.ne']
      ring
  linarith

/-- `H(X | J) ≤ H(X)` and so `I(X; J) ≤ H(J)`: the mutual information is at most the entropy. -/
theorem entropy_sub_condEntropy_le (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (J : Ω → κ) :
    entropy p X - condEntropy p X J ≤ entropy p J := by
  have h := entropy_comp_le hp (fun ω => (X ω, J ω)) Prod.fst
  have h' : entropy p (Prod.fst ∘ fun ω => (X ω, J ω)) = entropy p X := rfl
  rw [condEntropy]
  linarith

/-! ### The distribution of a random variable -/

section Law

variable {Ω₀ : Type*} [Fintype Ω₀]

/-- A mean value of a function of `W` is a mean value for the distribution of `W`. -/
theorem sum_law_mul (p : Ω → ℝ) (W : Ω → Ω₀) (φ : Ω₀ → ℝ) :
    ∑ g, pmf p W g * φ g = ∑ ω, p ω * φ (W ω) := by
  classical
  rw [sum_mul_comp p W φ]
  refine (sum_subset (subset_univ _) fun g _ hg => ?_).symm
  have : pmf p W g = 0 := sum_eq_zero fun ω hω =>
    absurd (mem_image.2 ⟨ω, mem_univ ω, (mem_filter.1 hω).2⟩) hg
  rw [this, zero_mul]

theorem sum_law (p : Ω → ℝ) (W : Ω → Ω₀) : ∑ g, pmf p W g = ∑ ω, p ω := by
  have := sum_law_mul p W fun _ => 1
  simpa using this

/-- The probabilities of `f(W)` can be computed from the distribution of `W`. -/
theorem pmf_law (p : Ω → ℝ) (W : Ω → Ω₀) (f : Ω₀ → α) (a : α) :
    pmf (fun g => pmf p W g) f a = pmf p (f ∘ W) a := by
  classical
  have h := sum_law_mul p W fun g => if f g = a then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [pmf, pmf, sum_filter, sum_filter]
  exact h

/-- **The entropy of `f(W)` depends only on the distribution of `W`.** -/
theorem entropy_law (p : Ω → ℝ) (W : Ω → Ω₀) (f : Ω₀ → α) :
    entropy (fun g => pmf p W g) f = entropy p (f ∘ W) := by
  simp only [entropy, pmf_law]
  exact sum_law_mul p W fun g => -Real.log (pmf p (f ∘ W) (f g))

theorem condEntropy_law (p : Ω → ℝ) (W : Ω → Ω₀) (f : Ω₀ → α) (h : Ω₀ → κ) :
    condEntropy (fun g => pmf p W g) f h = condEntropy p (f ∘ W) (h ∘ W) := by
  rw [condEntropy, condEntropy, entropy_law, entropy_law]
  rfl

end Law

/-- A mean value is the mean value of the conditional mean values. -/
theorem sum_pmf_mul_sum_cond [DecidableEq κ] (hp : ∀ ω, 0 ≤ p ω) (J : Ω → κ) (φ : Ω → ℝ) :
    ∑ z ∈ univ.image J, pmf p J z * ∑ ω, cond p J z ω * φ ω = ∑ ω, p ω * φ ω := by
  classical
  simp only [mul_sum, ← mul_assoc, pmf_mul_cond hp]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single_of_mem (J ω) (mem_image_of_mem J (mem_univ ω))
    fun z _ hz => by rw [ite_eq_right (Ne.symm hz), zero_mul]]
  rw [ite_eq_left rfl]

theorem cond_pos_iff (hp : ∀ ω, 0 ≤ p ω) {z : κ} (hz : 0 < pmf p J z) (ω : Ω) :
    0 < cond p J z ω ↔ J ω = z ∧ 0 < p ω := by
  classical
  rw [cond]
  by_cases h : J ω = z
  · simp only [h, ↓reduceIte, true_and]
    exact ⟨fun h' => (hp ω).lt_of_ne' fun h0 => by simp [h0] at h', fun h' => div_pos h' hz⟩
  · simp [h]

/-- Under the conditional distribution given `J = z`, a function of `J` is constant. -/
theorem sum_cond_mul_comp {z : κ} (hz : pmf p J z ≠ 0) (φ : κ → ℝ) :
    ∑ ω, cond p J z ω * φ (J ω) = φ z := by
  classical
  have : ∀ ω, cond p J z ω * φ (J ω) = cond p J z ω * φ z := by
    intro ω
    by_cases h : J ω = z
    · rw [h]
    · simp [cond, h]
  simp only [this]
  rw [← sum_mul, sum_cond hz, one_mul]

/-- If `X` has at most `|t z|` values when `J = z`, then `H(X | J)` is at most the mean value of
`log |t J|`. -/
theorem condEntropy_le_sum_log (hp : ∀ ω, 0 ≤ p ω) (t : κ → Finset α)
    (ht : ∀ ω, 0 < p ω → X ω ∈ t (J ω)) :
    condEntropy p X J ≤ ∑ ω, p ω * Real.log (t (J ω)).card := by
  classical
  rw [← sum_pmf_mul_entropy_cond hp, ← sum_pmf_mul_sum_cond hp J fun ω => Real.log (t (J ω)).card]
  refine sum_le_sum fun z _ => ?_
  rcases (pmf_nonneg hp J z).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ h0.le
    rw [sum_cond_mul_comp h0.ne' fun z => Real.log (t z).card]
    refine entropy_le_log_card (cond_nonneg hp J z) (sum_cond h0.ne') fun ω hω => ?_
    obtain ⟨h1, h2⟩ := (cond_pos_iff hp h0 ω).1 hω
    exact h1 ▸ ht ω h2

end FiniteEntropy
