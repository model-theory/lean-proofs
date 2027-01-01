module

public import Formalized.Common.FiniteMarkov

/-!
# A lower bound for mutual information

In the setting of `Formalized.Common.FiniteEntropy`:

* `FiniteEntropy.condEntropy_le_sum_neg_log`: the inequality of Gibbs for the conditional entropy:
  `H(W | J) ≤ E[-log q(J, W)]` if `q(z, ·)` has a sum of at most `1` for every `z`.
* `FiniteEntropy.entropy_decide_le`: the entropy of an event of probability `g` is at most
  `g * (1 + log (1 / g))`.
* `FiniteEntropy.mi_comp_le`: `I(J; f(B)) ≤ I(J; B)`.
* `FiniteEntropy.log_inv_le_of_mi_le`: let `G` be an event of probability `g > 0`, and let `J` be
  the random variable that is a function `j₀(A)` of `A` on the event `G`, with at most `M` values,
  and has one more value outside `G`. Suppose that on `G` the random variable `w(B)` lies in a set
  `D(j₀(A))`, and that these sets have a probability of at most `τ`. If
  `I(J; B) ≤ a * H(J) + c * H(J | A)`, then
  `log (1 / τ) ≤ (a + c) * (1 + log (1 / g)) + a * log M`.
-/

@[expose] public section

open Finset

namespace FiniteEntropy

variable {Ω α β κ 𝒜 ℬ 𝒱 : Type*} [Fintype Ω] {p : Ω → ℝ}

/-- **The inequality of Gibbs for the conditional entropy.** -/
theorem condEntropy_le_sum_neg_log [DecidableEq β] (hp : ∀ ω, 0 ≤ p ω) (W : Ω → β) (J : Ω → κ)
    (q : κ → β → ℝ) (hq : ∀ z v, 0 ≤ q z v) (hq1 : ∀ z, ∑ v ∈ univ.image W, q z v ≤ 1)
    (hpos : ∀ ω, 0 < p ω → 0 < q (J ω) (W ω)) :
    condEntropy p W J ≤ ∑ ω, p ω * -Real.log (q (J ω) (W ω)) := by
  classical
  have key : ∑ ω, p ω * (q (J ω) (W ω) * pmf p J (J ω) /
      pmf p (fun ω => (W ω, J ω)) (W ω, J ω)) ≤ ∑ ω, p ω := by
    rw [sum_mul_comp p (fun ω => (W ω, J ω))
      fun x => q x.2 x.1 * pmf p J x.2 / pmf p (fun ω => (W ω, J ω)) x]
    have h1 : ∀ x ∈ univ.image fun ω => (W ω, J ω), pmf p (fun ω => (W ω, J ω)) x *
        (q x.2 x.1 * pmf p J x.2 / pmf p (fun ω => (W ω, J ω)) x) ≤ q x.2 x.1 * pmf p J x.2 := by
      intro x _
      have h0 : 0 ≤ q x.2 x.1 * pmf p J x.2 := mul_nonneg (hq _ _) (pmf_nonneg hp J _)
      by_cases hx : pmf p (fun ω => (W ω, J ω)) x = 0
      · rw [hx, zero_mul]
        exact h0
      · rw [mul_div_cancel₀ _ hx]
    refine (sum_le_sum h1).trans ?_
    have hsub : (univ.image fun ω => (W ω, J ω)) ⊆ univ.image W ×ˢ univ.image J := by
      intro x hx
      obtain ⟨ω, -, rfl⟩ := mem_image.1 hx
      exact mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
      mul_nonneg (hq _ _) (pmf_nonneg hp J _)).trans ?_
    rw [sum_product_right, ← sum_pmf_image p J]
    refine sum_le_sum fun z _ => ?_
    change ∑ x ∈ univ.image W, q z x * pmf p J z ≤ _
    rw [← sum_mul]
    exact mul_le_of_le_one_left (pmf_nonneg hp J z) (hq1 z)
  have h := sum_mul_log_div_nonneg hp (a := fun ω => pmf p (fun ω => (W ω, J ω)) (W ω, J ω))
    (b := fun ω => q (J ω) (W ω) * pmf p J (J ω))
    (fun ω hω => pmf_pos hp (fun ω => (W ω, J ω)) hω)
    (fun ω hω => mul_pos (hpos ω hω) (pmf_pos hp J hω)) key
  have h2 : ∑ ω, p ω * Real.log (pmf p (fun ω => (W ω, J ω)) (W ω, J ω) /
      (q (J ω) (W ω) * pmf p J (J ω))) =
      ∑ ω, p ω * -Real.log (q (J ω) (W ω)) - condEntropy p W J := by
    simp only [condEntropy, entropy]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hp ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_div (pmf_pos hp (fun ω => (W ω, J ω)) h0).ne'
        (mul_pos (hpos ω h0) (pmf_pos hp J h0)).ne',
        Real.log_mul (hpos ω h0).ne' (pmf_pos hp J h0).ne']
      ring
  linarith

/-- The probability of an event. -/
noncomputable def prob (p : Ω → ℝ) (G : Ω → Prop) [DecidablePred G] : ℝ :=
  ∑ ω, if G ω then p ω else 0

theorem prob_nonneg (hp : ∀ ω, 0 ≤ p ω) (G : Ω → Prop) [DecidablePred G] : 0 ≤ prob p G :=
  sum_nonneg fun ω _ => by split_ifs <;> simp [hp]

theorem prob_mono (hp : ∀ ω, 0 ≤ p ω) {G G' : Ω → Prop} [DecidablePred G] [DecidablePred G']
    (h : ∀ ω, 0 < p ω → G ω → G' ω) : prob p G ≤ prob p G' := by
  refine sum_le_sum fun ω _ => ?_
  rcases (hp ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · by_cases hG : G ω
    · simp [hG, h ω h0 hG]
    · simp only [hG, ite_false]
      split_ifs <;> simp [hp]

theorem prob_le_one (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (G : Ω → Prop) [DecidablePred G] :
    prob p G ≤ 1 := by
  rw [← hp1]
  exact sum_le_sum fun ω _ => by split_ifs <;> simp [hp]

/-- The entropy of an event of probability `g` is at most `g * (1 + log (1 / g))`. -/
theorem entropy_decide_le (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (G : Ω → Prop)
    [DecidablePred G] :
    entropy p (fun ω => decide (G ω)) ≤ prob p G * (1 + Real.log (1 / prob p G)) := by
  have hg0 := prob_nonneg hp G
  have hg1 := prob_le_one hp hp1 G
  have htrue : pmf p (fun ω => decide (G ω)) true = prob p G := by
    simp only [pmf, prob, decide_eq_true_eq]
    rw [sum_filter]
  have hfalse : pmf p (fun ω => decide (G ω)) false = 1 - prob p G := by
    simp only [pmf, prob, decide_eq_false_iff_not]
    rw [sum_filter, ← hp1, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  have hterm : ∀ ω, p ω * -Real.log (pmf p (fun ω => decide (G ω)) (decide (G ω))) =
      (if G ω then p ω else 0) * -Real.log (prob p G) +
        (p ω - if G ω then p ω else 0) * -Real.log (1 - prob p G) := by
    intro ω
    by_cases hG : G ω
    · simp [hG, htrue]
    · simp [hG, hfalse]
  simp only [entropy]
  rw [sum_congr rfl fun ω _ => hterm ω, sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib,
    hp1]
  change prob p G * -Real.log (prob p G) + (1 - prob p G) * -Real.log (1 - prob p G) ≤ _
  have h2 : (1 - prob p G) * -Real.log (1 - prob p G) ≤ prob p G := by
    rcases hg1.eq_or_lt with h1 | h1
    · rw [h1]
      simp
    · have hpos : 0 < 1 - prob p G := by linarith
      have := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
      rw [Real.log_inv] at this
      calc (1 - prob p G) * -Real.log (1 - prob p G)
          ≤ (1 - prob p G) * ((1 - prob p G)⁻¹ - 1) := mul_le_mul_of_nonneg_left this hpos.le
        _ = prob p G := by field_simp; ring
  rw [one_div, Real.log_inv]
  linarith

/-- `I(J; f(B)) ≤ I(J; B)`. -/
theorem mi_comp_le (hp : ∀ ω, 0 ≤ p ω) (J : Ω → κ) (B : Ω → ℬ) (f : ℬ → β) :
    mi p J (fun ω => f (B ω)) ≤ mi p J B := by
  have h := entropy_add_entropy_le hp B J fun ω => f (B ω)
  have e1 : entropy p (fun ω => (B ω, J ω, f (B ω))) = entropy p fun ω => (B ω, J ω) :=
    entropy_congr fun ω ω' => by
      simp only [Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by rw [h.1]⟩⟩
  have e2 : entropy p (fun ω => (B ω, f (B ω))) = entropy p B :=
    entropy_congr fun ω ω' => by
      simp only [Prod.mk.injEq]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]⟩⟩
  have e3 : entropy p (fun ω => (J ω, f (B ω))) = entropy p fun ω => (f (B ω), J ω) :=
    entropy_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  simp only [mi, condEntropy]
  linarith

/-- **A lower bound for the mutual information from an event on which `w(B)` lies in a small set
that is determined by `A`.** -/
theorem log_inv_le_of_mi_le (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {a c : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (A : Ω → 𝒜) (B : Ω → ℬ) (w : ℬ → 𝒱) (j₀ : 𝒜 → κ) (G : Ω → Prop)
    [DecidablePred G] (D : κ → 𝒱 → Prop) [∀ z, DecidablePred (D z)] (vals : Finset κ) {M τ : ℝ}
    (hM : 1 ≤ M) (hvals : (vals.card : ℝ) ≤ M) (hτ : 0 < τ)
    (hG : ∀ ω, 0 < p ω → G ω → j₀ (A ω) ∈ vals ∧ D (j₀ (A ω)) (w (B ω)) ∧
      prob p (fun ω' => D (j₀ (A ω)) (w (B ω'))) ≤ τ)
    (hE : mi p (fun ω => if G ω then some (j₀ (A ω)) else none) B ≤
      a * entropy p (fun ω => if G ω then some (j₀ (A ω)) else none) +
      c * condEntropy p (fun ω => if G ω then some (j₀ (A ω)) else none) A)
    (hg : 0 < prob p G) :
    Real.log (1 / τ) ≤ (a + c) * (1 + Real.log (1 / prob p G)) + a * Real.log M := by
  classical
  set J : Ω → Option κ := fun ω => if G ω then some (j₀ (A ω)) else none with hJ
  set g := prob p G with hgdef
  have hbin := entropy_decide_le hp hp1 G
  -- the information is large
  have h1 : g * Real.log (1 / τ) ≤ mi p J B := by
    refine le_trans ?_ (mi_comp_le hp J B w)
    let q : Option κ → 𝒱 → ℝ := fun z v => match z with
      | none => pmf p (fun ω => w (B ω)) v
      | some z => if D z v ∧ prob p (fun ω' => D z (w (B ω'))) ≤ τ then
          pmf p (fun ω => w (B ω)) v / τ else 0
    have hq : ∀ z v, 0 ≤ q z v := by
      intro z v
      rcases z with _ | z
      · exact pmf_nonneg hp _ _
      · change 0 ≤ ite _ _ _
        split_ifs
        · exact div_nonneg (pmf_nonneg hp _ _) hτ.le
        · exact le_rfl
    have hq1 : ∀ z, ∑ v ∈ univ.image fun ω => w (B ω), q z v ≤ 1 := by
      intro z
      rcases z with _ | z
      · change ∑ v ∈ univ.image fun ω => w (B ω), pmf p (fun ω => w (B ω)) v ≤ 1
        rw [sum_pmf_image, hp1]
      · change ∑ v ∈ univ.image fun ω => w (B ω), ite _ _ _ ≤ 1
        by_cases hz : prob p (fun ω' => D z (w (B ω'))) ≤ τ
        · have e : ∀ v, (if D z v ∧ prob p (fun ω' => D z (w (B ω'))) ≤ τ then
              pmf p (fun ω => w (B ω)) v / τ else 0) =
              pmf p (fun ω => w (B ω)) v * ((if D z v then 1 else 0) / τ) := by
            intro v
            by_cases hD : D z v
            · simp [hD, hz, div_eq_mul_inv]
            · simp [hD]
          rw [sum_congr rfl fun v _ => e v,
            ← sum_mul_comp p (fun ω => w (B ω)) fun v => (if D z v then 1 else 0) / τ]
          have e2 : ∑ ω, p ω * ((if D z (w (B ω)) then 1 else 0) / τ) =
              prob p (fun ω' => D z (w (B ω'))) / τ := by
            rw [prob, sum_div]
            refine sum_congr rfl fun ω _ => ?_
            split_ifs <;> simp [div_eq_mul_inv]
          rw [e2]
          exact (div_le_one hτ).2 hz
        · have : ∀ v, ¬ (D z v ∧ prob p (fun ω' => D z (w (B ω'))) ≤ τ) := fun v h => hz h.2
          simp [this]
    have hqJ : ∀ ω, 0 < p ω → q (J ω) (w (B ω)) =
        if G ω then pmf p (fun ω => w (B ω)) (w (B ω)) / τ
        else pmf p (fun ω => w (B ω)) (w (B ω)) := by
      intro ω hω
      by_cases hGω : G ω
      · obtain ⟨-, hD, hτ'⟩ := hG ω hω hGω
        simp only [hJ, hGω, ite_true]
        change ite _ _ _ = _
        rw [ite_eq_left ⟨hD, hτ'⟩]
      · simp only [hJ, hGω, ite_false]
        rfl
    have hpos : ∀ ω, 0 < p ω → 0 < q (J ω) (w (B ω)) := by
      intro ω hω
      rw [hqJ ω hω]
      have := pmf_pos hp (fun ω => w (B ω)) hω
      split_ifs
      · exact div_pos this hτ
      · exact this
    have h := condEntropy_le_sum_neg_log hp (fun ω => w (B ω)) J q hq hq1 hpos
    have h2 : ∑ ω, p ω * -Real.log (q (J ω) (w (B ω))) =
        entropy p (fun ω => w (B ω)) - g * Real.log (1 / τ) := by
      rw [hgdef, prob, sum_mul, entropy, ← sum_sub_distrib]
      refine sum_congr rfl fun ω _ => ?_
      rcases (hp ω).eq_or_lt with h0 | h0
      · simp [← h0]
      · rw [hqJ ω h0]
        by_cases hGω : G ω
        · simp only [hGω, ite_true]
          rw [Real.log_div (pmf_pos hp (fun ω => w (B ω)) h0).ne' hτ.ne', one_div, Real.log_inv]
          ring
        · simp [hGω]
    rw [mi]
    linarith
  -- the entropy is small
  have hM0 : 0 ≤ Real.log M := Real.log_nonneg hM
  have h2 : entropy p J ≤ g * Real.log M + g * (1 + Real.log (1 / g)) := by
    have e1 : entropy p J ≤ entropy p fun ω => (J ω, decide (G ω)) :=
      entropy_comp_le hp (fun ω => (J ω, decide (G ω))) Prod.fst
    have e2 := condEntropy_le_sum_log (X := J) (J := fun ω => decide (G ω)) hp
      (fun b : Bool => if b then vals.image some else {none}) (fun ω hω => by
        by_cases hGω : G ω
        · simp only [hGω, decide_true, ite_true, hJ]
          exact mem_image_of_mem _ (hG ω hω hGω).1
        · simp [hGω, hJ])
    have e3 : ∑ ω, p ω * Real.log ((if decide (G ω) = true then vals.image some
        else ({none} : Finset (Option κ))).card : ℝ) ≤ g * Real.log M := by
      rw [hgdef, prob, sum_mul]
      refine sum_le_sum fun ω _ => ?_
      by_cases hGω : G ω
      · simp only [hGω, decide_true, ite_true]
        refine mul_le_mul_of_nonneg_left ?_ (hp ω)
        rw [card_image_of_injective _ (Option.some_injective κ)]
        rcases Nat.eq_zero_or_pos vals.card with h0 | h0
        · rw [h0]
          simpa using hM0
        · exact Real.log_le_log (by exact_mod_cast h0) hvals
      · simp [hGω]
    rw [condEntropy] at e2
    linarith
  have h3 : condEntropy p J A ≤ g * (1 + Real.log (1 / g)) := by
    have e1 := condEntropy_le_condEntropy_pair_add hp hp1 J A fun ω => decide (G ω)
    have e2 := condEntropy_le_sum_log (X := J) (J := fun ω => (A ω, decide (G ω))) hp
      (fun z : 𝒜 × Bool => {if z.2 then some (j₀ z.1) else none}) (fun ω _ => by
        by_cases hGω : G ω <;> simp [hGω, hJ])
    simp only [card_singleton, Nat.cast_one, Real.log_one, mul_zero, sum_const_zero] at e2
    linarith
  -- the conclusion
  have h4 := mul_le_mul_of_nonneg_left h2 ha
  have h5 := mul_le_mul_of_nonneg_left h3 hc
  have h6 : g * Real.log (1 / τ) ≤
      g * ((a + c) * (1 + Real.log (1 / g)) + a * Real.log M) := by
    calc g * Real.log (1 / τ) ≤ mi p J B := h1
      _ ≤ a * entropy p J + c * condEntropy p J A := hE
      _ ≤ a * (g * Real.log M + g * (1 + Real.log (1 / g))) +
          c * (g * (1 + Real.log (1 / g))) := add_le_add h4 h5
      _ = g * ((a + c) * (1 + Real.log (1 / g)) + a * Real.log M) := by ring
  exact le_of_mul_le_mul_left h6 hg

end FiniteEntropy
