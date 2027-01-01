module

public import Formalized.Common.FiniteMarkov

/-!
# Three inequalities for the entropy of a random variable with few values given another one

In the setting of `Formalized.Common.FiniteEntropy`:

* `FiniteEntropy.condEntropy_le_of_card_le`: if outside an event `B` the random variable `J` has
  at most `K` values for each value of `X`, and `J` has at most `V` values in all, then
  `H(J | X) ≤ log K + log 2 + P(B) * log V`.
* `FiniteEntropy.entropy_le_of_mi_le`: if `I(J; Y) ≤ lam * I(J; X) + (1 + C) * I(J; Y | X)`, then
  `(1 - lam) * H(J) ≤ H(J | Y) + (1 + C) * H(J | X)`.
* `FiniteEntropy.sum_mul_log_le_entropy`: the probability that the value of `J` has probability
  smaller than `t` is at most `H(J) / log (1 / t)`.
-/

@[expose] public section

open Finset

namespace FiniteEntropy

variable {Ω α β κ : Type*} [Fintype Ω] {p : Ω → ℝ}

/-- **Few values outside a small event.** -/
theorem condEntropy_le_of_card_le [DecidableEq κ] (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (J : Ω → κ) (X : Ω → α) (B : Ω → Prop) [DecidablePred B] (good : α → Finset κ)
    (all : Finset κ) {K V : ℕ} (hK : 1 ≤ K) (hV : 1 ≤ V) (hgood : ∀ x, (good x).card ≤ K)
    (hall : all.card ≤ V) (hJ : ∀ ω, 0 < p ω → ¬ B ω → J ω ∈ good (X ω))
    (hJall : ∀ ω, 0 < p ω → J ω ∈ all) :
    condEntropy p J X ≤ Real.log K + Real.log 2 +
      (∑ ω, if B ω then p ω else 0) * Real.log V := by
  have h1 := condEntropy_le_condEntropy_pair_add hp hp1 J X fun ω => decide (B ω)
  have h2 : entropy p (fun ω => decide (B ω)) ≤ Real.log 2 := by
    have := entropy_le_log_card hp hp1 (X := fun ω => decide (B ω))
      (s := (Finset.univ : Finset Bool)) fun ω _ => Finset.mem_univ _
    simpa using this
  have h3 := condEntropy_le_sum_log (X := J) (J := fun ω => (X ω, decide (B ω))) hp
    (fun z : α × Bool => if z.2 then all else good z.1) (fun ω hω => by
      by_cases hB : B ω
      · simpa [hB] using hJall ω hω
      · simpa [hB] using hJ ω hω hB)
  have h4 : ∑ ω, p ω * Real.log ((if decide (B ω) = true then all else good (X ω)).card : ℝ) ≤
      Real.log K + (∑ ω, if B ω then p ω else 0) * Real.log V := by
    have hK0 : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
    have hV0 : 0 ≤ Real.log V := Real.log_nonneg (by exact_mod_cast hV)
    have hle : ∀ (s : Finset κ) (n : ℕ), 1 ≤ n → s.card ≤ n →
        Real.log (s.card : ℝ) ≤ Real.log n := by
      intro s n hn hs
      rcases Nat.eq_zero_or_pos s.card with h0 | hpos
      · rw [h0]
        simpa using Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hs)
    calc ∑ ω, p ω * Real.log ((if decide (B ω) = true then all else good (X ω)).card : ℝ)
        ≤ ∑ ω, (p ω * Real.log K + (if B ω then p ω else 0) * Real.log V) := by
          refine sum_le_sum fun ω _ => ?_
          by_cases hB : B ω
          · simp only [hB, decide_true, ite_true]
            have := mul_le_mul_of_nonneg_left (hle all V hV hall) (hp ω)
            have := mul_nonneg (hp ω) hK0
            linarith
          · simp only [hB, decide_false, ite_false, zero_mul, add_zero, Bool.false_eq_true]
            exact mul_le_mul_of_nonneg_left (hle _ K hK (hgood _)) (hp ω)
      _ = Real.log K + (∑ ω, if B ω then p ω else 0) * Real.log V := by
          rw [sum_add_distrib, ← sum_mul, ← sum_mul, hp1, one_mul]
  linarith

/-- If `I(J; Y) ≤ lam * I(J; X) + (1 + C) * I(J; Y | X)`, then
`(1 - lam) * H(J) ≤ H(J | Y) + (1 + C) * H(J | X)`. -/
theorem entropy_le_of_mi_le (hp : ∀ ω, 0 ≤ p ω) {lam C : ℝ} (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (J : Ω → κ) (X : Ω → α) (Y : Ω → β)
    (h : mi p J Y ≤ lam * mi p J X + (1 + C) * cmi p J Y X) :
    (1 - lam) * entropy p J ≤ condEntropy p J Y + (1 + C) * condEntropy p J X := by
  have h1 := mi_le_entropy hp J X
  have h2 : cmi p J Y X ≤ condEntropy p J X := by
    have := condEntropy_nonneg hp J fun ω => (Y ω, X ω)
    have e1 : entropy p (fun ω => (J ω, Y ω, X ω)) = entropy p fun ω => (Y ω, X ω, J ω) :=
      entropy_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
    have e2 : entropy p (fun ω => (J ω, X ω)) = entropy p fun ω => (X ω, J ω) :=
      entropy_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
    simp only [cmi, condEntropy] at this ⊢
    linarith
  have e3 : entropy p (fun ω => (J ω, Y ω)) = entropy p fun ω => (Y ω, J ω) :=
    entropy_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  have h3 := mul_le_mul_of_nonneg_left h1 hlam
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + C)
  simp only [mi, cmi, condEntropy] at h h1 h2 h3 h4 ⊢
  linarith

/-- **The value of `J` has a probability that is not small, with large probability.** -/
theorem sum_mul_log_le_entropy (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (J : Ω → κ) (t : ℝ) :
    (∑ ω, if pmf p J (J ω) < t then p ω else 0) * Real.log (1 / t) ≤ entropy p J := by
  rw [sum_mul]
  refine sum_le_sum fun ω _ => ?_
  have hle : pmf p J (J ω) ≤ 1 := (pmf_le_sum hp J _).trans_eq hp1
  by_cases hω : p ω = 0
  · simp [hω]
  have hpos : 0 < pmf p J (J ω) := pmf_pos hp J (lt_of_le_of_ne (hp ω) (Ne.symm hω))
  by_cases hlt : pmf p J (J ω) < t
  · simp only [hlt, ite_true]
    refine mul_le_mul_of_nonneg_left ?_ (hp ω)
    rw [one_div, Real.log_inv]
    exact neg_le_neg (Real.log_le_log hpos hlt.le)
  · simp only [hlt, ite_false, zero_mul]
    exact mul_nonneg (hp ω) (neg_nonneg.2 (Real.log_nonpos hpos.le hle))

end FiniteEntropy
