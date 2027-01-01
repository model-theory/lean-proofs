module

public import Formalized.P0158.Chain

/-!
# An event that occurs at every step of the random walk

In the random walk of `Formalized.P0158.Chain`, let `E` be an event with probability `δ`. Then
the probability that all members of the sequence `(ω₀, …, ω_{2m+1})` belong to `E` is at least
`δ ^ (2 * (m + 1))` (`P0158.Chain.pow_le_sum_weight_allIn`).

The proof uses the conditional expectations given `X` and given `Y`. Let `v₀ = 1` and let
`v_{k+1}` be the conditional expectation of `1_E * v_k` given `X` (for even `k`) or `Y` (for odd
`k`). Then `⟨v_k, v_{k+2}⟩ = ‖v_{k+1}‖²`, so the numbers `‖v_k‖²` are logarithmically convex, and
the probability in question is `‖v_{m+1}‖²`.
-/

@[expose] public section

universe u

open Finset FiniteEntropy

namespace P0158

namespace Chain

variable {Ω : Type u} {𝒳 𝒴 σ : Type*} [Fintype Ω]

/-- All members of the sequence satisfy `E`. -/
def AllIn (E : Ω → Prop) : ∀ k, Chain Ω k → Prop
  | 0, ω => E ω
  | k + 1, c => AllIn E k c.1 ∧ E c.2

/-- The conditional expectation of `f` given the value of `L`. -/
noncomputable def condExp (P : Ω → ℝ) (L : Ω → σ) (f : Ω → ℝ) : Ω → ℝ :=
  fun ω => ∑ b, FiniteEntropy.cond P L (L ω) b * f b

/-- The scalar product of two functions with respect to the distribution `P`. -/
noncomputable def ip (P : Ω → ℝ) (f g : Ω → ℝ) : ℝ := ∑ ω, P ω * (f ω * g ω)

variable {P : Ω → ℝ} {L : Ω → σ}

theorem ip_comm (f g : Ω → ℝ) : ip P f g = ip P g f := by
  simp only [ip, mul_comm (f _)]

theorem ip_self_nonneg (hP : ∀ ω, 0 ≤ P ω) (f : Ω → ℝ) : 0 ≤ ip P f f :=
  sum_nonneg fun ω _ => mul_nonneg (hP ω) (mul_self_nonneg _)

/-- The inequality of Cauchy and Schwarz. -/
theorem ip_sq_le (hP : ∀ ω, 0 ≤ P ω) (f g : Ω → ℝ) : ip P f g ^ 2 ≤ ip P f f * ip P g g := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Ω) (fun ω => Real.sqrt (P ω) * f ω)
    fun ω => Real.sqrt (P ω) * g ω
  have e1 : ∀ ω, Real.sqrt (P ω) * f ω * (Real.sqrt (P ω) * g ω) = P ω * (f ω * g ω) := by
    intro ω
    rw [show Real.sqrt (P ω) * f ω * (Real.sqrt (P ω) * g ω) =
      Real.sqrt (P ω) * Real.sqrt (P ω) * (f ω * g ω) by ring, Real.mul_self_sqrt (hP ω)]
  have e2 : ∀ (f : Ω → ℝ) ω, (Real.sqrt (P ω) * f ω) ^ 2 = P ω * (f ω * f ω) := by
    intro f ω
    rw [show (Real.sqrt (P ω) * f ω) ^ 2 =
      Real.sqrt (P ω) * Real.sqrt (P ω) * (f ω * f ω) by ring, Real.mul_self_sqrt (hP ω)]
  simp only [e1, e2] at h
  exact h

/-- The conditional distribution as a symmetric expression. -/
theorem mul_cond_comm (ω b : Ω) :
    P ω * FiniteEntropy.cond P L (L ω) b = P b * FiniteEntropy.cond P L (L b) ω := by
  simp only [FiniteEntropy.cond]
  by_cases h : L b = L ω
  · simp only [h, ite_true]
    ring
  · simp [h, Ne.symm h]

/-- The conditional expectation is self-adjoint. -/
theorem ip_condExp (f g : Ω → ℝ) :
    ip P f (condExp P L g) = ip P (condExp P L f) g := by
  simp only [ip, condExp, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun ω _ => ?_
  have := mul_cond_comm (P := P) (L := L) ω b
  calc P ω * (f ω * (FiniteEntropy.cond P L (L ω) b * g b))
      = P ω * FiniteEntropy.cond P L (L ω) b * (f ω * g b) := by ring
    _ = P b * FiniteEntropy.cond P L (L b) ω * (f ω * g b) := by rw [this]
    _ = P b * (FiniteEntropy.cond P L (L b) ω * f ω * g b) := by ring

/-- The conditional expectation of a conditional expectation. -/
theorem condExp_condExp (f : Ω → ℝ) :
    condExp P L (condExp P L f) = condExp P L f := by
  classical
  funext ω
  simp only [condExp]
  have h1 : ∀ b, FiniteEntropy.cond P L (L ω) b *
      ∑ b', FiniteEntropy.cond P L (L b) b' * f b' =
      FiniteEntropy.cond P L (L ω) b * ∑ b', FiniteEntropy.cond P L (L ω) b' * f b' := by
    intro b
    by_cases h : L b = L ω
    · rw [h]
    · simp [FiniteEntropy.cond, h]
  rw [sum_congr rfl fun b _ => h1 b, ← sum_mul]
  by_cases h0 : pmf P L (L ω) = 0
  · have : ∀ b, FiniteEntropy.cond P L (L ω) b = 0 := by
      intro b
      simp [FiniteEntropy.cond, h0]
    simp [this]
  · rw [sum_cond h0, one_mul]

/-- The conditional expectation of `1` is `1` where the probability is not zero. -/
theorem ip_condExp_one (hP : ∀ ω, 0 ≤ P ω) (f : Ω → ℝ) :
    ip P (condExp P L fun _ => 1) f = ip P (fun _ => 1) f := by
  simp only [ip, condExp, mul_one]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hω : P ω = 0
  · simp [hω]
  · rw [sum_cond (pmf_pos hP L (lt_of_le_of_ne (hP ω) (Ne.symm hω))).ne']

variable {X : Ω → 𝒳} {Y : Ω → 𝒴} {E : Ω → Prop} [DecidablePred E]

/-- The product of `f` and the indicator function of `E`. -/
def ind (E : Ω → Prop) [DecidablePred E] (f : Ω → ℝ) : Ω → ℝ := fun ω => if E ω then f ω else 0

theorem ip_ind (f g : Ω → ℝ) : ip P (ind E f) g = ip P f (ind E g) := by
  simp only [ip, ind]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp

variable (P X Y E) in
/-- The function that is obtained from `f` by going back `k` steps of the random walk: at each
step the function is multiplied by the indicator function of `E`, and then the conditional
expectation given `X` or `Y` is taken. -/
noncomputable def walk : ℕ → (Ω → ℝ) → Ω → ℝ
  | 0, f => f
  | k + 1, f => walk k (condExp P (link X Y k) (ind E f))

/-- The mean value of `f(ω_k)` on the event that all members of the sequence belong to `E`. -/
theorem sum_allIn_mul [∀ k, DecidablePred (AllIn E k (Ω := Ω))] : ∀ (k : ℕ) (f : Ω → ℝ),
    (∑ c, if AllIn E k c then weight P X Y k c * f (last k c) else 0) =
      ip P (fun _ => 1) (ind E (walk P X Y E k f))
  | 0, f => by
    simp only [ip, walk, one_mul]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : E ω
    · rw [ite_eq_left (show AllIn E 0 ω from h)]
      simp [ind, h, weight, last]
    · rw [ite_eq_right (show ¬ AllIn E 0 ω from h)]
      simp [ind, h]
  | k + 1, f => by
    rw [walk, ← sum_allIn_mul k, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    have hiff : ∀ b : Ω, AllIn E (k + 1) ((c, b) : Chain Ω (k + 1)) ↔ AllIn E k c ∧ E b :=
      fun _ => Iff.rfl
    by_cases hc : AllIn E k c
    · rw [ite_eq_left hc]
      simp only [condExp, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : E b
      · rw [ite_eq_left ((hiff b).2 ⟨hc, hb⟩)]
        simp only [ind, hb, ite_true]
        change weight P X Y k c *
          FiniteEntropy.cond P (link X Y k) (link X Y k (last k c)) b * f b = _
        ring
      · rw [ite_eq_right fun h => hb ((hiff b).1 h).2]
        simp [ind, hb]
    · rw [ite_eq_right hc]
      exact sum_eq_zero fun b _ => ite_eq_right fun h => hc ((hiff b).1 h).1

variable (P X Y E) in
/-- The functions `v_k`: `v₀ = 1`, and `v_{k+1}` is the conditional expectation of `1_E * v_k`
given `X` (for even `k`) or `Y` (for odd `k`). -/
noncomputable def vseq : ℕ → Ω → ℝ
  | 0 => fun _ => 1
  | k + 1 => condExp P (link X Y k) (ind E (vseq k))

omit [Fintype Ω] in
theorem link_add_two (k : ℕ) : link X Y (k + 2) = link X Y k := by
  funext ω
  simp [link, Nat.even_add]

omit [Fintype Ω] in
theorem link_congr {j k : ℕ} (h : Even j ↔ Even k) : link X Y j = link X Y k := by
  funext ω
  simp [link, h]

variable (P X Y E) in
/-- The functions that are obtained from `1` by `j` steps that begin with the step number `i`
and go on with the numbers `i + 1`, `i + 2` and so on, from the outside to the inside. -/
noncomputable def useq : ℕ → ℕ → Ω → ℝ
  | _, 0 => fun _ => 1
  | i, j + 1 => condExp P (link X Y i) (ind E (useq (i + 1) j))

theorem walk_useq : ∀ k j, walk P X Y E k (useq P X Y E k j) = useq P X Y E 0 (k + j)
  | 0, j => by simp [walk]
  | k + 1, j => by
    rw [walk, show condExp P (link X Y k) (ind E (useq P X Y E (k + 1) j)) =
      useq P X Y E k (j + 1) from rfl, walk_useq k (j + 1)]
    congr 1
    omega

theorem useq_congr : ∀ (j : ℕ) {i i' : ℕ}, (Even i ↔ Even i') →
    useq P X Y E i j = useq P X Y E i' j
  | 0, _, _, _ => rfl
  | j + 1, i, i', h => by
    rw [useq, useq, link_congr h, useq_congr j (i := i + 1) (i' := i' + 1)
      (by simp [Nat.even_add_one, h])]

/-- If the steps are counted from the inside to the outside, the result is the same, as long as
the outermost step is of the same kind. -/
theorem useq_eq_vseq : ∀ j i, (Even i ↔ Odd j) → useq P X Y E i j = vseq P X Y E j
  | 0, _, _ => rfl
  | j + 1, i, h => by
    rw [useq, vseq, useq_eq_vseq j (i + 1) (by
      rw [Nat.even_add_one, h, Nat.odd_add_one, Nat.not_odd_iff_even, Nat.not_even_iff_odd]),
      link_congr (show Even i ↔ Even j by
        rw [h, Nat.odd_add_one, Nat.not_odd_iff_even])]

theorem vseq_succ (k : ℕ) :
    vseq P X Y E (k + 1) = condExp P (link X Y k) (ind E (vseq P X Y E k)) := rfl

/-- `⟨f, A f⟩ = ⟨A f, A f⟩` for a conditional expectation `A`. -/
theorem ip_self_condExp (f : Ω → ℝ) :
    ip P f (condExp P L f) = ip P (condExp P L f) (condExp P L f) := by
  rw [← ip_condExp, condExp_condExp]

/-- `⟨1_E * v_j, v_{k+1}⟩ = ⟨1_E * v_k, v_{j+1}⟩` if `j` and `k` have the same parity. -/
theorem ip_ind_vseq_succ {j k : ℕ} (h : Even j ↔ Even k) :
    ip P (ind E (vseq P X Y E j)) (vseq P X Y E (k + 1)) =
      ip P (ind E (vseq P X Y E k)) (vseq P X Y E (j + 1)) := by
  rw [vseq_succ k, ip_condExp, ← link_congr h, ← vseq_succ j, ip_comm]

/-- `⟨1_E * v_k, v_{k+1}⟩ = ‖v_{k+1}‖²`. -/
theorem ip_ind_vseq_self (k : ℕ) :
    ip P (ind E (vseq P X Y E k)) (vseq P X Y E (k + 1)) =
      ip P (vseq P X Y E (k + 1)) (vseq P X Y E (k + 1)) := by
  rw [vseq_succ k, ip_self_condExp]

/-- `⟨1_E * v₀, v_{2m+1}⟩ = ‖v_{m+1}‖²`. -/
theorem ip_ind_vseq_zero (m : ℕ) :
    ip P (ind E (vseq P X Y E 0)) (vseq P X Y E (2 * m + 1)) =
      ip P (vseq P X Y E (m + 1)) (vseq P X Y E (m + 1)) := by
  have key : ∀ j, j ≤ m → ip P (ind E (vseq P X Y E 0)) (vseq P X Y E (2 * m + 1)) =
      ip P (ind E (vseq P X Y E j)) (vseq P X Y E (2 * m - j + 1)) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [ih (by omega), ip_ind_vseq_succ (j := j) (k := 2 * m - j) (by
        rw [Nat.even_sub (by omega)]
        simp), ip_ind, ip_comm]
      have : 2 * m - j = 2 * m - (j + 1) + 1 := by omega
      rw [this]
  rw [key m le_rfl, show 2 * m - m = m by omega, ip_ind_vseq_self]

/-- `⟨v_k, v_{k+2}⟩ = ‖v_{k+1}‖²`. -/
theorem ip_vseq_add_two (hP : ∀ ω, 0 ≤ P ω) (k : ℕ) :
    ip P (vseq P X Y E k) (vseq P X Y E (k + 2)) =
      ip P (vseq P X Y E (k + 1)) (vseq P X Y E (k + 1)) := by
  rw [vseq_succ (k + 1), ip_condExp]
  have h1 : ip P (condExp P (link X Y (k + 1)) (vseq P X Y E k))
      (ind E (vseq P X Y E (k + 1))) =
      ip P (vseq P X Y E k) (ind E (vseq P X Y E (k + 1))) := by
    cases k with
    | zero => exact ip_condExp_one hP _
    | succ k =>
      rw [vseq_succ k, link_add_two, condExp_condExp]
  rw [h1, ← ip_ind, ip_ind_vseq_self]

/-- Logarithmic convexity: if `M₀ = 1` and `M_{k+1}² ≤ M_k * M_{k+2}`, then `M₁ ^ k ≤ M_k`. -/
theorem pow_le_of_sq_le {M : ℕ → ℝ} (h0 : M 0 = 1) (hM : ∀ k, 0 ≤ M k)
    (h : ∀ k, M (k + 1) ^ 2 ≤ M k * M (k + 2)) : ∀ k, M 1 ^ k ≤ M k := by
  have key : ∀ k, M 1 * M k ≤ M (k + 1) := by
    intro k
    induction k with
    | zero => rw [h0, mul_one]
    | succ k ih =>
      rcases (hM k).eq_or_lt with hk | hk
      · have h1 : M (k + 1) ^ 2 ≤ 0 := by simpa [← hk] using h k
        have h2 : M (k + 1) = 0 := by nlinarith [hM (k + 1)]
        rw [h2, mul_zero]
        exact hM _
      · have h1 := h k
        have h2 : M 1 * M (k + 1) * M k ≤ M (k + 2) * M k := by
          nlinarith [hM (k + 1), hM 1, mul_le_mul_of_nonneg_left ih (hM (k + 1))]
        exact le_of_mul_le_mul_right h2 hk
  intro k
  induction k with
  | zero => rw [pow_zero, h0]
  | succ k ih =>
    rw [pow_succ]
    calc M 1 ^ k * M 1 ≤ M k * M 1 := mul_le_mul_of_nonneg_right ih (hM 1)
      _ = M 1 * M k := mul_comm _ _
      _ ≤ M (k + 1) := key k

/-- **An event at every step.** The probability that all members of `(ω₀, …, ω_{2m+1})` belong
to `E` is at least the probability of `E` to the power `2 * (m + 1)`. -/
theorem pow_le_sum_weight_allIn (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    [∀ k, DecidablePred (AllIn E k (Ω := Ω))] (m : ℕ) :
    (∑ ω, if E ω then P ω else 0) ^ (2 * (m + 1)) ≤
      ∑ c, if AllIn E (2 * m + 1) c then weight P X Y (2 * m + 1) c else 0 := by
  -- the probability is `‖v_{m+1}‖²`
  have h1 : (∑ c, if AllIn E (2 * m + 1) c then weight P X Y (2 * m + 1) c else 0) =
      ip P (vseq P X Y E (m + 1)) (vseq P X Y E (m + 1)) := by
    have := sum_allIn_mul (P := P) (X := X) (Y := Y) (E := E) (2 * m + 1)
      (useq P X Y E (2 * m + 1) 0)
    rw [walk_useq, useq_eq_vseq (2 * m + 1 + 0) 0 (by simp)] at this
    simp only [useq, mul_one, Nat.add_zero] at this
    rw [this, ← ip_ind]
    exact ip_ind_vseq_zero (P := P) (X := X) (Y := Y) (E := E) m
  rw [h1]
  -- logarithmic convexity
  have hM := pow_le_of_sq_le (M := fun k => ip P (vseq P X Y E k) (vseq P X Y E k))
    (by simp [vseq, ip, hP1]) (fun k => ip_self_nonneg hP _) (fun k => by
      have := ip_sq_le hP (vseq P X Y E k) (vseq P X Y E (k + 2))
      rwa [ip_vseq_add_two hP] at this) (m + 1)
  refine le_trans ?_ hM
  -- `‖v₁‖² ≥ P(E)²`
  have h2 : (∑ ω, if E ω then P ω else 0) = ip P (fun _ => 1) (vseq P X Y E 1) := by
    rw [vseq_succ (P := P) (X := X) (Y := Y) (E := E) 0, ip_condExp, ip_condExp_one hP]
    simp only [ip, ind, vseq, one_mul]
    refine sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  have h3 := ip_sq_le hP (fun _ => 1) (vseq P X Y E 1)
  have h4 : ip P (fun _ : Ω => (1 : ℝ)) (fun _ => 1) = 1 := by simp [ip, hP1]
  rw [h4, one_mul, ← h2] at h3
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) h3 (m + 1)

end Chain

end P0158
