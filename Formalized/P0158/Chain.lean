module

public import Formalized.Common.FiniteMarkov

/-!
# A random walk that keeps one of two coordinates at each step

Let `P` be a probability distribution on a finite set `Ω`, and let `X` and `Y` be two functions on
`Ω`. We choose `ω₀` with the distribution `P`, then `ω₁` with the conditional distribution of `P`
given `X = X(ω₀)`, then `ω₂` with the conditional distribution given `Y = Y(ω₁)`, and so on. The
type `P0158.Chain Ω k` consists of the sequences `(ω₀, …, ω_k)`, and `P0158.Chain.weight` is their
distribution.

* `Chain.sum_weight`: the weights have the sum `1`.
* `Chain.pmf_fromEnd`: every member of the sequence has the distribution `P`.
* `Chain.link_fromEnd`: two neighbours have the same value of `X` or of `Y`.
* `Chain.condIndep_fromEnd`: given this common value, the later one is independent of the
  first member of the sequence.
-/

@[expose] public section

universe u

open Finset FiniteEntropy

namespace P0158

/-- The sequences `(ω₀, …, ω_k)` of elements of `Ω`. -/
@[reducible] def Chain (Ω : Type u) : ℕ → Type u
  | 0 => Ω
  | k + 1 => Chain Ω k × Ω

namespace Chain

variable {Ω : Type u} {𝒳 𝒴 : Type*}

noncomputable instance fintype [Fintype Ω] : ∀ k, Fintype (Chain Ω k)
  | 0 => (inferInstance : Fintype Ω)
  | k + 1 => by
    have := fintype k
    exact (inferInstance : Fintype (Chain Ω k × Ω))

/-- The last member of a sequence. -/
def last : ∀ k, Chain Ω k → Ω
  | 0, ω => ω
  | _ + 1, c => c.2

/-- The first member of a sequence. -/
def first : ∀ k, Chain Ω k → Ω
  | 0, ω => ω
  | k + 1, c => first k c.1

/-- The member with index `k - i` of a sequence `(ω₀, …, ω_k)`; the first one if `i > k`. -/
def fromEnd : ∀ k, ℕ → Chain Ω k → Ω
  | 0, _, ω => ω
  | _ + 1, 0, c => c.2
  | k + 1, i + 1, c => fromEnd k i c.1

/-- The member with index `j` of a sequence `(ω₀, …, ω_k)`. -/
def coord (k j : ℕ) : Chain Ω k → Ω := fromEnd k (k - j)

/-- The value that the members with indices `k` and `k + 1` have in common: the value of `X` if
`k` is even and the value of `Y` if `k` is odd. -/
def link (X : Ω → 𝒳) (Y : Ω → 𝒴) (k : ℕ) (ω : Ω) : 𝒳 ⊕ 𝒴 :=
  if Even k then .inl (X ω) else .inr (Y ω)

variable [Fintype Ω] (P : Ω → ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒴)

/-- The distribution of the sequences. -/
noncomputable def weight : ∀ k, Chain Ω k → ℝ
  | 0, ω => P ω
  | k + 1, c => weight k c.1 * FiniteEntropy.cond P (link X Y k) (link X Y k (last k c.1)) c.2

variable {P X Y}

theorem weight_nonneg (hP : ∀ ω, 0 ≤ P ω) : ∀ k (c : Chain Ω k), 0 ≤ weight P X Y k c
  | 0, ω => hP ω
  | k + 1, c => mul_nonneg (weight_nonneg hP k c.1) (cond_nonneg hP _ _ _)

theorem last_ne_zero_of_weight_ne_zero : ∀ k (c : Chain Ω k), weight P X Y k c ≠ 0 →
    P (last k c) ≠ 0
  | 0, _, h => h
  | k + 1, c, h => by
    have h2 : FiniteEntropy.cond P (link X Y k) (link X Y k (last k c.1)) c.2 ≠ 0 :=
      right_ne_zero_of_mul h
    intro h0
    refine h2 ?_
    simp only [FiniteEntropy.cond]
    split_ifs
    · show P c.2 / _ = 0
      have : P c.2 = 0 := h0
      rw [this, zero_div]
    · rfl

theorem link_eq_of_weight_ne_zero (k : ℕ) (c : Chain Ω (k + 1))
    (h : weight P X Y (k + 1) c ≠ 0) : link X Y k c.2 = link X Y k (last k c.1) := by
  have h2 : FiniteEntropy.cond P (link X Y k) (link X Y k (last k c.1)) c.2 ≠ 0 :=
    right_ne_zero_of_mul h
  by_contra hne
  exact h2 (by simp [FiniteEntropy.cond, hne])

theorem sum_cond_link (hP : ∀ ω, 0 ≤ P ω) (k : ℕ) (c : Chain Ω k) (h : weight P X Y k c ≠ 0) :
    ∑ b, FiniteEntropy.cond P (link X Y k) (link X Y k (last k c)) b = 1 := by
  have h1 := last_ne_zero_of_weight_ne_zero k c h
  exact sum_cond (pmf_pos hP _ (lt_of_le_of_ne (hP _) (Ne.symm h1))).ne'

omit [Fintype Ω] in
theorem fromEnd_zero : ∀ k (c : Chain Ω k), fromEnd k 0 c = last k c
  | 0, _ => rfl
  | _ + 1, _ => rfl

variable {α : Type*}

/-- The distribution of a function of the first `k + 1` members does not change if one more
member is chosen. -/
theorem pmf_fst (hP : ∀ ω, 0 ≤ P ω) (k : ℕ) (F : Chain Ω k → α) (a : α) :
    pmf (weight P X Y (k + 1)) (fun c => F c.1) a = pmf (weight P X Y k) F a :=
  pmf_extend (p := weight P X Y k) (S := fun c => link X Y k (last k c))
    (k := fun s b => FiniteEntropy.cond P (link X Y k) s b)
    (fun c hc => sum_cond_link hP k c hc) F a

theorem entropy_fst (hP : ∀ ω, 0 ≤ P ω) (k : ℕ) (F : Chain Ω k → α) :
    entropy (weight P X Y (k + 1)) (fun c => F c.1) = entropy (weight P X Y k) F :=
  entropy_extend (p := weight P X Y k) (S := fun c => link X Y k (last k c))
    (k := fun s b => FiniteEntropy.cond P (link X Y k) s b)
    (fun c hc => sum_cond_link hP k c hc) F

theorem sum_weight (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) :
    ∀ k, ∑ c, weight P X Y k c = 1
  | 0 => hP1
  | k + 1 => by
    rw [Fintype.sum_prod_type, ← sum_weight hP hP1 k]
    refine sum_congr rfl fun c _ => ?_
    change ∑ b, weight P X Y k c * _ = _
    rw [← mul_sum]
    by_cases hc : weight P X Y k c = 0
    · simp [hc]
    · rw [sum_cond_link hP k c hc, mul_one]

/-- The distribution `P` is stationary for every step. -/
theorem sum_mul_cond (hP : ∀ ω, 0 ≤ P ω) {σ : Type*} (L : Ω → σ) (ω' : Ω) :
    ∑ ω, P ω * FiniteEntropy.cond P L (L ω) ω' = P ω' := by
  classical
  by_cases h0 : pmf P L (L ω') = 0
  · have hω' : P ω' = 0 := le_antisymm (h0 ▸ le_pmf hP L ω') (hP ω')
    rw [hω']
    refine sum_eq_zero fun ω _ => ?_
    simp only [FiniteEntropy.cond]
    split_ifs <;> simp [hω']
  · have : ∀ ω, P ω * FiniteEntropy.cond P L (L ω) ω' =
        (if L ω = L ω' then P ω else 0) * (P ω' / pmf P L (L ω')) := by
      intro ω
      simp only [FiniteEntropy.cond]
      by_cases h : L ω' = L ω
      · simp [h]
      · simp [h, Ne.symm h]
    rw [sum_congr rfl fun ω _ => this ω, ← sum_mul, ← sum_filter]
    change pmf P L (L ω') * _ = _
    field_simp

/-- The last member has the distribution `P`. -/
theorem pmf_last (hP : ∀ ω, 0 ≤ P ω) : ∀ k ω, pmf (weight P X Y k) (last k) ω = P ω
  | 0, ω => by
    classical
    simp only [pmf]
    rw [sum_filter]
    exact (sum_ite_eq' univ ω P).trans (by simp)
  | k + 1, ω' => by
    classical
    simp only [pmf]
    rw [sum_filter, Fintype.sum_prod_type]
    have h1 : ∀ c : Chain Ω k, (∑ b, if last (k + 1) ((c, b) : Chain Ω (k + 1)) = ω' then
        weight P X Y (k + 1) (c, b) else 0) =
        weight P X Y k c * FiniteEntropy.cond P (link X Y k) (link X Y k (last k c)) ω' := by
      intro c
      exact (sum_ite_eq' univ ω' fun b => weight P X Y (k + 1) (c, b)).trans (by simp; rfl)
    rw [sum_congr rfl fun c _ => h1 c]
    rw [← sum_law_mul (weight P X Y k) (last k)
      fun ω => FiniteEntropy.cond P (link X Y k) (link X Y k ω) ω']
    rw [sum_congr rfl fun ω _ => by rw [pmf_last hP k ω]]
    exact sum_mul_cond hP _ ω'

/-- Every member has the distribution `P`. -/
theorem pmf_fromEnd (hP : ∀ ω, 0 ≤ P ω) : ∀ k i ω, pmf (weight P X Y k) (fromEnd k i) ω = P ω
  | 0, _, ω => pmf_last hP 0 ω
  | k + 1, 0, ω => pmf_last hP (k + 1) ω
  | k + 1, i + 1, ω => (pmf_fst hP k (fromEnd k i) ω).trans (pmf_fromEnd hP k i ω)

/-- Two neighbours have the same value of `X` or of `Y`. -/
theorem link_fromEnd : ∀ k i (c : Chain Ω k), i < k → weight P X Y k c ≠ 0 →
    link X Y (k - i - 1) (fromEnd k (i + 1) c) = link X Y (k - i - 1) (fromEnd k i c)
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, 0, c, _, hc => by
    have := link_eq_of_weight_ne_zero k c hc
    simpa [fromEnd, fromEnd_zero] using this.symm
  | k + 1, i + 1, c, hi, hc => by
    have := link_fromEnd k i c.1 (Nat.lt_of_succ_lt_succ hi) (left_ne_zero_of_mul hc)
    simpa [fromEnd, Nat.succ_sub_succ] using this

/-- Given the value that a member has in common with its predecessor, it is independent of the
first member of the sequence. -/
theorem condIndep_fromEnd (hP : ∀ ω, 0 ≤ P ω) : ∀ k i, i < k →
    entropy (weight P X Y k) (fun c => (first k c, fromEnd k i c,
        link X Y (k - i - 1) (fromEnd k (i + 1) c))) +
      entropy (weight P X Y k) (fun c => link X Y (k - i - 1) (fromEnd k (i + 1) c)) =
    entropy (weight P X Y k) (fun c => (first k c,
        link X Y (k - i - 1) (fromEnd k (i + 1) c))) +
      entropy (weight P X Y k) (fun c => (fromEnd k i c,
        link X Y (k - i - 1) (fromEnd k (i + 1) c)))
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, 0, _ => by
    have := condIndep_extend (p := weight P X Y k) (S := fun c => link X Y k (last k c))
      (k := fun s b => FiniteEntropy.cond P (link X Y k) s b) (weight_nonneg hP k)
      (fun c hc => sum_cond_link hP k c hc) (first k)
    simp only [fromEnd, fromEnd_zero, first, Nat.add_sub_cancel, Nat.sub_zero]
    exact this
  | k + 1, i + 1, hi => by
    have := condIndep_fromEnd hP k i (Nat.lt_of_succ_lt_succ hi)
    rw [← entropy_fst hP k, ← entropy_fst hP k, ← entropy_fst hP k, ← entropy_fst hP k] at this
    simpa [fromEnd, first, Nat.succ_sub_succ] using this

end Chain

end P0158
