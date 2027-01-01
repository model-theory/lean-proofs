module

public import Formalized.Common.GenericJets.LeftEnd
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Functions with an expansion at the left end point

Let `ν 0, ν 1, …` be positive rational numbers, and let `μ k = ν 0 + ⋯ + ν (k - 1)`. Let
`g 0, g 1, …` be continuous functions on `[0, 1]` such that the derivative of `g k` at `s > 0` is
`s ^ (ν k - 1) * g (k + 1) s` (`GenericJets.IsChain`). For example, if

    g 0 s = c 0 + c 1 * s ^ μ 1 + c 2 * s ^ μ 2 + ⋯,

then the value of `g k` at `0` is the number `c k` up to a positive rational factor.

The derivatives of `g 0` at `s > 0` are linear combinations of the values of the functions `g k`,
where the coefficients are rational multiples of powers of `s`:

    (d / ds) ^ i (g 0) = ∑ k ≤ i, r i k * s ^ (μ k - i) * g k      with r i i = 1.

So the functions `unchain ν g i`, which are given by these sums for `s > 0` and have the value
`g i 0` at `0`, are jet data in the sense of `GenericJets.JetData` (`GenericJets.JetData.ofChain`).
-/

@[expose] public section

open Filter Set Topology

namespace GenericJets

variable {ν : ℕ → ℚ}

/-- The numbers `r i k`. -/
def unchainCoeff (ν : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, 0 => (expo ν 0 - i) * unchainCoeff ν i 0
  | i + 1, k + 1 => (expo ν (k + 1) - i) * unchainCoeff ν i (k + 1) + unchainCoeff ν i k

theorem unchainCoeff_of_lt {i k : ℕ} (h : i < k) : unchainCoeff ν i k = 0 := by
  induction i generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rfl
  | succ i ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
    have h1 : i < k := by omega
    rw [unchainCoeff, ih h1, ih (h1.trans k.lt_succ_self), mul_zero, zero_add]

theorem unchainCoeff_self (i : ℕ) : unchainCoeff ν i i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [unchainCoeff, ih, unchainCoeff_of_lt i.lt_succ_self, mul_zero, zero_add]

/-- For `s > 0` the derivatives of `g 0`, and for `s = 0` the values `g i 0`. -/
noncomputable def unchain (ν : ℕ → ℚ) (g : ℕ → ℝ → ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  if s = 0 then g i 0 else
    ∑ k ∈ Finset.range (i + 1), (unchainCoeff ν i k : ℝ) * s ^ ((expo ν k : ℝ) - i) * g k s

theorem unchain_zero (g : ℕ → ℝ → ℝ) (i : ℕ) : unchain ν g i 0 = g i 0 := ite_eq_left rfl

theorem unchain_of_ne (g : ℕ → ℝ → ℝ) (i : ℕ) {s : ℝ} (hs : s ≠ 0) : unchain ν g i s =
    ∑ k ∈ Finset.range (i + 1), (unchainCoeff ν i k : ℝ) * s ^ ((expo ν k : ℝ) - i) * g k s :=
  ite_eq_right hs

theorem unchain_zero_left (g : ℕ → ℝ → ℝ) (s : ℝ) : unchain ν g 0 s = g 0 s := by
  by_cases hs : s = 0
  · rw [hs, unchain_zero]
  · simp [unchain_of_ne g 0 hs, unchainCoeff, expo]

theorem unchain_add (g g' : ℕ → ℝ → ℝ) (i : ℕ) (s : ℝ) :
    unchain ν (fun k x => g k x + g' k x) i s = unchain ν g i s + unchain ν g' i s := by
  by_cases hs : s = 0
  · simp only [hs, unchain_zero]
  · simp only [unchain_of_ne _ _ hs, mul_add, Finset.sum_add_distrib]

theorem unchain_sum {κ : Type*} [Fintype κ] (u : κ → ℝ) (g : κ → ℕ → ℝ → ℝ) (i : ℕ) (s : ℝ) :
    unchain ν (fun k x => ∑ t, u t * g t k x) i s = ∑ t, u t * unchain ν (g t) i s := by
  by_cases hs : s = 0
  · simp only [hs, unchain_zero]
  · simp only [unchain_of_ne _ _ hs, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring

/-- If the first `h` derivatives are zero, then so are the values of the first `h` functions of the
chain. -/
theorem eq_zero_of_unchain {g : ℕ → ℝ → ℝ} {h : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (h0 : ∀ i < h, unchain ν g i s = 0) : ∀ i < h, g i s = 0 := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa only [unchain_zero] using h0
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have h1 := h0 i hi
    rw [unchain_of_ne _ _ hs.ne', Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
      rw [ih k (Finset.mem_range.1 hk) ((Finset.mem_range.1 hk).trans hi), mul_zero],
      zero_add, unchainCoeff_self, Rat.cast_one, one_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Real.rpow_pos_of_pos hs _).ne'

/-- The functions `unchain ν g i` are the derivatives of `g 0`. -/
theorem IsChain.hasDerivWithinAt_unchain {b : ℝ} {g : ℕ → ℝ → ℝ} (hg : IsChain 0 b ν g) (i : ℕ)
    {s : ℝ} (hs : s ∈ Ioc 0 b) :
    HasDerivWithinAt (unchain ν g i) (unchain ν g (i + 1) s) (Icc 0 b) s := by
  have hs0 : 0 < s := hs.1
  let T (k : ℕ) : ℝ := s ^ ((expo ν k : ℝ) - (i + 1 : ℕ)) * g k s
  have h1 (k : ℕ) : HasDerivWithinAt
      (fun x => (unchainCoeff ν i k : ℝ) * x ^ ((expo ν k : ℝ) - i) * g k x)
      (((expo ν k : ℝ) - i) * unchainCoeff ν i k * T k + unchainCoeff ν i k * T (k + 1))
      (Icc 0 b) s := by
    have h2 := ((((hasDerivAt_id s).rpow_const (p := (expo ν k : ℝ) - i)
      (.inl hs0.ne')).hasDerivWithinAt (s := Icc 0 b)).const_mul
        (unchainCoeff ν i k : ℝ)).mul (hg k s hs)
    refine h2.congr_deriv ?_
    have h3 : (expo ν k : ℝ) - i - 1 = (expo ν k : ℝ) - (i + 1 : ℕ) := by push_cast; ring
    have h4 : (expo ν (k + 1) : ℝ) - (i + 1 : ℕ) = ((expo ν k : ℝ) - i) + ((ν k : ℝ) - 1) := by
      rw [expo_succ]; push_cast; ring
    simp only [id, sub_zero, one_mul, T]
    rw [h3, h4, Real.rpow_add hs0]
    ring
  have h2 := HasDerivWithinAt.fun_sum fun k (_ : k ∈ Finset.range (i + 1)) => h1 k
  have h3 : ∑ k ∈ Finset.range (i + 1),
      (((expo ν k : ℝ) - i) * unchainCoeff ν i k * T k + unchainCoeff ν i k * T (k + 1)) =
        unchain ν g (i + 1) s := by
    have h4 : ∑ k ∈ Finset.range (i + 1), ((expo ν k : ℝ) - i) * unchainCoeff ν i k * T k =
        ∑ k ∈ Finset.range (i + 1 + 1), ((expo ν k : ℝ) - i) * unchainCoeff ν i k * T k := by
      rw [Finset.sum_range_succ _ (i + 1), unchainCoeff_of_lt i.lt_succ_self]
      simp
    rw [unchain_of_ne _ _ hs0.ne', Finset.sum_add_distrib, h4, Finset.sum_range_succ',
      Finset.sum_range_succ' _ (i + 1), add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [unchainCoeff, T]
      push_cast
      ring
    · simp only [unchainCoeff, T]
      push_cast
      ring
  rw [← h3]
  refine h2.congr_of_eventuallyEq ?_ (unchain_of_ne _ _ hs0.ne')
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hs0.ne')] with x hx
  exact unchain_of_ne _ _ hx

/-- **Jet data from a chain.** -/
noncomputable def JetData.ofChain (hν : ∀ k, 0 < ν k) (g : ℕ → ℝ → ℝ) (hg : IsChain 0 1 ν g)
    (hc : ∀ k, ContinuousOn (g k) (Icc 0 1)) : JetData Unit where
  a _ := 0
  b _ := 1
  a_lt_b _ := one_pos
  f _ i := (Icc (0 : ℝ) 1).indicator (unchain ν g i)
  hasDerivWithinAt _ i x hx := by
    rw [Rat.cast_zero, Rat.cast_one] at hx ⊢
    have hx' := Ioc_subset_Icc_self hx
    rw [indicator_of_mem hx']
    exact (hg.hasDerivWithinAt_unchain i hx).congr (fun y hy => indicator_of_mem hy _)
      (indicator_of_mem hx' _)
  hasLeftExpansion _ := by
    rw [Rat.cast_zero, Rat.cast_one]
    refine ⟨ν, g, hν, fun x hx => ?_, fun i => ?_, hc, hg⟩
    · exact ((indicator_of_mem hx _).trans (unchain_zero_left g x)).symm
    · exact ((indicator_of_mem (left_mem_Icc.2 zero_le_one) _).trans (unchain_zero g i)).symm
  f_of_notMem _ i x hx := by
    rw [Rat.cast_zero, Rat.cast_one] at hx
    exact indicator_of_notMem hx _

theorem JetData.ofChain_f_zero (hν : ∀ k, 0 < ν k) (g : ℕ → ℝ → ℝ) (hg : IsChain 0 1 ν g)
    (hc : ∀ k, ContinuousOn (g k) (Icc 0 1)) :
    (JetData.ofChain hν g hg hc).f () 0 = (Icc (0 : ℝ) 1).indicator (g 0) := by
  change (Icc (0 : ℝ) 1).indicator (unchain ν g 0) = _
  rw [show unchain ν g 0 = g 0 from funext (unchain_zero_left g)]

end GenericJets
