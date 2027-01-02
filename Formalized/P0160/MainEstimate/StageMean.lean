module

public import Formalized.P0160.MainEstimate.StageTotal

/-!
# The mean volume for a given number of copies

Let `B` be the data for `n` copies (`P0160.System.Stage`). We integrate the bound
`P0160.System.Stage.total`. So we obtain an estimate for the sum of the mean volume of the matrix
`Z * A`, divided by the number of its columns, and of the mean of the comparison function
(`P0160.System.Stage.cost_le`). This sum occurs in the theorem on small vectors
`P0160.System.Block.exists_small`.
-/

@[expose] public section

open P0102 MeasureTheory Matrix Polynomial

universe w

namespace P0160.System.Stage

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L} {Γ : CurvePoint S a b T}
  {R : S.H.Repr} {P : Finset ℚ} {m r : ℕ} {M : GoodMatrix Γ R P m r} {U : Setup M}
  {ζ : PowerSeries S.L} (B : Stage U ζ)

/-- The number of the nodes times the proportion of the conditions for one node. -/
noncomputable def rate : ℝ := B.kn * Real.exp (-((1 / U.N₀ : ℝ) ^ 2 * B.n / 4))

theorem rate_nonneg : 0 ≤ B.rate := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

theorem mean_bound {f : (S.L → ℝ) → ℝ} (hf : IsHeightFn R f) : mean R (B.bound f) =
    mean R (archLog (Fintype.card (B.KD × (Fin B.n → Fin r))).factorial) +
      Fintype.card (B.KD × (Fin B.n → Fin r)) *
        (mean R (archLog (r ^ B.n * r ^ B.n * r ^ B.n)) + mean R (archLog (r ^ B.n))) +
          (Fintype.card (B.KD × (Fin B.n → Fin r)) *
            ((1 / U.N₀ : ℝ) * B.n * ((2 * U.C + 1) * mean R U.g) + mean R f) +
              Fintype.card B.KD *
                (B.kn * ((r : ℝ) ^ B.n * Real.exp (-((1 / U.N₀ : ℝ) ^ 2 * B.n / 4)))) *
                  (B.n * ((U.C + 1) * mean R U.g) + mean R f)) := by
  have hg := U.isHeightFn_g
  have ha (N : ℕ) : IsHeightFn R (archLog N) := isHeightFn_archLog N
  have h1 := ((ha (r ^ B.n * r ^ B.n * r ^ B.n)).add (ha (r ^ B.n))).const_mul
    (Fintype.card (B.KD × (Fin B.n → Fin r)))
  have h2 := (hg.const_mul (2 * U.C + 1)).const_mul ((1 / U.N₀ : ℝ) * B.n)
  have h3 := (hg.const_mul (U.C + 1)).const_mul B.n
  have h4 := (h2.add hf).const_mul (Fintype.card (B.KD × (Fin B.n → Fin r)))
  have h5 := (h3.add hf).const_mul (Fintype.card B.KD *
    (B.kn * ((r : ℝ) ^ B.n * Real.exp (-((1 / U.N₀ : ℝ) ^ 2 * B.n / 4)))))
  refine (mean_add ((ha _).add h1) (h4.add h5)).trans ?_
  rw [mean_add (ha _) h1, mean_add h4 h5, mean_const_mul, mean_const_mul, mean_const_mul,
    mean_add h2 hf, mean_add h3 hf, mean_const_mul, mean_const_mul, mean_const_mul, mean_const_mul,
    mean_add (ha _) (ha _)]

theorem isHeightFn_lgVert' (D' : ℕ) : IsHeightFn R fun v =>
    ((r : ℝ) ^ (B.n - 1) / Fintype.card (B.KD × Fin B.k)) * B.lgVert D' v -
      (1 / r : ℝ) * lgMinor M.val v :=
  ((B.isHeightFn_lgVert D').const_mul _).sub ((isHeightFn_lgMinor _).const_mul _)

variable [Countable S.L]

theorem isHeightFn_errT' : IsHeightFn R B.errT' :=
  B.isHeightFn_errT.indicator' (Setup.isHeightSet_trivOn _).compl

theorem isHeightFn_err₃ (D' : ℕ) : IsHeightFn R (B.err₃ D') :=
  (B.isHeightFn_lgVert' D').indicator'
    ((Setup.isHeightSet_trivOn _).inter (Setup.isHeightSet_trivOn _).compl)

omit [Countable S.L] in
theorem isHeightFn_gain' : IsHeightFn R ({v | 0 < U.g v}.indicator B.gain) :=
  B.isHeightFn_gain.indicator' (IsHeightSet.pos U.isHeightFn_g)

/-- The mean of the bound. -/
theorem isHeightFn_total (D' : ℕ) : IsHeightFn R (B.total D') ∧ mean R (B.total D') =
    mean R (archLog (Fintype.card (B.KD × (Fin B.n → Fin r)))) + (1 / B.k : ℝ) * mean R B.hsum +
      (1 / Fintype.card (B.KD × Fin B.k) : ℝ) * mean R (B.bound B.errT') + mean R B.psi +
        mean R ({v | 0 < U.g v}.indicator B.gain) +
          mean R (archLog (Fintype.card (Exponents U.K₀ B.n))) +
            B.n * ((1 / r : ℝ) * mean R (lgMinor M.val) + (mean R U.err + mean R (B.err₃ D'))) := by
  have ha (N : ℕ) : IsHeightFn R (archLog N) := isHeightFn_archLog N
  have h1 := B.isHeightFn_hsum.const_mul (1 / B.k : ℝ)
  have h2 := (B.isHeightFn_bound B.isHeightFn_errT').const_mul
    (1 / Fintype.card (B.KD × Fin B.k) : ℝ)
  have h3 : IsHeightFn R fun v => (1 / r : ℝ) * lgMinor M.val v :=
    (isHeightFn_lgMinor _).const_mul _
  have h4 := U.isHeightFn_err.add (B.isHeightFn_err₃ D')
  have h5 := h3.add h4
  have h6 (j : Fin B.n) := h5.comp (preserves_shift (B.σ j))
  have h7 := IsHeightFn.sum Finset.univ fun j _ => h6 j
  have k1 := (ha (Fintype.card (B.KD × (Fin B.n → Fin r)))).add h1
  have k2 := k1.add h2
  have k3 := k2.add B.isHeightFn_psi
  have k4 := k3.add B.isHeightFn_gain'
  have k5 := k4.add (ha (Fintype.card (Exponents U.K₀ B.n)))
  refine ⟨k5.add h7, (mean_add k5 h7).trans ?_⟩
  rw [mean_add k4 (ha _), mean_add k3 B.isHeightFn_gain', mean_add k2 B.isHeightFn_psi,
    mean_add k1 h2, mean_add (ha _) h1, mean_const_mul, mean_const_mul, mean_sum _ fun j _ => h6 j]
  congr 1
  have h8 (j : Fin B.n) := mean_comp h5 (preserves_shift (B.σ j))
  rw [Finset.sum_congr rfl fun j _ => h8 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mean_add h3 h4, mean_const_mul, mean_add U.isHeightFn_err (B.isHeightFn_err₃ D')]

/-- **The mean volume and the mean of the comparison function.** See the explanation at the head of
the file. -/
theorem cost_le (hS : S.IsClosed) (hT : IsBase S a b T) (h0 : a < 0 ∧ 0 < b) (hr : 0 < r)
    (hP : ∀ p ∈ P, 0 < p ∧ p < b) {D' : ℕ}
    (hD' : ∀ s i (k : Fin B.D × Fin Γ.G.natDegree) l,
      ((M.Y s i * mono (↑k.1, ↑k.2) %ₘ Γ.G).coeff l).natDegree < D') :
    (∫ w, Real.log (wminor (R.abv w) (B.Z * B.A) B.ω) ∂R.ν) / Fintype.card (B.KD × Fin B.k) +
      ∫ w, B.c (R.abv w) ∂R.ν ≤
        B.n * ((1 / r : ℝ) * mean R (lgMinor M.val) + (mean R U.err + mean R (B.err₃ D'))) +
          3 * (S.H.rho * (Real.log (B.D * Γ.G.natDegree) + B.n * Real.log r)) +
            8 * (S.H.rho * (B.n * Real.log r)) +
              (1 / B.k : ℝ) * ∑ c, S.H.height (fun i => B.f i c) +
                2 * ((1 / U.N₀ : ℝ) * B.n * ((2 * U.C + 1) * mean R U.g) + mean R B.errT') +
                  2 * (B.rate * (B.n * ((U.C + 1) * mean R U.g) + mean R B.errT')) +
                    mean R B.psi + mean R ({v | 0 < U.g v}.indicator B.gain) +
                      S.H.rho * Real.log (Fintype.card (Exponents U.K₀ B.n)) := by
  classical
  have hρ := S.H.rho_nonneg
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hk : (0 : ℝ) < B.k := by exact_mod_cast B.k_pos
  have hJ : 0 < B.D * Γ.G.natDegree := Nat.mul_pos B.D_pos Γ.natDegree_pos
  have hJ' : (0 : ℝ) < B.D * Γ.G.natDegree := by exact_mod_cast hJ
  have hrn : (0 : ℝ) < (r : ℝ) ^ B.n := pow_pos hr' _
  set s : ℝ := ((Fintype.card (B.KD × Fin B.k) : ℕ) : ℝ) with hsdef
  set N := Fintype.card (B.KD × (Fin B.n → Fin r)) with hNdef
  have hs : s = B.D * Γ.G.natDegree * B.k := by simp [s]
  have hN : (N : ℝ) = B.D * Γ.G.natDegree * (r : ℝ) ^ B.n := by simp [N]
  have hs0 : 0 < s := by rw [hs]; positivity
  have hN0 : 0 < N := by
    have h1 : (0 : ℝ) < N := by rw [hN]; positivity
    exact_mod_cast h1
  have hlogr : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have hlogN : Real.log N = Real.log (B.D * Γ.G.natDegree) + B.n * Real.log r := by
    rw [hN, Real.log_mul hJ'.ne' hrn.ne', Real.log_pow]
  have hlogN0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  -- the ratio of the numbers of the columns
  have hq : (1 / s) * N ≤ 2 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hs0, hN, hs]
    have h1 := mul_le_mul_of_nonneg_left B.le_card hJ'.le
    linarith
  have hq' {y : ℝ} (hy : 0 ≤ y) : (1 / s) * (N * y) ≤ 2 * y := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq hy
  -- the means of the functions `archLog`
  have ha {A : ℕ} (hA : 0 < A) : mean R (archLog A) ≤ S.H.rho * Real.log A :=
    integral_archLog_le R hA
  have hrnN : 0 < r ^ B.n := pow_pos hr _
  have h1 : mean R (archLog N) ≤ S.H.rho * Real.log N := ha hN0
  have h2 : (1 / s) * mean R (archLog N.factorial) ≤ 2 * (S.H.rho * Real.log N) := by
    have h3 : Real.log N.factorial ≤ N * Real.log N := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by exact_mod_cast N.factorial_pos) ?_
      exact_mod_cast N.factorial_le_pow
    have h4 := (ha N.factorial_pos).trans (mul_le_mul_of_nonneg_left h3 hρ)
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    refine (le_of_eq ?_).trans (hq' (mul_nonneg hρ hlogN0))
    ring
  have h3 : mean R (archLog (r ^ B.n * r ^ B.n * r ^ B.n)) + mean R (archLog (r ^ B.n)) ≤
      4 * (S.H.rho * (B.n * Real.log r)) := by
    have h4 := ha (Nat.mul_pos (Nat.mul_pos hrnN hrnN) hrnN)
    have h5 := ha hrnN
    push_cast at h4 h5
    rw [Real.log_mul (mul_pos hrn hrn).ne' hrn.ne', Real.log_mul hrn.ne' hrn.ne',
      Real.log_pow] at h4
    rw [Real.log_pow] at h5
    linarith
  have hg : 0 ≤ mean R U.g := mean_nonneg (.of_forall fun w => posLog_nonneg _ _)
  have hT' : 0 ≤ mean R B.errT' := mean_nonneg (.of_forall fun w =>
    Set.indicator_apply_nonneg fun _ => B.errT_nonneg _)
  have hcard : 0 < Fintype.card (Exponents U.K₀ B.n) ∨
      mean R (archLog (Fintype.card (Exponents U.K₀ B.n))) ≤ 0 := by
    rcases Nat.eq_zero_or_pos (Fintype.card (Exponents U.K₀ B.n)) with h | h
    · refine .inr (le_of_eq ?_)
      rw [h]
      refine (mean_congr (g := fun _ => 0) (.of_forall fun w => ?_)).trans (integral_zero _ _)
      rw [archLog, iSup_fin_two]
      simp
    · exact .inl h
  have h4 : mean R (archLog (Fintype.card (Exponents U.K₀ B.n))) ≤
      S.H.rho * Real.log (Fintype.card (Exponents U.K₀ B.n)) :=
    hcard.elim (fun h => ha h) fun h => h.trans (mul_nonneg hρ (Real.log_natCast_nonneg _))
  have h5 : mean R B.hsum = ∑ c, S.H.height (fun i => B.f i c) := by
    refine (mean_sum _ fun c _ => IsHeightFn.log_iSup _).trans (Finset.sum_congr rfl fun c _ => ?_)
    exact (height_eq_integral R (B.f_ne_zero c)).symm
  have h6 : (1 / s) * mean R (B.bound B.errT') ≤ 2 * (S.H.rho * Real.log N) +
      2 * (4 * (S.H.rho * (B.n * Real.log r))) +
        2 * ((1 / U.N₀ : ℝ) * B.n * ((2 * U.C + 1) * mean R U.g) + mean R B.errT') +
          2 * (B.rate * (B.n * ((U.C + 1) * mean R U.g) + mean R B.errT')) := by
    rw [B.mean_bound B.isHeightFn_errT', mul_add, mul_add, mul_add]
    have e1 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 N.cast_nonneg)
      (by positivity : 0 ≤ 1 / s)).trans
        (hq' (by positivity : 0 ≤ 4 * (S.H.rho * (B.n * Real.log r))))
    have e2 := hq' (by positivity : 0 ≤ (1 / U.N₀ : ℝ) * B.n * ((2 * U.C + 1) * mean R U.g) +
      mean R B.errT')
    have e3 := hq' (mul_nonneg B.rate_nonneg
      (by positivity : 0 ≤ B.n * ((U.C + 1) * mean R U.g) + mean R B.errT'))
    have e4 : (1 / s) * (N * (B.rate * (B.n * ((U.C + 1) * mean R U.g) + mean R B.errT'))) =
        (1 / s) * (Fintype.card B.KD *
          (B.kn * ((r : ℝ) ^ B.n * Real.exp (-((1 / U.N₀ : ℝ) ^ 2 * B.n / 4)))) *
            (B.n * ((U.C + 1) * mean R U.g) + mean R B.errT')) := by
      have h7 : (Fintype.card B.KD : ℝ) = B.D * Γ.G.natDegree := by simp
      rw [h7, hN, rate]
      ring
    rw [e4] at e3
    linarith
  -- the integral of the bound
  obtain ⟨h7, h8⟩ := B.isHeightFn_total D'
  have h9 : IsHeightFn R fun v => Real.log (wminor v (B.Z * B.A) B.ω) :=
    isHeightFn_log_wminor B.isHeightFn_ω _
  have h10 := mean_mono ((h9.const_mul (1 / s)).add B.isHeightFn_c) h7
    ((B.ae_cost hS hT h0 hr hP hD').mono fun w hw => by
      rw [one_div_mul_eq_div]
      exact hw)
  rw [mean_add (h9.const_mul (1 / s)) B.isHeightFn_c, mean_const_mul, h8, h5] at h10
  change _ + mean R B.c ≤ _
  rw [div_eq_inv_mul, ← one_div, ← hlogN]
  change (1 / s) * mean R (fun v => Real.log (wminor v (B.Z * B.A) B.ω)) + _ ≤ _
  linarith

end P0160.System.Stage
