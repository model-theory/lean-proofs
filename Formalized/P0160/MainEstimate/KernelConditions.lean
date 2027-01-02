module

public import Formalized.P0160.MainEstimate.Finish
public import Formalized.P0160.MainEstimate.HeightSet
public import Formalized.P0160.MainEstimate.Monomials
public import Formalized.P0160.MainEstimate.SmallKernel
public import Formalized.P0160.MainEstimate.Words

/-!
# The vectors that satisfy the conditions for unbalanced words

Let `μ' t`, for finitely many `t`, be square matrices of size `r` over the field that is generated
by the elements with the position `0` and those with positions in `P`. For `n` copies we consider
the vectors `x` with `r ^ n` coordinates such that for every `t` the coordinates of
`(μ' t ⊗ … ⊗ μ' t) x`, with the copies of `μ' t`, vanish for all unbalanced words. They contain a
subspace that is defined over the field of the elements with positions in the copies of `P`. Its
codimension is at most `P0160.kernelSize`, which is small in comparison with `r ^ n`, and it has a
basis of small height (`P0160.System.exists_kernel_conditions`).
-/

@[expose] public section

open P0102 MeasureTheory Matrix

universe w

namespace P0160

/-- A bound for the number of the conditions. -/
noncomputable def kernelSize (c : ℝ) (q r : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  c * ((n + 1) ^ q * ((r : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4))))

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

/-- **The vectors that satisfy the conditions for unbalanced words.** See the explanation at the
head of the file. -/
theorem exists_kernel_conditions [Countable S.L] (hsb : S.HasSmallBases) (R : S.H.Repr)
    (h0 : a < 0 ∧ 0 < b) {P : Finset ℚ} {r N : ℕ} (hr : 0 < r)
    {μ' : Fin N → Matrix (Fin r) (Fin r) S.L}
    (hμ' : ∀ t i j, μ' t i j ∈ S.sector a b {0} ⊔ S.sector a b P) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    ∃ (c : ℝ) (q : ℕ), 0 ≤ c ∧ ∀ (n : ℕ) (σ : Fin n → ℚ ↪o ℚ), IsCopies b P σ →
      ∃ (k : ℕ) (f : Matrix (Fin n → Fin r) (Fin k) S.L),
        (∀ i l, f i l ∈ S.sector a b (copiesOf P σ)) ∧
        (∃ g : Fin k → Fin n → Fin r, (f.submatrix g id).det ≠ 0) ∧ k ≤ r ^ n ∧
        (r : ℝ) ^ n ≤ k + kernelSize c q r ε n ∧
        (∀ t l, ¬ IsBalanced ε l → ∀ i, (tpow (S.copyMatrix (μ' t) σ) * f) l i = 0) ∧
        ∑ l, S.H.height (fun i => f i l) ≤ kernelSize c q r ε n * (n * c) +
          2 * S.H.rho * ((r : ℝ) ^ n * (n * Real.log r)) + 1 := by
  classical
  have hr' : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  -- common denominators
  have hden (t : Fin N) : ∃ q : S.L, q ≠ 0 ∧ ∀ i j, q * μ' t i j ∈
      Subring.closure ((S.sector a b {0} : Set S.L) ∪ S.sector a b P) := by
    obtain ⟨d, hd, hd'⟩ := exists_common_denom (g := fun p : Fin r × Fin r => μ' t p.1 p.2)
      fun p => hμ' t p.1 p.2
    exact ⟨d, hd, fun i j => hd' (i, j)⟩
  choose q hq0 hq using hden
  obtain ⟨K, x, φ, hx, hφ, hxφ⟩ := exists_expansion_of_closure
    (c := fun p : Fin N × Fin r × Fin r => q p.1 * μ' p.1 p.2.1 p.2.2) fun p => hq _ _ _
  -- the size of the coefficients
  let y : Option (Fin K × Fin N × Fin r × Fin r) → S.L := fun o => o.elim 1 fun p => φ p.1 p.2
  let Ψ : (S.L → ℝ) → ℝ := fun v => Real.log (⨆ o, v (y o))
  have hΨ : IsHeightFn R Ψ := IsHeightFn.log_iSup y
  have hΨ1 (v : AbsoluteValue S.L ℝ) : 1 ≤ ⨆ o, v (y o) :=
    (map_one v).symm.le.trans (le_iSup_of_finite (fun o => v (y o)) none)
  have hφΨ (v : AbsoluteValue S.L ℝ) (k p) : v (φ k p) ≤ Real.exp (Ψ v) := by
    rw [Real.exp_log (zero_lt_one.trans_le (hΨ1 v))]
    exact le_iSup_of_finite (fun o => v (y o)) (some (k, p))
  set h₀ : ℝ := S.H.rho * Real.log (K + 1 : ℕ) + mean R Ψ with hh₀
  have hh₀' : 0 ≤ h₀ := add_nonneg (mul_nonneg S.H.rho_nonneg (Real.log_natCast_nonneg _))
    (mean_nonneg (.of_forall fun w => Real.log_nonneg (hΨ1 _)))
  refine ⟨N * r + h₀, K, by positivity, fun n σ hσ => ?_⟩
  -- the matrix of the conditions
  let φσ (t : Fin N) (j : Fin n) (k : Fin K) : Matrix (Fin r) (Fin r) S.L :=
    Matrix.of fun i i' => S.shift (σ j) (φ k (t, i, i'))
  let U := {l : Fin n → Fin r // ¬ IsBalanced ε l}
  let B : Matrix (Fin N × Exponents K n × U) (Fin n → Fin r) S.L :=
    Matrix.of fun p i => monoCoeff (φσ p.1) p.2.1 p.2.2 i
  have hBJ (p i) : B p i ∈ S.sector a b (copiesOf P σ) := by
    refine monoCoeff_mem (fun j k s i => ?_) _ _ _
    obtain ⟨F, hF, hl⟩ := hφ k (p.1, s, i)
    refine shift_mem_sector_of hl fun z hz => ?_
    rcases Finset.mem_union.1 hz with hz | hz
    · exact .inl (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_map_of_mem _ hz⟩)
    · rw [hσ.fix j z ((hF z hz).imp (fun h => (h.trans h0.1).le) le_of_lt)]
      exact .inr (hF z hz)
  have hBh (p) (hp : B p ≠ 0) : S.H.height (B p) ≤ n * h₀ := by
    rw [height_eq_integral R hp]
    have h1 : IsHeightFn R fun v => archLog ((K + 1) ^ n) v + ∑ j, Ψ fun c => v (S.shift (σ j) c) :=
      (isHeightFn_archLog _).add (IsHeightFn.sum _ fun j _ => hΨ.comp (preserves_shift (σ j)))
    have h2 : mean R (fun v => Real.log (⨆ i, v (B p i))) ≤ mean R _ :=
      mean_mono (IsHeightFn.log_iSup _) h1 (.of_forall fun w => ?_)
    · refine h2.trans ?_
      rw [mean_add (isHeightFn_archLog _) (IsHeightFn.sum _ fun j _ =>
        hΨ.comp (preserves_shift (σ j))), mean_sum _ fun j _ => hΨ.comp (preserves_shift (σ j))]
      simp only [mean_comp hΨ (preserves_shift (σ _)), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have h3 := integral_archLog_le R (N := (K + 1) ^ n) (by positivity)
      rw [Nat.cast_pow, Real.log_pow] at h3
      change mean R (archLog ((K + 1) ^ n)) ≤ _ at h3
      rw [hh₀]
      linarith
    · have h3 := iSup_abv_pos (R.abv w) hp
      rw [Real.log_le_iff_le_exp h3, Real.exp_add, exp_archLog R w (by positivity)]
      refine ciSup_le fun i => ?_
      refine (abv_monoCoeff_le (R.abv w) (φ := φσ p.1)
        (Ψ := fun j => Ψ fun c => R.abv w (S.shift (σ j) c)) (fun j k s i => ?_) _ _ _).trans ?_
      · exact hφΨ ((R.abv w).comp (S.shift (σ j)).injective) k (p.1, s, i)
      · exact mul_le_mul_of_nonneg_right (archFactor_mono (Nat.pow_le_pow_left (by omega) n))
          (Real.exp_pos _).le
  obtain ⟨k, f, h1, h2, h3, h4, h5, h6⟩ := hsb.exists_kernel (a := a) (b := b) hBJ
    (by positivity : (0 : ℝ) ≤ n * h₀) hBh
  have hcard : (Fintype.card (Fin N × Exponents K n × U) : ℝ) ≤
      kernelSize (N * r + h₀) K r ε n := by
    have h7 : (Fintype.card U : ℝ) ≤ r * ((r : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4))) := by
      have h8 := card_unbalanced_le (n := n) hε hε1
        (T := Finset.univ.filter fun l : Fin n → Fin r => ¬ IsBalanced ε l)
        fun l hl => (Finset.mem_filter.1 hl).2
      rw [← Fintype.card_subtype, Fintype.card_fin] at h8
      exact h8
    have h9 : (Fintype.card (Exponents K n) : ℝ) ≤ (n + 1 : ℝ) ^ K := by
      exact_mod_cast card_exponents_le K n
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, kernelSize]
    push_cast
    have h10 : 0 ≤ (n + 1 : ℝ) ^ K * ((r : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4))) := by positivity
    calc (N : ℝ) * (Fintype.card (Exponents K n) * Fintype.card U)
        ≤ N * ((n + 1 : ℝ) ^ K * (r * ((r : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4))))) := by
          gcongr
      _ = N * r * ((n + 1 : ℝ) ^ K * ((r : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hh₀') h10
  have hrn : Fintype.card (Fin n → Fin r) = r ^ n := by simp
  rw [hrn] at h4 h5 h6
  refine ⟨k, f, h1, h2, h4, ?_, fun t l hl i => ?_, ?_⟩
  · have h7 : (r : ℝ) ^ n ≤ k + (Fintype.card (Fin N × Exponents K n × U) : ℝ) := by
      exact_mod_cast h5
    linarith
  · -- the conditions
    have hfix (j k) : S.shift (σ j) (x k) = x k := shift_eq_self_of_mem_zero h0.1 (hσ.fix j) (hx k)
    have h7 (i' : Fin n → Fin r) : (∏ j, S.shift (σ j) (q t)) *
        tpow (S.copyMatrix (μ' t) σ) l i' =
          ∑ ν, monomialVal x ν * monoCoeff (φσ t) ν l i' := by
      rw [← tpow_eq_sum_monomials x (φσ t), tpow_apply, tpow_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      change S.shift (σ j) (q t) * S.shift (σ j) (μ' t (l j) (i' j)) =
        ∑ k, x k * S.shift (σ j) (φ k (t, l j, i' j))
      rw [← map_mul, hxφ (t, l j, i' j), map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hfix]
    have h8 : ∏ j, S.shift (σ j) (q t) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => (map_ne_zero _).2 (hq0 t)
    refine (mul_eq_zero.1 (?_ : (∏ j, S.shift (σ j) (q t)) *
      (tpow (S.copyMatrix (μ' t) σ) * f) l i = 0)).resolve_left h8
    rw [Matrix.mul_apply, Finset.mul_sum]
    simp only [← mul_assoc, h7, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ν _ => ?_
    have h9 := congrFun (congrFun h3 (t, ν, ⟨l, hl⟩)) i
    rw [Matrix.mul_apply] at h9
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [mul_eq_zero]
    exact .inr h9
  · refine h6.trans ?_
    push_cast
    rw [Real.log_pow]
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    refine mul_le_mul hcard ?_ (by positivity) ((Nat.cast_nonneg _).trans hcard)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _)

end System

end P0160
