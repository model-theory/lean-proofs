module

public import Formalized.P0160.MainEstimate.LocalBases
public import Formalized.P0160.MainEstimate.Tensor
public import Formalized.P0160.MainEstimate.Words

/-!
# Good vectors in a tensor product at one place

Let `v` be an absolute value of a field, and let `Y j`, for `j < n`, be matrices with `r`
independent columns. Let `N j` be the logarithm of the largest minor of `Y j`, and let the entries
of `Y j` have an absolute value of at most `exp (S j)`. The norm
`x ↦ |(Y 0 ⊗ … ⊗ Y (n - 1)) x|` on the vectors with `r ^ n` coordinates can be as large as
`exp (∑ j, S j) * |x|`. But if `x` satisfies few linear conditions, at most
`r ^ n * exp (- ε ^ 2 * n / 4)` of them, then it is at most
`exp (∑ j, N j / r + ε * n * G + …) * |x|` (`P0160.exists_conditions`). Here `G` is a bound for the
deviation `P0160.dev` of the single factors; the factors with a larger deviation contribute
additional terms.

The conditions say that the coordinates of `x` with respect to the tensor products of adapted bases
vanish for all words that are far from the mean.
-/

@[expose] public section

open Matrix

namespace P0160

variable {𝕜 : Type*} [Field 𝕜] {v : AbsoluteValue 𝕜 ℝ}

/-- A bound for the deviation of the values of an adapted basis from their mean, for a matrix with
`r` columns whose entries have logarithms of at most `S` and whose largest minor has the logarithm
`N`. -/
noncomputable def dev (v : AbsoluteValue 𝕜 ℝ) (r : ℕ) (S N : ℝ) : ℝ :=
  r * (S + Real.log (archFactor v (r ^ 3))) - N + Real.log (archFactor v r.factorial)

/-- The deviation, where values of at most `G` are replaced by `0`. -/
noncomputable def excess (G t : ℝ) : ℝ := if t ≤ G then 0 else t

theorem abs_sub_mean_le {r : ℕ} (hr : 0 < r) {β : Fin r → ℝ} {U : ℝ} (hU : ∀ i, β i ≤ U)
    (i : Fin r) : |β i - (∑ k, β k) / r| ≤ r * U - ∑ k, β k := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : ∑ k, β k ≤ r * U := by
    refine (Finset.sum_le_card_nsmul _ _ U fun k _ => hU k).trans_eq (by simp)
  have h2 : ∑ k, β k ≤ β i + (r - 1) * U := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h3 := Finset.sum_le_card_nsmul (Finset.univ.erase i) β U fun k _ => hU k
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pred hr] at h3
    linarith
  have h3 : (∑ k, β k) / r ≤ U := by
    rw [div_le_iff₀ hr']
    linarith
  have h4 : ∑ k, β k - (∑ k, β k) / r ≤ r * U - U := by
    have h5 : ∑ k, β k - (∑ k, β k) / r = (r - 1) * ((∑ k, β k) / r) := by
      field_simp
    have h6 : r * U - U = (r - 1) * U := by ring
    rw [h5, h6]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  rw [abs_le]
  constructor
  · linarith
  · have h5 := hU i
    linarith

/-- **Good vectors.** See the explanation at the head of the file. -/
theorem exists_conditions (hv : HasLocalBases v) {n m r : ℕ} (hr : 0 < r)
    (Y : Fin n → Matrix (Fin m) (Fin r) 𝕜) {S N : Fin n → ℝ}
    (hS : ∀ j s i, v (Y j s i) ≤ Real.exp (S j))
    (hN : ∀ j f, v ((Y j).submatrix f id).det ≤ Real.exp (N j))
    (hN' : ∀ j, ∃ f, v ((Y j).submatrix f id).det = Real.exp (N j)) {G ε : ℝ} (hG : 0 ≤ G)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ (d : ℕ) (B : Matrix (Fin d) (Fin n → Fin r) 𝕜),
      (d : ℝ) ≤ (r : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4)) ∧
        ∀ x : (Fin n → Fin r) → 𝕜, (∀ i, v (x i) ≤ 1) → B *ᵥ x = 0 →
          ∀ s, v ((tpow Y *ᵥ x) s) ≤ archFactor v (r ^ n * r ^ n * r ^ n) *
            Real.exp (∑ j, N j / r + ε * n * G + ∑ j, excess G (dev v r (S j) (N j))) := by
  classical
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  choose g hg using hN'
  have hg0 (j) : ((Y j).submatrix (g j) id).det ≠ 0 := fun h => by
    have := hg j
    rw [h, map_zero] at this
    exact (Real.exp_pos _).ne this
  choose μ μ' D f h1 h2 h3 h4 h5 h6 h7 h8 using fun j => hv.adapted m r (Y j) ⟨g j, hg0 j⟩
  let β (j : Fin n) (i : Fin r) : ℝ := Real.log (D j i)
  have hβ (j i) : Real.exp (β j i) = D j i := Real.exp_log (h5 j i)
  let U (j : Fin n) : ℝ := S j + Real.log (archFactor v (r ^ 3))
  have hU (j i) : β j i ≤ U j := by
    have h9 := h7 j _ (hS j) i
    rw [← Real.exp_le_exp, hβ, Real.exp_add, Real.exp_log (archFactor_pos (by positivity)),
      mul_comm]
    exact h9
  have hsum (j) : ∑ i, β j i ≤ N j + Real.log (archFactor v (r ^ r)) := by
    rw [← Real.exp_le_exp, Real.exp_sum, Real.exp_add,
      Real.exp_log (archFactor_pos (by positivity)), mul_comm]
    simp only [hβ]
    exact (h8 j).trans (mul_le_mul_of_nonneg_left (hN j _) (archFactor_nonneg _))
  have hsum' (j) : N j - Real.log (archFactor v r.factorial) ≤ ∑ i, β j i := by
    rw [sub_le_iff_le_add, ← Real.exp_le_exp, ← hg j, Real.exp_add, Real.exp_sum,
      Real.exp_log (archFactor_pos (Nat.factorial_pos r))]
    have h9 : ((Y j).submatrix (g j) id).det * (μ j).det =
        ((Y j * μ j).submatrix (g j) id).det := by
      rw [← det_mul]
      rfl
    have h10 := abv_det_le_prod (v := v) (A := (Y j * μ j).submatrix (g j) id) (B := D j)
      fun s c => h6 j (g j s) c
    rw [← h9, map_mul, h4 j, mul_one, Fintype.card_fin] at h10
    simp only [hβ]
    rw [mul_comm]
    exact h10
  let mean (j : Fin n) : ℝ := (∑ i, β j i) / r
  have hdev (j i) : |β j i - mean j| ≤ dev v r (S j) (N j) := by
    refine (abs_sub_mean_le hr (hU j) i).trans ?_
    have := hsum' j
    simp only [dev, U]
    linarith
  -- the normalized deviations
  let a (j : Fin n) (i : Fin r) : ℝ :=
    if dev v r (S j) (N j) ≤ G then (β j i - mean j) / G else 0
  have ha0 (j) : ∑ i, a j i = 0 := by
    simp only [a]
    split_ifs
    · rw [← Finset.sum_div, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
      rw [mul_div_cancel₀ _ hr'.ne', sub_self, zero_div]
    · simp
  have ha1 (j i) : |a j i| ≤ 1 := by
    simp only [a]
    split_ifs with h
    · rw [abs_div, abs_of_nonneg hG]
      exact div_le_one_of_le₀ ((hdev j i).trans h) hG
    · simp
  have ha2 (j i) : β j i ≤ mean j + G * a j i + excess G (dev v r (S j) (N j)) := by
    have h9 := hdev j i
    simp only [a, excess]
    split_ifs with h
    · rcases hG.eq_or_lt with h0 | h0
      · rw [← h0] at h ⊢
        have := (abs_nonneg _).trans h9
        have h10 : |β j i - mean j| ≤ 0 := h9.trans h
        have h11 := abs_nonpos_iff.1 h10
        simp only [div_zero, mul_zero, add_zero]
        linarith
      · rw [mul_div_cancel₀ _ h0.ne']
        linarith
    · have := (abs_le.1 h9).2
      simp only [mul_zero, add_zero]
      linarith
  -- the conditions
  let T := Finset.univ.filter fun l : Fin n → Fin r => ε * n ≤ ∑ j, a j (l j)
  let E := T.equivFin
  refine ⟨T.card, (tpow μ').submatrix (fun k => (E.symm k : Fin n → Fin r)) id, ?_, ?_⟩
  · simpa using card_words_le ha0 ha1 hε hε1
  intro x hx hBx s
  set y := tpow μ' *ᵥ x with hy
  have hyT (l) (hl : l ∈ T) : y l = 0 := by
    have h9 := congrFun hBx (E ⟨l, hl⟩)
    simpa [Matrix.mulVec, hy] using h9
  have hint (l i) : v (tpow μ' l i) ≤ 1 := by
    rw [tpow_apply, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun j _ => h3 j _ _
  have hyb (l) : v (y l) ≤ archFactor v (r ^ n) := by
    have h9 := abv_dotProduct_le (v := v) zero_le_one zero_le_one (hint l) hx
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_one, mul_one] at h9
    exact h9
  have hYx : tpow Y *ᵥ x = tpow (fun j => Y j * μ j) *ᵥ y := by
    rw [hy, Matrix.mulVec_mulVec, ← tpow_mul]
    congr 2
    funext j
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [hYx]
  set X : ℝ := ∑ j, N j / r + ε * n * G + ∑ j, excess G (dev v r (S j) (N j)) with hX
  have hterm (l) : v (tpow (fun j => Y j * μ j) s l * y l) ≤
      archFactor v (r ^ n) * Real.exp X * archFactor v (r ^ n) := by
    by_cases hl : l ∈ T
    · rw [hyT l hl, mul_zero, map_zero]
      have := archFactor_nonneg (v := v) (r ^ n)
      positivity
    rw [map_mul]
    refine mul_le_mul ?_ (hyb l) (v.nonneg _) (mul_nonneg (archFactor_nonneg _)
      (Real.exp_pos _).le)
    rw [tpow_apply, map_prod]
    calc ∏ j, v ((Y j * μ j) (s j) (l j)) ≤ ∏ j, Real.exp (β j (l j)) :=
          Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => by
            rw [hβ]
            exact h6 j _ _
      _ = Real.exp (∑ j, β j (l j)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (Real.log (archFactor v (r ^ n)) + X) := by
          refine Real.exp_le_exp.2 ?_
          have h9 : ∑ j, β j (l j) ≤
              ∑ j, (mean j + G * a j (l j) + excess G (dev v r (S j) (N j))) :=
            Finset.sum_le_sum fun j _ => ha2 j (l j)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h9
          have h10 : ∑ j, a j (l j) ≤ ε * n := by
            by_contra! h
            exact hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.le⟩)
          have h11 := mul_le_mul_of_nonneg_left h10 hG
          have h12 : ∑ j, mean j ≤ ∑ j, N j / r + Real.log (archFactor v (r ^ n)) := by
            have h13 (j) : mean j ≤ N j / r + Real.log (archFactor v r) := by
              simp only [mean]
              rw [div_le_iff₀ hr', add_mul, div_mul_cancel₀ _ hr'.ne']
              have := hsum j
              rw [archFactor_pow, Real.log_pow] at this
              linarith
            refine (Finset.sum_le_sum fun j _ => h13 j).trans_eq ?_
            rw [Finset.sum_add_distrib, archFactor_pow, Real.log_pow]
            simp
          rw [hX]
          linarith
      _ = _ := by rw [Real.exp_add, Real.exp_log (archFactor_pos (by positivity))]
  have h9 := abv_sum_le_archFactor (v := v) Finset.univ
    (by have := archFactor_nonneg (v := v) (r ^ n); positivity) fun l _ => hterm l
  refine (le_of_eq ?_).trans (h9.trans_eq ?_)
  · rfl
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, archFactor_mul,
      archFactor_mul]
    ring

end P0160
