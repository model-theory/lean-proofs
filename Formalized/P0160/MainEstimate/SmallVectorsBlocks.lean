module

public import Formalized.P0160.MainEstimate.TupleBlocks

/-!
# Small vectors from a direct sum of blocks

There is one block for each column of `Y`. Its rows are those of `Y` multiplied by the entries of
a tuple. Assume that the heights of the tuples are nearly equal. Then, up to the same small error,
their contribution to the height of the maximal minors per column is accounted for by any one
nonzero slice of a small vector. The logarithm of the number of columns doubles.
-/

@[expose] public section

open P0102 MeasureTheory Matrix

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {ι κ α : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
  [Finite α] {Y : Matrix ι κ S.L} {w : κ → α → S.L}

/-- An upper bound for the height of the maximal minors of the direct sum. -/
theorem integral_wminor_tupleBlocks_le (R : S.H.Repr)
    (hY : ∃ f, (Y.submatrix f id).det ≠ 0) (hw : ∀ i, w i ≠ 0) :
    (∫ u, Real.log (wminor (R.abv u) (tupleBlocks w Y) (fun _ _ => 0)) ∂R.ν) ≤
      ∑ i, (Fintype.card κ * S.H.height (w i) +
        ∫ u, Real.log (wminor (R.abv u) Y (fun _ _ => 0)) ∂R.ν) := by
  obtain ⟨g, hg⟩ := exists_minor_tupleBlocks hY hw
  obtain ⟨f, hf⟩ := hY
  have h1 := (isHeightFn_log_wminor (R := R) (fun _ => IsHeightFn.zero) Y).integrable_abv
  have h2 (i) := ((IsHeightFn.log_iSup (R := R) (w i)).integrable_abv.const_mul
    (Fintype.card κ : ℝ)).add h1
  let F (i : κ) (u : R.Ω) := Fintype.card κ * Real.log (⨆ q, R.abv u (w i q)) +
    Real.log (wminor (R.abv u) Y (fun _ _ => 0))
  have h3 (i) : Integrable (F i) R.ν := h2 i
  refine le_trans (b := ∫ u, ∑ i, F i u ∂R.ν) ?_ ?_
  · refine integral_mono (isHeightFn_log_wminor
      (fun _ => IsHeightFn.zero) _).integrable_abv
      (integrable_finsetSum _ fun i _ => h3 i) fun u => ?_
    have h4 (i) : 0 < ⨆ q, R.abv u (w i q) := iSup_abv_pos _ (hw i)
    have h5 : 0 < wminor (R.abv u) Y (fun _ _ => 0) := wminor_pos _ hf
    refine (Real.log_le_log (wminor_pos _ hg) (wminor_tupleBlocks_le _ w Y)).trans_eq ?_
    rw [Real.log_prod fun i _ => (mul_pos (pow_pos (h4 i) _) h5).ne']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_mul (pow_pos (h4 i) _).ne' h5.ne', Real.log_pow]
  · rw [integral_finsetSum _ fun i _ => h3 i]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by
      unfold F
      rw [integral_add ((IsHeightFn.log_iSup (w i)).integrable_abv.const_mul _) h1,
        integral_const_mul, height_eq_integral R (hw i)])

/-- The norm of the entire tensor product pays at least the heights of all the tuples along
any specified nonzero slice. -/
theorem le_integral_wnorm_tupleBlocks [Nonempty κ] [Countable S.L] (R : S.H.Repr)
    (hY : ∃ f, (Y.submatrix f id).det ≠ 0) (hw : ∀ i, w i ≠ 0)
    {n : ℕ} (σ : Fin n → ℚ ↪o ℚ) (x : (Fin n → κ × κ) → S.L) (i : Fin n → κ)
    (hx : (fun k : Fin n → κ => x fun j => (i j, k j)) ≠ 0) :
    (∑ j, S.H.height (w (i j))) +
      (∫ u, Real.log (wnorm (R.abv u) (tpow (S.copyMatrix Y σ)) (fun _ _ => 0)
        fun k => x fun j => (i j, k j)) ∂R.ν) ≤
      ∫ u, Real.log (wnorm (R.abv u) (tpow (S.copyMatrix (tupleBlocks w Y) σ))
        (fun _ _ => 0) x) ∂R.ν := by
  let d (j : Fin n) (b : κ) (q : α) := S.shift (σ j) (w b q)
  have hcopy : S.copyMatrix (tupleBlocks w Y) σ =
      fun j => tupleBlocks (d j) (S.copyMatrix Y σ j) := by
    funext j
    ext s l
    by_cases h : s.1 = l.1 <;> simp [copyMatrix, tupleBlocks, d, h]
  let F (j : Fin n) (u : R.Ω) := Real.log (⨆ q, R.abv u (d j (i j) q))
  have h1 (j) : Integrable (F j) R.ν := (IsHeightFn.log_iSup (d j (i j))).integrable_abv
  have h2 : (∑ j, S.H.height (w (i j))) = ∫ u, ∑ j, F j u ∂R.ν := by
    rw [integral_finsetSum _ fun j _ => h1 j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [height_eq_integral R (hw (i j))]
    exact ((IsHeightFn.log_iSup (R := R) (w (i j))).integral_comp (preserves_shift (σ j))).symm
  let z := fun k : Fin n → κ => x fun j => (i j, k j)
  have h3 := (isHeightFn_log_wnorm (R := R) (fun _ => IsHeightFn.zero)
    (tpow (S.copyMatrix Y σ)) z).integrable_abv
  have h4 := integrable_finsetSum Finset.univ fun j _ => h1 j
  rw [h2, ← integral_add h4 h3, hcopy]
  refine integral_mono (h4.add h3) (isHeightFn_log_wnorm
    (fun _ => IsHeightFn.zero) _ _).integrable_abv fun u => ?_
  have hd (j) : 0 < ⨆ q, R.abv u (d j (i j) q) :=
    iSup_abv_pos ((R.abv u).comp (S.shift (σ j)).injective) (hw (i j))
  have hz : 0 < wnorm (R.abv u) (tpow (S.copyMatrix Y σ)) (fun _ _ => 0) z :=
    wnorm_pos _ (tpow_mulVec_ne_zero (exists_minor_copyMatrix hY σ) hx)
  obtain ⟨q, -⟩ := Function.ne_iff.1 (hw (Classical.arbitrary κ))
  have : Nonempty α := ⟨q⟩
  refine le_trans (le_of_eq ?_) (Real.log_le_log (mul_pos
    (Finset.prod_pos fun j _ => hd j) hz) (le_wnorm_tupleBlocks _ d _ x i))
  rw [Real.log_mul (Finset.prod_pos fun j _ => hd j).ne' hz.ne',
    Real.log_prod fun j _ => (hd j).ne']

/-- Divide by the number of columns in each matrix. Only the upper bound on the heights is
needed for the minors. -/
theorem mean_wminor_tupleBlocks_le [Nonempty κ] (R : S.H.Repr)
    (hY : ∃ f, (Y.submatrix f id).det ≠ 0) (hw : ∀ i, w i ≠ 0)
    {H : ℝ} (hH : ∀ i, S.H.height (w i) ≤ H) :
    (∫ u, Real.log (wminor (R.abv u) (tupleBlocks w Y) (fun _ _ => 0)) ∂R.ν) /
      Fintype.card (κ × κ) ≤ H +
        (∫ u, Real.log (wminor (R.abv u) Y (fun _ _ => 0)) ∂R.ν) / Fintype.card κ := by
  have hr : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  let I := ∫ u, Real.log (wminor (R.abv u) Y (fun _ _ => 0)) ∂R.ν
  rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (mul_pos hr hr)]
  refine (integral_wminor_tupleBlocks_le R hY hw).trans ?_
  refine le_trans (b := ∑ _ : κ, ((Fintype.card κ : ℝ) * H + I)) ?_ ?_
  · exact Finset.sum_le_sum fun i _ => add_le_add_left (mul_le_mul_of_nonneg_left (hH i) hr.le) I
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold I
    exact le_of_eq (by field_simp)

variable {R : S.H.Repr} {a b : ℚ} {E : Subfield S.L} {C : ℝ} {P : Finset ℚ}

omit [Finite ι] [Fintype κ] [DecidableEq κ] [Finite α] in
theorem copyWeight_zero {μ : Type*} {n : ℕ} (σ : Fin n → ℚ ↪o ℚ) :
    S.copyWeight (fun (_ : μ) _ => 0) σ = fun _ _ => 0 := by
  funext s v
  simp [copyWeight]

/-- **Returning from the direct sum.** It suffices to make the heights of the tuples arbitrarily
close to one another. The tuples and the common reference height may depend on the precision. -/
theorem HasSmall.of_tupleBlocks [Countable S.L] [Nonempty κ]
    (hY : ∃ f, (Y.submatrix f id).det ≠ 0)
    (h : ∀ δ > (0 : ℝ), ∃ (w : κ → α → S.L) (H : ℝ), (∀ i, w i ≠ 0) ∧
      (∀ i, H ≤ S.H.height (w i)) ∧ (∀ i, S.H.height (w i) ≤ H + δ) ∧
        HasSmall R a b E P C (tupleBlocks w Y) fun _ _ => 0) :
    HasSmall R a b E P (2 * C) Y fun _ _ => 0 := by
  intro η hη
  obtain ⟨w, H, hw, hL, hU, hs⟩ := h (η / 2) (half_pos hη)
  obtain ⟨n, σ, x, hn, hσ, hx, hxE, hle⟩ := hs (η / 2) (half_pos hη)
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
  let i (j) := (p j).1
  let z := fun k : Fin n → κ => x fun j => (i j, k j)
  have hz : z ≠ 0 := Function.ne_iff.2 ⟨fun j => (p j).2, hp⟩
  refine ⟨n, σ, z, hn, hσ, hz, fun k => hxE _, ?_⟩
  rw [copyWeight_zero] at hle ⊢
  have h1 : n * H ≤ ∑ j, S.H.height (w (i j)) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hL (i j))
  have h2 := le_integral_wnorm_tupleBlocks R hY hw σ x i hz
  have h3 := mean_wminor_tupleBlocks_le R hY hw hU
  have h4 := hle.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left h3 _) _) (Nat.cast_nonneg n))
  have hr : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hr.ne' hr.ne'] at h4
  linarith

end P0160.System
