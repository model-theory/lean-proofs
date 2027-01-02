module

public import Formalized.P0160.FamilyMatrix
public import Formalized.P0160.KernelEntry
public import Formalized.P0160.Positions
public import Formalized.P0160.TrivialPlaces

/-!
# The determinant at a place

Let `P j` and `Q t` be the points of a plane curve over a subfield `k` that belong to the rows and
to the columns of the matrix `P0160.Kernel.matrix`. We estimate its determinant at one place.

* At every place the logarithm of the determinant is bounded by `N (∑ log F(Q) - ∑ log F(P))`, where
  `F` is the largest absolute value of the numbers `f i`, by a sum of costs that belong to one point
  each, and by the contribution of pairs of points `P`, `Q` that are close to each other
  (`P0160.lg_det_le`).
* Suppose that all points have coordinates of absolute value at most `1`, that the place is trivial
  on `k`, and that no point `P` is close to a point `Q`. If two points that belong to rows, or two
  points that belong to columns, are close to each other, then the determinant is small
  (`P0160.lg_det_le_of_dist_rows` and `P0160.lg_det_le_of_dist_cols`).
-/

@[expose] public section

open MvPolynomial P0102 Function

universe w

namespace P0160

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L} (R : H.Repr) {k : Subfield L}
  {G : MvPolynomial (Fin 2) k} {ι : Type} [Fintype ι] (𝔎 : Kernel L G)
  (f : ι → MvPolynomial (Fin 2) k)

/-! ### Distances, sizes and costs -/

/-- The distance of two points for the absolute value `w`. -/
noncomputable def ptDist (P Q : Fin 2 → L) (w : R.Ω) : ℝ :=
  max (R.abv w (P 0 - Q 0)) (R.abv w (P 1 - Q 1))

theorem ptDist_comm (P Q : Fin 2 → L) (w : R.Ω) : ptDist R P Q w = ptDist R Q P w := by
  rw [ptDist, ptDist, AbsoluteValue.map_sub, (R.abv w).map_sub (P 1)]

theorem abv_le_ptDist (P Q : Fin 2 → L) (w : R.Ω) (k : Fin 2) :
    R.abv w (P k - Q k) ≤ ptDist R P Q w := by
  fin_cases k
  exacts [le_max_left _ _, le_max_right _ _]

theorem ptDist_lt_one_iff {P Q : Fin 2 → L} {w : R.Ω} :
    ptDist R P Q w < 1 ↔ ∀ k, R.abv w (P k - Q k) < 1 := by
  rw [ptDist, max_lt_iff, Fin.forall_fin_two]

theorem ptDist_lt_one_trans {P Q Q' : Fin 2 → L} {w : R.Ω} (hw : IsNonarchimedean (R.abv w))
    (h : ptDist R P Q w < 1) (h' : ptDist R Q Q' w < 1) : ptDist R P Q' w < 1 := by
  rw [ptDist_lt_one_iff] at h h' ⊢
  intro k
  rw [← sub_add_sub_cancel _ (Q k)]
  exact (hw _ _).trans_lt (max_lt (h k) (h' k))

theorem ptDist_pos {P Q : Fin 2 → L} (h : P 0 ≠ Q 0) (w : R.Ω) : 0 < ptDist R P Q w :=
  ((R.abv w).pos (sub_ne_zero.2 h)).trans_le (le_max_left _ _)

/-- An upper bound for the logarithms of the coordinates of a copy of the point. -/
noncomputable def ptSize (P : Fin 2 → L) (w : R.Ω) : ℝ :=
  max 0 (lg R w (P 0)) + max 0 (lg R w (P 1))

/-- The logarithm of the largest absolute value of the numbers `f i` at a copy of the point. -/
noncomputable def ptLogMax (P : Fin 2 → L) (w : R.Ω) : ℝ :=
  Real.log (⨆ i, R.abv w (aeval (P) (f i)))

/-- The cost of a position. -/
noncomputable def ptCost (B : ℕ) (P : Fin 2 → L) (w : R.Ω) : ℝ :=
  polySize R 𝔎.g₀ w + polySize R 𝔎.g₁ w +
    (𝔎.g₀.totalDegree + 𝔎.g₁.totalDegree + 2 * B) * ptSize R P w + |ptLogMax R f P w|

/-- The number `log⁺ (1 / δ)`, where `δ` is the distance of two copies of the point. -/
noncomputable def ptNear (P Q : Fin 2 → L) (w : R.Ω) : ℝ := max 0 (-Real.log (ptDist R P Q w))

theorem ptNear_nonneg (P Q : Fin 2 → L) (w : R.Ω) : 0 ≤ ptNear R P Q w := le_max_left _ _

theorem ptNear_comm (P Q : Fin 2 → L) (w : R.Ω) : ptNear R P Q w = ptNear R Q P w := by
  rw [ptNear, ptNear, ptDist_comm]

theorem ptSize_nonneg (P : Fin 2 → L) (w : R.Ω) : 0 ≤ ptSize R P w :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

theorem abv_pt_le (P : Fin 2 → L) (w : R.Ω) (k : Fin 2) :
    R.abv w (P k) ≤ Real.exp (ptSize R P w) := by
  refine (abv_le_exp_max R w _).trans (Real.exp_le_exp.2 ?_)
  fin_cases k
  exacts [le_add_of_nonneg_right (le_max_left _ _), le_add_of_nonneg_left (le_max_left _ _)]

omit [Fintype ι] in
theorem ptCost_nonneg (B : ℕ) (P : Fin 2 → L) (w : R.Ω) : 0 ≤ ptCost R 𝔎 f B P w := by
  have h1 := polySize_nonneg (R := R) 𝔎.g₀ w
  have h2 := polySize_nonneg (R := R) 𝔎.g₁ w
  have h3 := ptSize_nonneg R P w
  rw [ptCost]
  positivity

/-! ### The entries of the matrix -/

/-- The value of a polynomial in two points. -/
theorem abv_aeval_sumElim_le (Ψ : MvPolynomial (Fin 2 ⊕ Fin 2) (k)) (P Q : Fin 2 → L)
    (w : R.Ω) : R.abv w (aeval (Sum.elim (P) (Q)) Ψ) ≤
      Real.exp (polySize R Ψ w +
        Ψ.totalDegree * (ptSize R P w + ptSize R Q w)) := by
  have h1 := ptSize_nonneg R P w
  have h2 := ptSize_nonneg R Q w
  refine abv_aeval_le R w Ψ (add_nonneg h1 h2) fun t => ?_
  rcases t with k | k
  · exact (abv_pt_le R P w k).trans (Real.exp_le_exp.2 (le_add_of_nonneg_right h2))
  · exact (abv_pt_le R Q w k).trans (Real.exp_le_exp.2 (le_add_of_nonneg_left h1))

omit [Fintype ι] in
theorem abv_kappa_le (B : ℕ) {P Q : Fin 2 → L} (hp : aeval (P) G = 0)
    (hq : aeval (Q) G = 0) (hpq : P 0 ≠ Q 0) (w : R.Ω) :
    R.abv w (𝔎.kappa (P) (Q)) ≤
      Real.exp (ptCost R 𝔎 f B P w + ptCost R 𝔎 f B Q w + ptNear R P Q w) := by
  have h1 := ptSize_nonneg R P w
  have h2 := ptSize_nonneg R Q w
  have h3 := polySize_nonneg (R := R) 𝔎.g₀ w
  have h4 := polySize_nonneg (R := R) 𝔎.g₁ w
  have h5 := abs_nonneg (ptLogMax R f P w)
  have h6 := abs_nonneg (ptLogMax R f Q w)
  set E := Real.exp (ptCost R 𝔎 f B P w + ptCost R 𝔎 f B Q w) with hE
  have hg₀ : R.abv w (aeval (Sum.elim (P) (Q)) 𝔎.g₀) ≤ E := by
    refine (abv_aeval_sumElim_le R 𝔎.g₀ P Q w).trans (Real.exp_le_exp.2 ?_)
    rw [ptCost, ptCost]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) 𝔎.g₁.totalDegree) h1,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) 𝔎.g₁.totalDegree) h2,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) B) h1, mul_nonneg (Nat.cast_nonneg (α := ℝ) B) h2]
  have hg₁ : R.abv w (aeval (Sum.elim (P) (Q)) 𝔎.g₁) ≤ E := by
    refine (abv_aeval_sumElim_le R 𝔎.g₁ P Q w).trans (Real.exp_le_exp.2 ?_)
    rw [ptCost, ptCost]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) 𝔎.g₀.totalDegree) h1,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) 𝔎.g₀.totalDegree) h2,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) B) h1, mul_nonneg (Nat.cast_nonneg (α := ℝ) B) h2]
  rw [← Kernel.sub_mul_kappa hpq, map_mul] at hg₁
  rw [← Kernel.sub_mul_kappa' hp hq hpq, map_mul] at hg₀
  have hd : 0 < ptDist R P Q w :=
    ((R.abv w).pos (sub_ne_zero.2 hpq)).trans_le (abv_le_ptDist R P Q w 0)
  have h7 : ptDist R P Q w * R.abv w (𝔎.kappa (P) (Q)) ≤ E := by
    rcases max_choice (R.abv w (P 0 - Q 0)) (R.abv w (P 1 - Q 1)) with h | h
    · rw [ptDist, h]
      exact hg₁
    · rw [ptDist, h]
      exact hg₀
  have h8 : Real.exp (-Real.log (ptDist R P Q w)) * ptDist R P Q w = 1 := by
    rw [Real.exp_neg, Real.exp_log hd, inv_mul_cancel₀ hd.ne']
  rw [Real.exp_add, ← hE]
  have h9 : R.abv w (𝔎.kappa (P) (Q)) = ptDist R P Q w *
      R.abv w (𝔎.kappa (P) (Q)) * Real.exp (-Real.log (ptDist R P Q w)) := by
    linear_combination (-R.abv w (𝔎.kappa (P) (Q))) * h8
  rw [h9]
  exact mul_le_mul h7 (Real.exp_le_exp.2 (le_max_right _ _)) (Real.exp_pos _).le
    (Real.exp_pos _).le

theorem abv_aeval_le_logMax (i : ι) (Q : Fin 2 → L) (w : R.Ω) :
    R.abv w (aeval (Q) (f i)) ≤ Real.exp (ptLogMax R f Q w) :=
  (le_ciSup (Set.finite_range fun i => R.abv w (aeval (Q) (f i))).bddAbove i).trans
    (Real.le_exp_log _)

theorem abv_entry_le (N B : ℕ) {P Q : Fin 2 → L} (hp : aeval (P) G = 0)
    (hq : aeval (Q) G = 0) (hpq : P 0 ≠ Q 0) {w : R.Ω} {i : ι}
    (hi : R.abv w (aeval (P) (f i)) = Real.exp (ptLogMax R f P w)) :
    R.abv w (𝔎.entry f N (P) i (Q)) ≤ Real.exp (N * ptLogMax R f Q w -
      N * ptLogMax R f P w + ptCost R 𝔎 f B P w + ptCost R 𝔎 f B Q w + ptNear R P Q w) := by
  rw [Kernel.entry, map_mul, map_div₀, map_pow, map_pow, hi]
  have h1 : Real.exp (N * ptLogMax R f Q w - N * ptLogMax R f P w + ptCost R 𝔎 f B P w +
      ptCost R 𝔎 f B Q w + ptNear R P Q w) =
        Real.exp (ptLogMax R f Q w) ^ N / Real.exp (ptLogMax R f P w) ^ N *
          Real.exp (ptCost R 𝔎 f B P w + ptCost R 𝔎 f B Q w + ptNear R P Q w) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  rw [h1]
  refine mul_le_mul ?_ (abv_kappa_le R 𝔎 f B hp hq hpq w) ((R.abv w).nonneg _) (by positivity)
  gcongr
  exact abv_aeval_le_logMax R f i Q w

theorem abv_regular_le {N B : ℕ} (ξ : (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1)) (Q : Fin 2 → L)
    (w : R.Ω) : R.abv w (Kernel.regular f N B ξ (Q)) ≤
      Real.exp (N * ptLogMax R f Q w + ptCost R 𝔎 f B Q w) := by
  have h1 := ptSize_nonneg R Q w
  have h3 := polySize_nonneg (R := R) 𝔎.g₀ w
  have h4 := polySize_nonneg (R := R) 𝔎.g₁ w
  have h5 := neg_abs_le (ptLogMax R f Q w)
  have hm := ξ.2.1.isLt
  have hN : (1 : ℝ) + (ξ.2.1 : ℕ) + (N - 1 - ξ.2.1 : ℕ) = N := by
    have : 1 + (ξ.2.1 : ℕ) + (N - 1 - ξ.2.1) = N := by lia
    exact_mod_cast this
  have h6 : ((ξ.2.2.1 : ℕ) : ℝ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.1 ξ.2.2.1.isLt
  have h7 : ((ξ.2.2.2 : ℕ) : ℝ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.1 ξ.2.2.2.isLt
  rw [Kernel.regular, boxMonomial, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  calc _ ≤ Real.exp (ptLogMax R f Q w) ^ (ξ.2.1 : ℕ) *
        Real.exp (ptLogMax R f Q w) ^ (N - 1 - ξ.2.1) *
          (Real.exp (ptSize R Q w) ^ (ξ.2.2.1 : ℕ) *
            Real.exp (ptSize R Q w) ^ (ξ.2.2.2 : ℕ)) := by
        gcongr
        exacts [abv_aeval_le_logMax R f _ Q w, abv_aeval_le_logMax R f _ Q w, abv_pt_le R Q w 0,
          abv_pt_le R Q w 1]
    _ = Real.exp ((ξ.2.1 : ℕ) * ptLogMax R f Q w + (N - 1 - ξ.2.1 : ℕ) * ptLogMax R f Q w +
          ((ξ.2.2.1 : ℕ) * ptSize R Q w + (ξ.2.2.2 : ℕ) * ptSize R Q w)) := by
        simp only [Real.exp_add, Real.exp_natCast_mul]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [ptCost, ← hN]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) 𝔎.g₁.totalDegree) h1,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) 𝔎.g₀.totalDegree) h1]

/-! ### The estimate at every place -/

section Matrix

variable {J κ : Type*} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] {N B : ℕ}
  {P : J → Fin 2 → L} {ξ : κ → (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1)}
  {Q : J ⊕ κ → Fin 2 → L} {δ : L}

/-- An upper bound for the determinant at a place. The number `U` has to bound the contribution of
the pairs of points that are close to each other. -/
theorem lg_det_le (hδ : δ ≠ 0) (hdet : ∀ i : J → ι, (∀ j, aeval (P j) (f (i j)) ≠ 0) →
      (𝔎.matrix f N B P i ξ Q).det = δ)
    (hp : ∀ j, aeval (P j) G = 0) (hq : ∀ t, aeval (Q t) G = 0)
    (hpq : ∀ j t, P j 0 ≠ Q t 0) (hf : ∀ j, ∃ i, aeval (P j) (f i) ≠ 0)
    (w : R.Ω) {U : ℝ}
    (hU : ∀ τ : J → J ⊕ κ, Injective τ → ∑ j, ptNear R (P j) (Q (τ j)) w ≤ U) :
    lg R w δ ≤ N * (∑ t, ptLogMax R f (Q t) w - ∑ j, ptLogMax R f (P j) w) +
      ∑ t, ptCost R 𝔎 f B (Q t) w + ∑ j, ptCost R 𝔎 f B (P j) w + U +
        Real.logb 2 (Fintype.card (J ⊕ κ)).factorial * two R w := by
  -- in every row the index `i` with the largest absolute value
  have h1 (j : J) : ∃ i, aeval (P j) (f i) ≠ 0 ∧
      R.abv w (aeval (P j) (f i)) = Real.exp (ptLogMax R f (P j) w) := by
    obtain ⟨i₀, hi₀⟩ := hf j
    have : Nonempty ι := ⟨i₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => R.abv w (aeval (P j) (f i))
    have h2 : 0 < R.abv w (aeval (P j) (f i)) := ((R.abv w).pos hi₀).trans_le (hi i₀)
    have h3 : ⨆ i, R.abv w (aeval (P j) (f i)) = R.abv w (aeval (P j) (f i)) :=
      le_antisymm (ciSup_le hi)
        (le_ciSup (Set.finite_range fun i => R.abv w (aeval (P j) (f i))).bddAbove i)
    exact ⟨i, (R.abv w).pos_iff.1 h2, by rw [ptLogMax, h3, Real.exp_log h2]⟩
  choose i hi hi' using h1
  rw [← hdet i hi]
  have hδ' := hδ
  rw [← hdet i hi] at hδ'
  rw [← Real.exp_le_exp, exp_lg R w hδ']
  refine abv_det_le R w _ fun σ => ?_
  let E (s t : J ⊕ κ) : ℝ := N * ptLogMax R f (Q t) w + ptCost R 𝔎 f B (Q t) w +
    Sum.elim (fun j => -(N * ptLogMax R f (P j) w) + ptCost R 𝔎 f B (P j) w +
      ptNear R (P j) (Q t) w) (fun _ => 0) s
  have h2 (s t : J ⊕ κ) : R.abv w (𝔎.matrix f N B P i ξ Q s t) ≤ Real.exp (E s t) := by
    rcases s with j | k
    · refine (abv_entry_le R 𝔎 f N B (hp j) (hq t) (hpq j t) (hi' j)).trans (le_of_eq ?_)
      simp only [E, Sum.elim_inl]
      congr 1
      ring
    · refine (abv_regular_le R 𝔎 f (ξ k) (Q t) w).trans (le_of_eq ?_)
      simp only [E, Sum.elim_inr, add_zero]
  calc ∏ t, R.abv w (𝔎.matrix f N B P i ξ Q (σ t) t) ≤ ∏ t, Real.exp (E (σ t) t) :=
        Finset.prod_le_prod₀ (fun _ _ => (R.abv w).nonneg _) fun t _ => h2 _ _
    _ = Real.exp (∑ t, E (σ t) t) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 ?_
  have h3 : ∑ t, Sum.elim (fun j => -(N * ptLogMax R f (P j) w) + ptCost R 𝔎 f B (P j) w +
      ptNear R (P j) (Q t) w) (fun _ => 0) (σ t) = ∑ j, (-(N * ptLogMax R f (P j) w) +
        ptCost R 𝔎 f B (P j) w + ptNear R (P j) (Q (σ.symm (Sum.inl j))) w) := by
    have h4 := Equiv.sum_comp σ fun s => Sum.elim (fun j => -(N * ptLogMax R f (P j) w) +
      ptCost R 𝔎 f B (P j) w + ptNear R (P j) (Q (σ.symm s)) w) (fun _ => 0) s
    simp only [Equiv.symm_apply_apply] at h4
    rw [h4, Fintype.sum_sum_type]
    simp
  have h5 := hU (fun j => σ.symm (Sum.inl j)) (σ.symm.injective.comp Sum.inl_injective)
  simp only [E, Finset.sum_add_distrib, h3, ← Finset.mul_sum, Finset.sum_neg_distrib]
  linarith

end Matrix


/-! ### Places at which only one pair of points is not trivial -/

section Trivial

variable {J κ : Type*} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] {N B : ℕ}
  {P : J → Fin 2 → L} {ξ : κ → (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1)}
  {Q : J ⊕ κ → Fin 2 → L} {δ : L} {w : R.Ω}

omit [Fintype ι] in
/-- If two points are close to each other, but not to a third one, then the first two have the
distance `1` from the third one in the same coordinate. -/
theorem exists_abv_sub_eq_one {P P' Q : Fin 2 → L} (hv : IsNonarchimedean (R.abv w))
    (hP : ∀ n, R.abv w (P n) ≤ 1) (hP' : ∀ n, R.abv w (P' n) ≤ 1) (hQ : ∀ n, R.abv w (Q n) ≤ 1)
    (hd : ptDist R P P' w < 1) (hfar : 1 ≤ ptDist R P Q w) :
    ∃ n, R.abv w (P n - Q n) = 1 ∧ R.abv w (P' n - Q n) = 1 := by
  obtain ⟨n, hn⟩ : ∃ n, 1 ≤ R.abv w (P n - Q n) := by
    by_contra h
    push Not at h
    exact hfar.not_gt ((ptDist_lt_one_iff R).2 h)
  have hle {x y : L} (hx : R.abv w x ≤ 1) (hy : R.abv w y ≤ 1) : R.abv w (x - y) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (hv _ _).trans (max_le hx (by rwa [AbsoluteValue.map_neg]))
  refine ⟨n, le_antisymm (hle (hP n) (hQ n)) hn, le_antisymm (hle (hP' n) (hQ n)) ?_⟩
  by_contra h
  push Not at h
  have h1 := (hv (P n - P' n) (P' n - Q n)).trans_lt
    (max_lt ((ptDist_lt_one_iff R).1 hd n) h)
  rw [sub_add_sub_cancel] at h1
  exact hn.not_gt h1

/-- The hypotheses on the place in the following two theorems. -/
structure IsSeparated (f : ι → MvPolynomial (Fin 2) k) (i₀ : ι) (P : J → Fin 2 → L)
    (Q : J ⊕ κ → Fin 2 → L) (w : R.Ω) : Prop where
  rows : ∀ j n, R.abv w (P j n) ≤ 1
  cols : ∀ t n, R.abv w (Q t n) ≤ 1
  far : ∀ j t, 1 ≤ ptDist R (P j) (Q t) w
  base : ∀ c ∈ k, R.abv w c ≤ 1
  unit : ∀ j, R.abv w (aeval (P j) (f i₀)) = 1
  nonarchimedean : IsNonarchimedean (R.abv w)

variable {i₀ : ι} (hp : ∀ j, aeval (P j) G = 0) (hq : ∀ t, aeval (Q t) G = 0)
  (hpq : ∀ j t, P j 0 ≠ Q t 0) (hw : IsSeparated R f i₀ P Q w)

include hp hq hpq hw in
omit [Fintype ι] [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] in
theorem IsSeparated.abv_matrix_le_one (s t : J ⊕ κ) :
    R.abv w (𝔎.matrix f N B P (fun _ => i₀) ξ Q s t) ≤ 1 := by
  have hv := hw.nonarchimedean
  have hpt (P : Fin 2 → L) (hP : ∀ n, R.abv w (P n) ≤ 1) (n : Fin 2) :
      Close (R.abv w) 1 (P n) (P n) := .refl zero_le_one (hP n)
  rcases s with j | l
  · obtain ⟨n, hn, -⟩ := exists_abv_sub_eq_one R hv (hw.rows j) (hw.rows j) (hw.cols t)
      (by simp [ptDist]) (hw.far j t)
    exact (close_entry hv zero_le_one hw.base 𝔎 f N i₀ (hp j) (hp j) (hq t) (hq t)
      (hpt _ (hw.rows j)) (hpt _ (hw.cols t)) (hpq j t) (hpq j t) hn hn (hw.unit j) (hw.unit j)).1
  · exact (close_regular hv zero_le_one hw.base f (ξ l) (hpt _ (hw.cols t))).1

include hp hq hpq hw

omit [Fintype ι] in
/-- If the points that belong to two rows are close to each other, then the determinant is small. -/
theorem lg_det_le_of_dist_rows (hδ : δ ≠ 0)
    (hdet : (𝔎.matrix f N B P (fun _ => i₀) ξ Q).det = δ) {j₁ j₂ : J} (hj : j₁ ≠ j₂)
    (hd : ptDist R (P j₁) (P j₂) w < 1) : lg R w δ ≤ Real.log (ptDist R (P j₁) (P j₂) w) := by
  have hv := hw.nonarchimedean
  have h0 : 0 ≤ ptDist R (P j₁) (P j₂) w := ((R.abv w).nonneg _).trans (le_max_left _ _)
  refine Real.log_le_log ((R.abv w).pos hδ) ?_
  rw [← hdet]
  refine abv_det_le_of_close_rows hv h0 (hw.abv_matrix_le_one R 𝔎 f hp hq hpq)
    (s₀ := .inl j₁) (s₁ := .inl j₂) (by simpa using hj) fun t => ?_
  obtain ⟨n, hn, hn'⟩ := exists_abv_sub_eq_one R hv (hw.rows j₁) (hw.rows j₂) (hw.cols t) hd
    (hw.far j₁ t)
  exact (close_entry hv h0 hw.base 𝔎 f N i₀ (hp j₁) (hp j₂) (hq t) (hq t)
    (fun n => ⟨hw.rows j₁ n, hw.rows j₂ n, abv_le_ptDist R _ _ w n⟩)
    (fun n => .refl h0 (hw.cols t n)) (hpq j₁ t) (hpq j₂ t) hn hn' (hw.unit j₁) (hw.unit j₂)).2.2

omit [Fintype ι] in
/-- If the points that belong to two columns are close to each other, then the determinant is
small. -/
theorem lg_det_le_of_dist_cols (hδ : δ ≠ 0)
    (hdet : (𝔎.matrix f N B P (fun _ => i₀) ξ Q).det = δ) {t₁ t₂ : J ⊕ κ} (ht : t₁ ≠ t₂)
    (hd : ptDist R (Q t₁) (Q t₂) w < 1) : lg R w δ ≤ Real.log (ptDist R (Q t₁) (Q t₂) w) := by
  have hv := hw.nonarchimedean
  have h0 : 0 ≤ ptDist R (Q t₁) (Q t₂) w := ((R.abv w).nonneg _).trans (le_max_left _ _)
  refine Real.log_le_log ((R.abv w).pos hδ) ?_
  rw [← hdet]
  refine abv_det_le_of_close_cols hv h0 (hw.abv_matrix_le_one R 𝔎 f hp hq hpq) ht fun s => ?_
  rcases s with j | l
  · obtain ⟨n, hn, hn'⟩ := exists_abv_sub_eq_one R hv (hw.cols t₁) (hw.cols t₂) (hw.rows j) hd
      (by rw [ptDist_comm]; exact hw.far j t₁)
    rw [AbsoluteValue.map_sub] at hn hn'
    exact (close_entry hv h0 hw.base 𝔎 f N i₀ (hp j) (hp j) (hq t₁) (hq t₂)
      (fun n => .refl h0 (hw.rows j n))
      (fun n => ⟨hw.cols t₁ n, hw.cols t₂ n, abv_le_ptDist R _ _ w n⟩)
      (hpq j t₁) (hpq j t₂) hn hn' (hw.unit j) (hw.unit j)).2.2
  · exact (close_regular hv h0 hw.base f (ξ l)
      (fun n => ⟨hw.cols t₁ n, hw.cols t₂ n, abv_le_ptDist R _ _ w n⟩)).2.2

end Trivial

end P0160
