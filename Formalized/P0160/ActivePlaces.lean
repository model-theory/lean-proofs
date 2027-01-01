module

public import Formalized.P0160.Changes

/-!
# The bounds that belong to changes are attained at active places

We finish the proof of the formula for the absolute values of sums of products
`z i = ∑ k, x k * ψ i k` of elements with two positions `0` and `s`. At the Archimedean places the
elements `x k` are approximated by elements `κ k` of the field `K` of the elements with support
outside of the interval, and we use the representation
`z i = ∑ k, κ k * ψ i k + ∑ k, (x k - κ k) * ψ i k`
(`P0160.System.exists_change_upper_le_of_archimedean`). Together with the other places we obtain
`P0160.System.ae_exists_change_upper_le`.
-/

@[expose] public section

open P0102 MeasureTheory Function

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} (R : S.H.Repr) {r : ℕ} {ι : Type} [Finite ι]
  {x : Fin r → S.L} {ψ : ι → Fin r → S.L}

omit [Finite ι] in
theorem two_ne_zero_of_archimedean {w : R.Ω} (hw : ¬ IsNonarchimedean (R.abv w)) :
    (2 : S.L) ≠ 0 := fun h => by
  have h1 := lg_two_of_archimedean R hw
  rw [h, lg_zero] at h1
  exact (Real.log_pos one_lt_two).ne h1

/-- The change that belongs to an approximation of the `x k` by elements `κ k` of `K`. -/
noncomputable def approxChange {K : Subfield S.L} (κ : Fin r → K) : Change K r where
  n := r
  A := Fin.cons 0 fun k k' => if k = k' then 1 else 0
  α := Fin.cons 1 fun k => -κ k
  B k := Fin.cons (κ k) fun k' => if k = k' then 1 else 0

theorem approxChange_valid {K : Subfield S.L} (κ : Fin r → K) : (approxChange κ).Valid := by
  refine ⟨fun k k' => ?_, fun k => ?_⟩
  · change ∑ j : Fin (r + 1), _ = _
    rw [Fin.sum_univ_succ]
    simp [approxChange]
  · change ∑ j : Fin (r + 1), _ = _
    rw [Fin.sum_univ_succ]
    simp [approxChange]

theorem approxChange_left_zero {K : Subfield S.L} (κ : Fin r → K) :
    (approxChange κ).left x (0 : Fin (r + 1)) = 1 := by
  simp [Change.left, approxChange]

theorem approxChange_left_succ {K : Subfield S.L} (κ : Fin r → K) (k : Fin r) :
    (approxChange κ).left x (k.succ : Fin (r + 1)) = x k - κ k := by
  simp [Change.left, approxChange, sub_eq_add_neg, apply_ite ((↑) : K → S.L)]

theorem approxChange_right_zero {K : Subfield S.L} (κ : Fin r → K) (u : Fin r → S.L) :
    (approxChange κ).right u (0 : Fin (r + 1)) = ∑ k, u k * κ k := by
  simp [Change.right, approxChange]

theorem approxChange_right_succ {K : Subfield S.L} (κ : Fin r → K) (u : Fin r → S.L) (k : Fin r) :
    (approxChange κ).right u (k.succ : Fin (r + 1)) = u k := by
  simp [Change.right, approxChange, apply_ite ((↑) : K → S.L)]

/-- The bounds are attained at the Archimedean places. -/
theorem exists_change_upper_le_of_archimedean (hS : S.IsClosed) {w : R.Ω}
    (hw : ¬ IsNonarchimedean (R.abv w))
    (hψli : ∀ c : Fin r → S.sector a b ∅, (∀ i, ∑ k, (c k : S.L) * ψ i k = 0) → c = 0)
    (hz : ∃ i, ∑ k, x k * ψ i k ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Change (S.sector a b ∅) r, c.Good x ψ ∧ ∃ N,
      c.upper R x ψ N w ≤ Real.log (⨆ i, R.abv w (∑ k, x k * ψ i k)) + ε := by
  classical
  obtain ⟨i₀, hi₀⟩ := hz
  have hne : Nonempty ι := ⟨i₀⟩
  have hbdd (y : ι → S.L) : BddAbove (Set.range fun i => R.abv w (y i)) :=
    (Set.finite_range _).bddAbove
  have hz₀ := (R.abv w).pos hi₀
  set Z := ⨆ i, R.abv w (∑ k, x k * ψ i k) with hZ
  have hpos : 0 < Z := hz₀.trans_le (le_ciSup (hbdd fun i => ∑ k, x k * ψ i k) i₀)
  have h2 : R.abv w 2 = 2 := by
    rw [← exp_lg R w (two_ne_zero_of_archimedean R hw), lg_two_of_archimedean R hw,
      Real.exp_log two_pos]
  -- the constants
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ i k, R.abv w (ψ i k) ≤ M := by
    have := Fintype.ofFinite ι
    obtain ⟨M, hM⟩ := (Set.finite_range fun y : ι × Fin r => R.abv w (ψ y.1 y.2)).bddAbove
    exact ⟨max M 1, le_max_right _ _, fun i k => (hM ⟨(i, k), rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Real.log 2 / (N + 1) ≤ ε / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_ge (Real.log 2 / (ε / 2))
    refine ⟨N, (div_le_iff₀ (by positivity)).2 ?_⟩
    have := (div_le_iff₀ (half_pos hε)).1 hN
    nlinarith
  set E := Real.exp ((r + 1) * (N + 1) * Real.log 2)
  have hEpos : 0 < E := Real.exp_pos _
  have hexp : 0 < Real.exp (ε / 2) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (half_pos hε))
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m : ℕ,
      (2 * (1 / 2 : ℝ) ^ m) * (r * M) ≤ Z * (Real.exp (ε / 2) - 1) ∧
      (2 * (1 / 2 : ℝ) ^ m) * (r * M) < R.abv w (∑ k, x k * ψ i₀ k) ∧
        (2 * (1 / 2 : ℝ) ^ m) * (M * E) ≤ Z := by
    have hlim (C : ℝ) : Filter.Tendsto (fun m : ℕ => (2 * (1 / 2 : ℝ) ^ m) * C) Filter.atTop
        (nhds 0) := by
      have h3 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul 2).mul_const C
      simpa using h3
    have h4 := ((hlim (r * M)).eventually (ge_mem_nhds (mul_pos hpos hexp))).and
      (((hlim (r * M)).eventually (gt_mem_nhds hz₀)).and ((hlim (M * E)).eventually
        (ge_mem_nhds hpos)))
    exact h4.exists
  set η := (1 / 2 : ℝ) ^ m with hη
  have hηpos : 0 < η := by positivity
  have hy : R.abv w ((2⁻¹ : S.L) ^ m) = η := by
    rw [map_pow, map_inv₀, h2, hη, one_div]
  choose κ hκ hκη using fun k =>
    exists_outer_near_of_archimedean hS R hw a b (x k + (2⁻¹ : S.L) ^ m) hηpos
  let κ' (k : Fin r) : S.sector a b ∅ := ⟨κ k, mem_sector_empty.2 (hκ k)⟩
  have hsub (k) : R.abv w (x k - κ k) ≤ 2 * η := by
    have h3 : x k - κ k = (x k + (2⁻¹ : S.L) ^ m - κ k) - (2⁻¹ : S.L) ^ m := by ring
    rw [h3, sub_eq_add_neg]
    refine ((R.abv w).add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg, hy]
    linarith [hκη k]
  have hneκ (k) : x k - κ k ≠ 0 := fun h => by
    have h3 := hκη k
    rw [show x k + (2⁻¹ : S.L) ^ m - κ k = (x k - κ k) + (2⁻¹ : S.L) ^ m by ring, h, zero_add,
      hy] at h3
    exact lt_irrefl _ h3
  -- the first term of the representation
  have hdiff (i) : R.abv w (∑ k, ψ i k * κ k - ∑ k, x k * ψ i k) ≤ 2 * η * (r * M) := by
    rw [← Finset.sum_sub_distrib]
    calc R.abv w (∑ k, (ψ i k * κ k - x k * ψ i k))
        ≤ ∑ k, R.abv w (ψ i k * κ k - x k * ψ i k) := (R.abv w).sum_le _ _
      _ ≤ ∑ _ : Fin r, 2 * η * M := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [show ψ i k * κ k - x k * ψ i k = -((x k - κ k) * ψ i k) by ring,
            AbsoluteValue.map_neg, map_mul]
          exact mul_le_mul (hsub k) (hM i k) ((R.abv w).nonneg _) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hfirst (i) : R.abv w (∑ k, ψ i k * κ k) ≤ Real.exp (ε / 2) * Z := by
    have h3 := (R.abv w).add_le (∑ k, ψ i k * κ k - ∑ k, x k * ψ i k) (∑ k, x k * ψ i k)
    rw [sub_add_cancel] at h3
    have h4 := le_ciSup (hbdd fun i => ∑ k, x k * ψ i k) i
    linarith [hdiff i]
  have hfirst0 : ∑ k, ψ i₀ k * κ k ≠ 0 := fun h => by
    have h3 := hdiff i₀
    rw [h, zero_sub, AbsoluteValue.map_neg] at h3
    linarith
  have hgood : (approxChange κ').Good x ψ := by
    refine ⟨approxChange_valid κ', fun j => ?_, fun j => ?_⟩
    · change Fin (r + 1) at j
      cases j using Fin.cases with
      | zero =>
        rw [approxChange_left_zero]
        exact one_ne_zero
      | succ k =>
        rw [approxChange_left_succ]
        exact hneκ k
    · change Fin (r + 1) at j
      cases j using Fin.cases with
      | zero =>
        refine ⟨i₀, ?_⟩
        rw [approxChange_right_zero]
        exact hfirst0
      | succ k =>
        by_contra hcon
        push Not at hcon
        have h3 := hψli (Pi.single k 1) fun i => by
          have h4 := hcon i
          rw [approxChange_right_succ] at h4
          rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [hk']) (by simp), h4, mul_zero]
        have h4 := congrFun h3 k
        simp at h4
  refine ⟨_, hgood, N, Finset.sup'_le _ _ fun j _ => ?_⟩
  have htwo : two R w = Real.log 2 := two_of_archimedean R hw
  change Fin (r + 1) at j
  have hsup (j : Fin (r + 1)) : 0 < ⨆ i, R.abv w ((approxChange κ').right (ψ i) j) := by
    obtain ⟨i, hi⟩ := hgood.right_ne j
    exact ((R.abv w).pos hi).trans_le
      (le_ciSup (hbdd fun i => (approxChange κ').right (ψ i) j) i)
  cases j using Fin.cases with
  | zero =>
    have h3 : Real.log (⨆ i, R.abv w ((approxChange κ').right (ψ i) (0 : Fin (r + 1)))) ≤
        Real.log Z + ε / 2 := by
      rw [Real.log_le_iff_le_exp (hsup 0), add_comm (Real.log Z), Real.exp_add,
        Real.exp_log hpos]
      refine ciSup_le fun i => ?_
      rw [approxChange_right_zero]
      exact hfirst i
    have h4 : lg R w ((approxChange κ').left x (0 : Fin (r + 1))) = 0 := by
      rw [approxChange_left_zero, lg_one]
    have h5 : Change.coef (approxChange κ').n N (0 : Fin (r + 1)) * two R w ≤ ε / 2 := by
      rw [htwo]
      change Change.coef r N 0 * _ ≤ _
      rw [Change.coef, ite_eq_left rfl, one_div, ← div_eq_inv_mul]
      exact hN
    linarith
  | succ k =>
    have h3 : lg R w ((approxChange κ').left x (k.succ : Fin (r + 1))) ≤ Real.log (2 * η) := by
      rw [approxChange_left_succ]
      exact Real.log_le_log ((R.abv w).pos (hneκ k)) (hsub k)
    have h4 : Real.log (⨆ i, R.abv w ((approxChange κ').right (ψ i) (k.succ : Fin (r + 1)))) ≤
        Real.log M := by
      refine Real.log_le_log (hsup _) (ciSup_le fun i => ?_)
      rw [approxChange_right_succ]
      exact hM i k
    have h5 : Change.coef (approxChange κ').n N (k.succ : Fin (r + 1)) * two R w =
        Real.log E := by
      rw [htwo, Real.log_exp]
      change Change.coef r N k.succ * _ = _
      rw [Change.coef, ite_eq_right (Fin.succ_ne_zero k)]
    have hMpos : 0 < M := one_pos.trans_le hM1
    have h6 : Real.log (2 * η) + Real.log M + Real.log E ≤ Real.log Z := by
      rw [← Real.log_mul (by positivity) hMpos.ne', ← Real.log_mul (by positivity) hEpos.ne',
        mul_assoc (2 * η)]
      exact Real.log_le_log (by positivity) hm3
    linarith

/-- **The absolute values at active places.** Let `0` and `s` be two positions in the interval.
Almost every place that is not trivial on the field of `0` or not trivial on the field of `s` has
the following property: for sums `z i = ∑ k, x k * ψ i k` of products of elements with these
positions, with a minimal number of summands, the number `log (max i, |z i|)` is the infimum of the
bounds that belong to changes over the field `K`. -/
theorem ae_exists_change_upper_le [Countable S.L] (hS : S.IsClosed) (h0 : a < 0 ∧ 0 < b) {s : ℚ}
    (hs : (a < s ∧ s < b) ∧ s ≠ 0) : ∀ᵐ w ∂R.ν,
      (¬ IsTrivial R a b {0} w ∨ ¬ IsTrivial R a b {s} w) → ∀ {r : ℕ} {ι : Type} [Finite ι]
        {x : Fin r → S.L} {ψ : ι → Fin r → S.L}, (∀ k, x k ∈ S.sector a b {0}) →
        (∀ i k, ψ i k ∈ S.sector a b {s}) →
        (∀ c : Fin r → S.sector a b ∅, ∑ k, (c k : S.L) * x k = 0 → c = 0) →
        (∀ c : Fin r → S.sector a b ∅, (∀ i, ∑ k, (c k : S.L) * ψ i k = 0) → c = 0) →
        (∃ i, ∑ k, x k * ψ i k ≠ 0) → ∀ ε > 0,
          ∃ c : Change (S.sector a b ∅) r, c.Good x ψ ∧ ∃ N,
            c.upper R x ψ N w ≤ Real.log (⨆ i, R.abv w (∑ k, x k * ψ i k)) + ε := by
  filter_upwards [ae_exists_shift_out R hs.1 h0 hs.2, ae_exists_shift_out R h0 hs.1 hs.2.symm]
    with w h1 h2 hact r ι _ x ψ hx hψ hxli hψli hz ε hε
  by_cases hw : IsNonarchimedean (R.abv w)
  · exact exists_change_upper_le_of_isNonarchimedean R hw (hact.imp h1 h2) hx hψ hxli hψli hz hε
  · exact exists_change_upper_le_of_archimedean R hS hw hψli hz hε

end P0160.System
