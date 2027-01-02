module

public import Formalized.P0160.CurveDefect
public import Formalized.P0160.Energy

/-!
# The symmetry for polynomials in a generic point of a curve

Let `T` be an algebraically closed field of elements with the position `0` such that the integrals
over `T` are symmetric (`P0160.System.IsSymm`), also for smaller intervals in the sense of
`P0160.System.RationalPoints.exists_energy_eq`. Let `Γ` be a generic point of a plane curve over `T`
with the position `0`, and let `Φ l` be finitely many polynomials in this point whose coefficients
are functions of the position `p ≠ 0`. Then the integral of `log (max l, |Φ l|)` is the same for
positions on both sides of `0` (`P0160.System.GenericPoint.integral_polyVal_eq`).

By the theorem on the places that are trivial on both fields
(`P0160.System.RationalPoints.ae_defect_eq_zero`) a multiple of this integral is a sum of integrals
over the active places, which are symmetric, of integrals over `T`, and of the integral of the
logarithm of the maximum of the coefficients of a product of linear forms. The last one differs by a
small error from the sum of the integrals for the points, which is symmetric by
`P0160.System.CurveFamily.sum_integral_ptLogMax_eq`.
-/

@[expose] public section

open P0102 MeasureTheory Function Filter Topology

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L}

/-! ### Small numbers -/

open Classical in
variable (S) in
/-- Numbers that tend to `0` at the Archimedean places. -/
noncomputable def smallNum (n : ℕ) : S.L := if (2 : S.L) = 0 then 1 else 2⁻¹ ^ n

theorem smallNum_ne_zero (n : ℕ) : smallNum S n ≠ 0 := by
  rw [smallNum]
  split
  · exact one_ne_zero
  · next h => exact pow_ne_zero _ (inv_ne_zero h)

theorem smallNum_mem (E : Subfield S.L) (n : ℕ) : smallNum S n ∈ E := by
  rw [smallNum]
  split
  · exact one_mem _
  · refine pow_mem (inv_mem ?_) _
    rw [← one_add_one_eq_two]
    exact add_mem (one_mem _) (one_mem _)

theorem abv_smallNum (R : S.H.Repr) {w : R.Ω} (hw : ¬ IsNonarchimedean (R.abv w)) (n : ℕ) :
    R.abv w (smallNum S n) = (1 / 2) ^ n := by
  have h1 := lg_two_of_archimedean R hw
  have h2 : (2 : S.L) ≠ 0 := fun h => by
    rw [h, lg_zero] at h1
    exact (Real.log_pos one_lt_two).ne h1
  have h3 : R.abv w 2 = 2 := by
    rw [← exp_lg R w h2, h1, Real.exp_log two_pos]
  rw [smallNum, ite_eq_right h2, map_pow, map_inv₀, h3, one_div]

variable [Countable S.L] (R : S.H.Repr)

namespace RationalPoints

variable {Γ : GenericPoint S a b T} {𝔄 : Amalgam S a b T} (𝔓 : RationalPoints Γ 𝔄)

/-- The sum of the integrals for the points. -/
noncomputable def distSum (u : S.L) (p : Pos a b) : ℝ :=
  ∑ r, ∫ w, Real.log (max (R.abv w (Γ.x 0 - 𝔓.pt p r 0))
    (R.abv w (u * (Γ.x 1 - 𝔓.pt p r 1)))) ∂R.ν

omit [Countable S.L] in
theorem integrable_log_max (c d : S.L) :
    Integrable (fun w => Real.log (max (R.abv w c) (R.abv w d))) R.ν := by
  refine (integrable_log_iSup R ![c, d]).congr (.of_forall fun w => congrArg Real.log ?_)
  refine le_antisymm (ciSup_le fun j => ?_) (max_le ?_ ?_)
  · fin_cases j
    exacts [le_max_left _ _, le_max_right _ _]
  · exact le_ciSup (f := fun j : Fin 2 => R.abv w ((![c, d] : Fin 2 → S.L) j))
      (Set.finite_range _).bddAbove 0
  · exact le_ciSup (f := fun j : Fin 2 => R.abv w ((![c, d] : Fin 2 → S.L) j))
      (Set.finite_range _).bddAbove 1

omit [Countable S.L] in
/-- The coefficients of the product of the linear forms and the distances of the points: the
difference of the integrals tends to `0`. -/
theorem tendsto_distFun_sub (hK : S.sector a b ∅ ≤ T) (hT : T ≤ S.sector a b {0}) [IsAlgClosed T]
    (p : Pos a b) : Tendsto (fun n =>
      ∫ w, Real.log (⨆ j, R.abv w (𝔓.distFun (smallNum S n) Γ.x j p)) ∂R.ν -
        𝔓.distSum R (smallNum S n) p) atTop (𝓝 0) := by
  have hne (r) := 𝔓.x_ne_pt hK hT p r
  let E (n : ℕ) (w : R.Ω) : ℝ := Real.log (⨆ j, R.abv w (𝔓.distFun (smallNum S n) Γ.x j p)) -
    (lg R w (𝔓.den p) + ∑ r, Real.log (max (R.abv w (Γ.x 0 - 𝔓.pt p r 0))
      (R.abv w (smallNum S n * (Γ.x 1 - 𝔓.pt p r 1)))))
  have hE (n) : HasInt R.ν (E n)
      (∫ w, Real.log (⨆ j, R.abv w (𝔓.distFun (smallNum S n) Γ.x j p)) ∂R.ν -
        𝔓.distSum R (smallNum S n) p) := by
    have k1 : HasInt R.ν (fun w => Real.log (⨆ j, R.abv w (𝔓.distFun (smallNum S n) Γ.x j p))) _ :=
      ⟨integrable_log_iSup R _, rfl⟩
    have k2 : HasInt R.ν (fun w => lg R w (𝔓.den p)) 0 :=
      ⟨integrable_lg R _, integral_lg R (𝔓.den_ne_zero p)⟩
    have k3 : HasInt R.ν (fun w => ∑ r, Real.log (max (R.abv w (Γ.x 0 - 𝔓.pt p r 0))
        (R.abv w (smallNum S n * (Γ.x 1 - 𝔓.pt p r 1))))) (𝔓.distSum R (smallNum S n) p) :=
      HasInt.finsetSum fun r => ⟨integrable_log_max R _ _, rfl⟩
    have h1 := k1.sub (k2.add k3)
    rwa [zero_add] at h1
  -- the estimate for the error
  let g (r) (n : ℕ) (w : R.Ω) : ℝ :=
    Real.log (1 + R.abv w (smallNum S n * (Γ.x 1 - 𝔓.pt p r 1)) / R.abv w (Γ.x 0 - 𝔓.pt p r 0))
  have hEle (n) (w) : |E n w| ≤ ∑ r, g r n w := 𝔓.abs_log_iSup_distFun_sub_le _ _ hne
  have hE0 (n) {w} (hw : IsNonarchimedean (R.abv w)) : E n w = 0 :=
    sub_eq_zero.2 (𝔓.log_iSup_distFun _ hw (smallNum_ne_zero n) fun r h => hne r (congrFun h 0))
  have key := tendsto_integral_of_dominated_convergence (μ := R.ν) (F := E) (f := fun _ => 0)
    (fun w => ∑ r, (two R w + Real.log (max 1
      (max (R.abv w ((Γ.x 1 - 𝔓.pt p r 1) / (Γ.x 0 - 𝔓.pt p r 0)))
        (R.abv w ((Γ.x 1 - 𝔓.pt p r 1) / (Γ.x 0 - 𝔓.pt p r 0)))))))
    (fun n => (hE n).1.1) (integrable_finsetSum _ fun r _ =>
      (integrable_two R).add (integrable_log_size R _ _))
    (fun n => .of_forall fun w => ?_) (.of_forall fun w => ?_)
  · simp only [integral_zero] at key
    exact key.congr fun n => (hE n).2
  · rw [Real.norm_eq_abs]
    have h0 (r) : 0 ≤ Real.log (max 1
        (max (R.abv w ((Γ.x 1 - 𝔓.pt p r 1) / (Γ.x 0 - 𝔓.pt p r 0)))
          (R.abv w ((Γ.x 1 - 𝔓.pt p r 1) / (Γ.x 0 - 𝔓.pt p r 0))))) :=
      Real.log_nonneg (le_max_left _ _)
    by_cases hw : IsNonarchimedean (R.abv w)
    · rw [hE0 n hw, abs_zero]
      exact Finset.sum_nonneg fun r _ => add_nonneg (two_nonneg R w) (h0 r)
    · refine (hEle n w).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [two_of_archimedean R hw, ← Real.log_mul two_ne_zero (lt_max_of_lt_left zero_lt_one).ne',
        max_self]
      have h1 : R.abv w (smallNum S n * (Γ.x 1 - 𝔓.pt p r 1)) / R.abv w (Γ.x 0 - 𝔓.pt p r 0) ≤
          R.abv w ((Γ.x 1 - 𝔓.pt p r 1) / (Γ.x 0 - 𝔓.pt p r 0)) := by
        rw [map_mul, map_div₀, abv_smallNum R hw]
        refine div_le_div_of_nonneg_right ?_ ((R.abv w).nonneg _)
        exact mul_le_of_le_one_left ((R.abv w).nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
      refine Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg ((R.abv w).nonneg _) ((R.abv w).nonneg _))) ?_
      have h2 := h1.trans (le_max_right 1 _)
      have h3 := le_max_left 1 (R.abv w ((Γ.x 1 - 𝔓.pt p r 1) / (Γ.x 0 - 𝔓.pt p r 0)))
      linarith
  · by_cases hw : IsNonarchimedean (R.abv w)
    · simp only [hE0 _ hw]
      exact tendsto_const_nhds
    · refine squeeze_zero_norm (fun n => hEle n w) ?_
      have h1 (r) : Tendsto (fun n => g r n w) atTop (𝓝 0) := by
        have h2 : Tendsto (fun n : ℕ => 1 + (1 / 2 : ℝ) ^ n * R.abv w (Γ.x 1 - 𝔓.pt p r 1) /
            R.abv w (Γ.x 0 - 𝔓.pt p r 0)) atTop (𝓝 (1 + 0 * R.abv w (Γ.x 1 - 𝔓.pt p r 1) /
              R.abv w (Γ.x 0 - 𝔓.pt p r 0))) :=
          tendsto_const_nhds.add (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num)).mul_const _).div_const _)
        rw [zero_mul, zero_div, add_zero] at h2
        have h3 := h2.log one_ne_zero
        rw [Real.log_one] at h3
        refine h3.congr fun n => ?_
        change _ = Real.log _
        rw [map_mul, abv_smallNum R hw]
      have h4 := tendsto_finsetSum Finset.univ fun r _ => h1 r
      rwa [Finset.sum_const_zero] at h4

/-- The sum of the integrals for the points is symmetric. -/
theorem distSum_eq (h0 : a < 0 ∧ 0 < b) {Y : CurveFamily S a b (Fin 𝔓.s)}
    (hY : ∀ (p : Pos a b) r k, Y.pt (p.1, r) k = 𝔓.pt p r k) {I : ℝ}
    (hI : ∀ p q : ℚ, (a < p ∧ p < b) ∧ p ≠ 0 → (a < q ∧ q < b) ∧ q ≠ 0 → p ≠ q →
      ∑ r, ∑ r', ∫ w, Y.nearTrivial R (p, r) (q, r') w ∂R.ν = I) {u : S.L}
    (hu : u ∈ S.sector a b {0}) (p q : Pos a b) : 𝔓.distSum R u p = 𝔓.distSum R u q := by
  rcases Nat.eq_zero_or_pos 𝔓.s with hs | hs
  · have : IsEmpty (Fin 𝔓.s) := by
      rw [hs]
      infer_instance
    simp [distSum]
  have : NeZero 𝔓.s := ⟨hs.ne'⟩
  let f : Fin 2 → MvPolynomial (Fin 2) (S.sector a b {0}) :=
    ![MvPolynomial.X 0 - MvPolynomial.C ⟨Γ.x 0, Γ.x_mem 0⟩,
      MvPolynomial.C ⟨u, hu⟩ * (MvPolynomial.X 1 - MvPolynomial.C ⟨Γ.x 1, Γ.x_mem 1⟩)]
  have h1 (p : Pos a b) (r) (w : R.Ω) : ptLogMax R f (Y.pt (p.1, r)) w =
      Real.log (max (R.abv w (Γ.x 0 - 𝔓.pt p r 0)) (R.abv w (u * (Γ.x 1 - 𝔓.pt p r 1)))) := by
    have hpt : Y.pt (p.1, r) = 𝔓.pt p r := funext (hY p r)
    rw [ptLogMax, hpt]
    refine congrArg Real.log ?_
    have h2 : MvPolynomial.aeval (𝔓.pt p r) (f 0) = 𝔓.pt p r 0 - Γ.x 0 := by
      simp only [f, Matrix.cons_val_zero, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      rfl
    have h3 : MvPolynomial.aeval (𝔓.pt p r) (f 1) = u * (𝔓.pt p r 1 - Γ.x 1) := by
      simp only [f, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub, map_mul,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      rfl
    have h4 : ⨆ i, R.abv w (MvPolynomial.aeval (𝔓.pt p r) (f i)) =
        max (R.abv w (𝔓.pt p r 0 - Γ.x 0)) (R.abv w (u * (𝔓.pt p r 1 - Γ.x 1))) := by
      rw [← h2, ← h3]
      refine le_antisymm (ciSup_le fun i => ?_) (max_le ?_ ?_)
      · fin_cases i
        exacts [le_max_left _ _, le_max_right _ _]
      · exact le_ciSup (f := fun i => R.abv w (MvPolynomial.aeval (𝔓.pt p r) (f i)))
          (Set.finite_range _).bddAbove 0
      · exact le_ciSup (f := fun i => R.abv w (MvPolynomial.aeval (𝔓.pt p r) (f i)))
          (Set.finite_range _).bddAbove 1
    rw [h4, map_mul, map_mul, (R.abv w).map_sub (𝔓.pt p r 0), (R.abv w).map_sub (𝔓.pt p r 1)]
  have h2 := Y.sum_integral_ptLogMax_eq R f h0 hI p.2 q.2
  simp only [h1] at h2
  exact h2

end RationalPoints

/-- **The symmetry for polynomials in a generic point of a curve.** -/
theorem GenericPoint.integral_polyVal_eq (Γ : GenericPoint S a b T) (hS : S.IsClosed)
    (h0 : a < 0 ∧ 0 < b) (hK : S.sector a b ∅ ≤ T) (hT : T ≤ S.sector a b {0}) [IsAlgClosed T]
    {n : ℕ} {y : Fin n → S.L} (hyT : ∀ i, y i ∈ T)
    (hy : AlgebraicIndependent (S.sector a b ∅) y)
    (hTy : ∀ c ∈ T, IsAlgebraic (Algebra.adjoin (S.sector a b ∅) (Set.range y)) c)
    (hsymm : IsSymm R a b T)
    (hsymm' : ∀ a' b' : ℚ, a ≤ a' → b' ≤ b → a' < 0 ∧ 0 < b' → ∀ p : Pos a b,
      p.1 < a' ∨ b' < p.1 → ∃ T' : Subfield S.L, T ≤ T' ∧ S.acomp a b T p ≤ T' ∧
        T' ≤ S.sector a' b' {0} ∧ IsSymm R a' b' T') {k N : ℕ}
    (Φ : Fin k → Fin N × Fin Γ.D → rep S a b T) {p q : Pos a b} (hp : 0 < p.1) (hq : q.1 < 0) :
    ∫ w, Real.log (⨆ l, R.abv w (Γ.polyVal (Φ l) p)) ∂R.ν =
      ∫ w, Real.log (⨆ l, R.abv w (Γ.polyVal (Φ l) q)) ∂R.ν := by
  by_cases hΦ : ∃ l ν, Φ l ν ≠ 0
  swap
  · push Not at hΦ
    simp [GenericPoint.polyVal, hΦ]
  obtain ⟨𝔄⟩ := nonempty_amalgam hS h0 hT
  obtain ⟨m, s, P, δ, Q, hm, hP, hδ, hQ, hform⟩ := Γ.exists_divisor 𝔄 h0 hK hT hΦ
  let 𝔓 : RationalPoints Γ 𝔄 := ⟨s, P, δ, Q, hP, hδ, hQ⟩
  obtain ⟨Y, hY⟩ := Γ.exists_curveFamily hS h0 hK hT hP
  obtain ⟨I, hI⟩ := 𝔓.exists_energy_eq R hS h0 hT (Y := Y) hY hsymm'
  let u := smallNum S
  let z₁ : Fin k → Pos a b → S.L := fun l => Γ.polyVal (Φ l)
  let z₂ := RationalPoints.coefFun Φ
  let z₃ (n : ℕ) := 𝔓.sizeFun (u n)
  let z₄ (n : ℕ) := 𝔓.distFun (u n) Γ.x
  -- all functions belong to the ring
  have hz₁ (l) : z₁ l ∈ rep S a b (S.sector a b {0}) := by
    have h1 : z₁ l = ∑ ν, (Φ l ν : Pos a b → S.L) * fun _ =>
        Γ.x 0 ^ (ν.1 : ℕ) * Γ.x 1 ^ (ν.2 : ℕ) := by
      funext p
      rw [Finset.sum_apply]
      rfl
    rw [h1]
    exact sum_mem fun ν _ => mul_mem (rep_mono hT (Φ l ν).2)
      (const_mem_rep (mul_mem (pow_mem (Γ.x_mem 0) _) (pow_mem (Γ.x_mem 1) _)))
  have hz₂ (i) : z₂ i ∈ rep S a b T := (Φ _ _).2
  have hz₃ (n j) : z₃ n j ∈ rep S a b T := 𝔓.sizeFun_mem le_rfl (smallNum_mem _ n) j
  have hz₄ (n j) : z₄ n j ∈ rep S a b (S.sector a b {0}) :=
    𝔓.distFun_mem hT (smallNum_mem _ n) Γ.x_mem j
  let Lg {k : ℕ} (z : Fin k → Pos a b → S.L) (p : Pos a b) : ℝ :=
    ∫ w, Real.log (⨆ i, R.abv w (z i p)) ∂R.ν
  let Ac {k : ℕ} (z : Fin k → Pos a b → S.L) (p : Pos a b) : ℝ := ∫ w, activeLog R z p w ∂R.ν
  -- the integral of the defect in two ways
  have hdef (n : ℕ) (p : Pos a b) :
      m * Lg z₁ p - m * Lg z₂ p + Lg (z₃ n) p - Lg (z₄ n) p =
        m * Ac z₁ p - m * Ac z₂ p + Ac (z₃ n) p - Ac (z₄ n) p := by
    have k0 {k : ℕ} (z : Fin k → Pos a b → S.L) :
        HasInt R.ν (fun w => Real.log (⨆ i, R.abv w (z i p))) (Lg z p) :=
      ⟨integrable_log_iSup R _, rfl⟩
    have k0' {k : ℕ} (z : Fin k → Pos a b → S.L) : HasInt R.ν (activeLog R z p) (Ac z p) :=
      ⟨integrable_activeLog R z p, rfl⟩
    have k1 := ((((k0 z₁).const_mul m).sub ((k0 z₂).const_mul m)).add (k0 (z₃ n))).sub (k0 (z₄ n))
    have k2 := ((((k0' z₁).const_mul m).sub ((k0' z₂).const_mul m)).add (k0' (z₃ n))).sub
      (k0' (z₄ n))
    rw [← k1.2, ← k2.2]
    refine integral_congr_ae ?_
    filter_upwards [𝔓.ae_defect_eq_zero R h0 hK hT hyT hy hTy hΦ hform (smallNum_mem _ n)
      (smallNum_ne_zero n) p] with w hw
    by_cases h : IsTrivial R a b {0} w ∧ IsTrivial R a b {p.1} w
    · simp only [activeLog, ite_eq_left h]
      simp only [mul_zero, sub_zero, add_zero]
      exact hw h.1 h.2
    · simp only [activeLog, ite_eq_right h]
  -- the difference for the two positions
  have hdiff (n : ℕ) : (m : ℝ) * (Lg z₁ p - Lg z₁ q) = Lg (z₄ n) p - Lg (z₄ n) q := by
    have h1 := hdef n p
    have h2 := hdef n q
    have h3 : Ac z₁ p = Ac z₁ q := integral_activeLog_eq' R hS h0 hz₁ hp hq
    have h4 : Ac z₂ p = Ac z₂ q :=
      integral_activeLog_eq' R hS h0 (fun i => rep_mono hT (hz₂ i)) hp hq
    have h5 : Ac (z₃ n) p = Ac (z₃ n) q :=
      integral_activeLog_eq' R hS h0 (fun i => rep_mono hT (hz₃ n i)) hp hq
    have h6 : Ac (z₄ n) p = Ac (z₄ n) q := integral_activeLog_eq' R hS h0 (hz₄ n) hp hq
    have h7 : Lg z₂ p = Lg z₂ q := hsymm z₂ hz₂ p q hp hq
    have h8 : Lg (z₃ n) p = Lg (z₃ n) q := hsymm (z₃ n) (hz₃ n) p q hp hq
    rw [h3, h4, h5, h6, h7, h8] at h1
    linarith
  -- the limit
  have hlim := (𝔓.tendsto_distFun_sub R hK hT p).sub (𝔓.tendsto_distFun_sub R hK hT q)
  have h1 : Tendsto (fun _ : ℕ => (m : ℝ) * (Lg z₁ p - Lg z₁ q)) atTop (𝓝 (0 - 0)) := by
    refine hlim.congr fun n => ?_
    rw [𝔓.distSum_eq R h0 (Y := Y) hY hI (smallNum_mem _ n) p q, hdiff n]
    change Lg (z₄ n) p - _ - (Lg (z₄ n) q - _) = _
    ring
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [sub_zero] at h2
  have h3 : Lg z₁ p - Lg z₁ q = 0 :=
    (mul_eq_zero.1 h2.symm).resolve_left (Nat.cast_ne_zero.2 hm.ne')
  exact sub_eq_zero.1 h3

end P0160.System
