module

public import Formalized.P0160.FamilyInequality
public import Formalized.P0160.Intervals
public import Formalized.P0160.LimitInequality
public import Formalized.P0160.PlaceIntegrals
public import Formalized.P0160.RoundRobin
public import Formalized.P0160.TrivialPlaces

/-!
# Integrals for a family of points of a curve

Let `Y` be a family of points of a plane curve (`P0160.System.CurveFamily`). The integrals of
functions of one point do not change if the position of the point is replaced by another one on the
same side of `0` (`P0160.System.CurveFamily.integral_ptLogMax_eq`,
`P0160.System.CurveFamily.integral_ptCost_eq`). Then we consider finitely many points whose
positions approach `0` and whose types repeat periodically, and estimate the sum over the pairs of
different points of the integrals of `nearTrivial`
(`P0160.System.CurveFamily.le_integral_pairSum`).
-/

@[expose] public section

open MvPolynomial P0102 MeasureTheory Function

universe w

namespace P0160.System

theorem _root_.P0160.System.SameSide.exists_shift_fix {a b p p' : ℚ}
    (h : SameSide a b p p') (h0 : a < 0 ∧ 0 < b) :
    ∃ σ : ℚ ↪o ℚ, (∀ x, x < a ∨ b < x → σ x = x) ∧ σ 0 = 0 ∧ σ p = p' := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · obtain ⟨σ, hσ, h5⟩ := exists_shift_interval (a := a) (b := 0) ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨σ, fun x hx => hσ x (hx.imp le_of_lt fun h => (h0.2.trans h).le), hσ 0 (.inr le_rfl), h5⟩
  · obtain ⟨σ, hσ, h5⟩ := exists_shift_interval (a := 0) (b := b) ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨σ, fun x hx => hσ x (hx.imp (fun h => (h.trans h0.1).le) le_of_lt), hσ 0 (.inl le_rfl),
      h5⟩

/-- The positions `p₀ / (k + 1)` lie on the same side of `0` as `p₀` and approach `0`. -/
theorem sameSide_div {a b p₀ : ℚ} (hp₀ : (a < p₀ ∧ p₀ < b) ∧ p₀ ≠ 0) (k : ℕ) :
    SameSide a b (p₀ / (k + 1)) p₀ := by
  have hk : (0 : ℚ) < k + 1 := by positivity
  have h1 : |p₀ / (k + 1)| ≤ |p₀| := by
    rw [abs_div, abs_of_pos hk]
    exact div_le_self (abs_nonneg _) (by linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)])
  rcases hp₀.2.lt_or_gt with h | h
  · have h2 : p₀ / (k + 1) < 0 := div_neg_of_neg_of_pos h hk
    rw [abs_of_neg h, abs_of_neg h2] at h1
    exact .inl ⟨by linarith [hp₀.1.1], h2, hp₀.1.1, h⟩
  · have h2 : 0 < p₀ / (k + 1) := div_pos h hk
    rw [abs_of_pos h, abs_of_pos h2] at h1
    exact .inr ⟨h2, by linarith [hp₀.1.2], h, hp₀.1.2⟩

theorem abs_div_lt {p₀ : ℚ} (hp₀ : p₀ ≠ 0) {k k' : ℕ} (h : k' < k) :
    |p₀ / (k + 1)| < |p₀ / (k' + 1)| := by
  have hk : (0 : ℚ) < k + 1 := by positivity
  have hk' : (0 : ℚ) < k' + 1 := by positivity
  rw [abs_div, abs_div, abs_of_pos hk, abs_of_pos hk']
  exact div_lt_div_of_pos_left (abs_pos.2 hp₀) hk' (by exact_mod_cast Nat.succ_lt_succ h)

namespace CurveFamily

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {ρ : Type} (Y : CurveFamily S a b ρ) (R : S.H.Repr)
  {ι : Type} [Fintype ι] (f : ι → MvPolynomial (Fin 2) (S.sector a b {0}))

/-! ### Integrals of functions of one point -/

theorem shift_aeval_pt {σ : ℚ ↪o ℚ} (hσ : ∀ x, x < a ∨ b < x → σ x = x) (hσ0 : σ 0 = 0)
    (Ψ : MvPolynomial (Fin 2) (S.sector a b {0})) {x : ℚ × ρ} (hx : Good a b x)
    (hσx : a < σ x.1 ∧ σ x.1 < b) :
    S.shift σ (aeval (Y.pt x) Ψ) = aeval (Y.pt (σ x.1, x.2)) Ψ := by
  have hσF : ∀ f ∈ Y.F, σ f = f := fun f hf => hσ f (Y.isOuter f hf)
  rw [aeval_def, aeval_def, hom_eval₂]
  have h1 : (fun k => S.shift σ (Y.pt x k)) = Y.pt (σ x.1, x.2) :=
    funext fun k => Y.shift_pt hσF hσ0 hx.1 hx.2 hσx k
  have h2 : (S.shift σ).comp (algebraMap (S.sector a b {0}) S.L) =
      algebraMap (S.sector a b {0}) S.L := RingHom.ext fun c =>
    shift_eq_self_of_mem_sector (by simpa using hσ0) hσ c.2
  rw [h2, ← h1]

theorem integrable_ptLogMax (P : Fin 2 → S.L) : Integrable (ptLogMax R f P) R.ν :=
  integrable_log_iSup R _

theorem integrable_ptCost (𝔎 : Kernel S.L Y.equation) (B : ℕ) (P : Fin 2 → S.L) :
    Integrable (ptCost R 𝔎 f B P) R.ν :=
  (((integrable_polySize R _).add (integrable_polySize R _)).add
    ((((integrable_zero _ _ _).sup (integrable_lg R _)).add
      ((integrable_zero _ _ _).sup (integrable_lg R _))).const_mul _)).add
        (integrable_ptLogMax R f P).abs

variable [Countable S.L]

theorem integral_ptLogMax_eq (h0 : a < 0 ∧ 0 < b) {p p' : ℚ} (h : SameSide a b p p') (r : ρ) :
    ∫ w, ptLogMax R f (Y.pt (p, r)) w ∂R.ν = ∫ w, ptLogMax R f (Y.pt (p', r)) w ∂R.ν := by
  obtain ⟨σ, hσ, hσ0, hσp⟩ := h.exists_shift_fix h0
  have hg := h.good h0
  have h1 := integral_log_iSup_map R (preserves_shift σ) (fun i => aeval (Y.pt (p, r)) (f i))
    measurable_id (fun _ _ _ => rfl) fun x => integrable_log_iSup R x
  have h2 (i : ι) : S.shift σ (aeval (Y.pt (p, r)) (f i)) = aeval (Y.pt (p', r)) (f i) := by
    rw [Y.shift_aeval_pt hσ hσ0 (f i) (x := (p, r)) hg.1 (by rw [hσp]; exact hg.2.1), hσp]
  simp only [h2] at h1
  exact h1.symm

theorem integral_ptCost_eq (𝔎 : Kernel S.L Y.equation) (B : ℕ) (h0 : a < 0 ∧ 0 < b) {p p' : ℚ}
    (h : SameSide a b p p') (r : ρ) :
    ∫ w, ptCost R 𝔎 f B (Y.pt (p, r)) w ∂R.ν = ∫ w, ptCost R 𝔎 f B (Y.pt (p', r)) w ∂R.ν := by
  obtain ⟨σ, hσ, hσ0, hσp⟩ := h.exists_shift_fix h0
  have hg := h.good h0
  have hσF : ∀ f ∈ Y.F, σ f = f := fun f hf => hσ f (Y.isOuter f hf)
  have h1 := integral_log_iSup_map R (preserves_shift σ) (fun i => aeval (Y.pt (p, r)) (f i))
    (g := fun u => |u|) continuous_abs.measurable
    (fun s hs u => by rw [abs_mul, abs_of_pos hs]) fun x => (integrable_log_iSup R x).abs
  have h2 (i : ι) : S.shift σ (aeval (Y.pt (p, r)) (f i)) = aeval (Y.pt (p', r)) (f i) := by
    rw [Y.shift_aeval_pt hσ hσ0 (f i) (x := (p, r)) hg.1 (by rw [hσp]; exact hg.2.1), hσp]
  simp only [h2] at h1
  have h3 (k : Fin 2) := integral_log_iSup_map R (preserves_shift σ) (fun _ : Unit => Y.pt (p, r) k)
    (g := fun u => max 0 u) (measurable_const.max measurable_id)
    (fun s hs u => by rw [mul_max_of_nonneg _ _ hs.le, mul_zero])
    fun x => (integrable_zero _ _ _).sup (integrable_log_iSup R x)
  have h4 (k : Fin 2) : S.shift σ (Y.pt (p, r) k) = Y.pt (p', r) k := by
    rw [Y.shift_pt hσF hσ0 (x := (p, r)) hg.1.1 hg.1.2 (by rw [hσp]; exact hg.2.1), hσp]
  simp only [h4, ciSup_unique] at h3
  have h5 (P : Fin 2 → S.L) : ∫ w, ptCost R 𝔎 f B P w ∂R.ν =
      ∫ w, polySize R 𝔎.g₀ w ∂R.ν + ∫ w, polySize R 𝔎.g₁ w ∂R.ν +
        (𝔎.g₀.totalDegree + 𝔎.g₁.totalDegree + 2 * B) * (∫ w, max 0 (lg R w (P 0)) ∂R.ν +
          ∫ w, max 0 (lg R w (P 1)) ∂R.ν) + ∫ w, |ptLogMax R f P w| ∂R.ν := by
    have i1 : Integrable (fun w => polySize R 𝔎.g₀ w) R.ν := integrable_polySize R _
    have i2 : Integrable (fun w => polySize R 𝔎.g₁ w) R.ν := integrable_polySize R _
    have i3 : Integrable (fun w => polySize R 𝔎.g₀ w + polySize R 𝔎.g₁ w) R.ν := i1.add i2
    have i4 (k : Fin 2) : Integrable (fun w => max 0 (lg R w (P k))) R.ν :=
      (integrable_zero _ _ _).sup (integrable_lg R _)
    have i5 : Integrable (fun w => (𝔎.g₀.totalDegree + 𝔎.g₁.totalDegree + 2 * B : ℝ) *
        (max 0 (lg R w (P 0)) + max 0 (lg R w (P 1)))) R.ν := ((i4 0).add (i4 1)).const_mul _
    have i6 : Integrable (fun w => |ptLogMax R f P w|) R.ν := (integrable_ptLogMax R f P).abs
    have i7 : Integrable (fun w => polySize R 𝔎.g₀ w + polySize R 𝔎.g₁ w +
        (𝔎.g₀.totalDegree + 𝔎.g₁.totalDegree + 2 * B : ℝ) *
          (max 0 (lg R w (P 0)) + max 0 (lg R w (P 1)))) R.ν := i3.add i5
    simp only [ptCost, ptSize]
    rw [integral_add i7 i6, integral_add i3 i5, integral_add i1 i2, integral_const_mul,
      integral_add (i4 0) (i4 1)]
  rw [h5, h5]
  have h6 := h3 0
  have h7 := h3 1
  simp only [lg, ptLogMax]
  rw [h1, h6, h7]

omit [Countable S.L] [Fintype ι] in
/-- If a polynomial does not vanish on the curve, then it does not vanish at the points of the
family. -/
theorem aeval_pt_ne_zero (h0 : a < 0 ∧ 0 < b) {Ψ : MvPolynomial (Fin 2) (S.sector a b {0})}
    {P : Fin 2 → S.L} (hP : aeval P Y.equation = 0) (hΨ : aeval P Ψ ≠ 0) {x : ℚ × ρ}
    (hx : Good a b x) : aeval (Y.pt x) Ψ ≠ 0 := by
  intro h
  refine hΨ ?_
  rw [aeval_eq_eval_map]
  refine Y.eval_eq_zero h0 (fun H => ?_) hP
  obtain ⟨v, hv, hvH, hvH'⟩ := exists_position_near h0 H hx
  have hg := hv.good h0
  refine ⟨(v, x.2), hg.1, hvH, hvH', ?_⟩
  obtain ⟨σ, hσ, hσ0, hσx⟩ := (SameSide.symm hv).exists_shift_fix h0
  have h1 := Y.shift_aeval_pt hσ hσ0 Ψ hx (by rw [hσx]; exact hg.1.1)
  rw [h, map_zero, hσx] at h1
  rw [← aeval_eq_eval_map, ← h1]

/-! ### Sums over points whose types repeat periodically -/

variable {s : ℕ} [NeZero s] {Z : CurveFamily S a b (Fin s)}

/-- The integral of the sum over the pairs of different points. -/
theorem hasInt_pairSum {A : Type*} [Fintype A] [DecidableEq A] (x : A → ℚ × ρ) :
    HasInt R.ν (Y.pairSum R x)
      (∑ i, ∑ j, if i = j then 0 else ∫ w, Y.nearTrivial R (x i) (x j) w ∂R.ν) := by
  refine HasInt.finsetSum fun i => HasInt.finsetSum fun j => ?_
  by_cases hij : i = j
  · simp only [hij, ite_true]
    exact .zero
  · simp only [hij, ite_false]
    exact ⟨Y.integrable_nearTrivial R _ _, rfl⟩

theorem sameOrder_half {z₀ p q : ℚ} (hz₀ : (a < z₀ ∧ z₀ < b) ∧ z₀ ≠ 0)
    (hp : SameSide a b p z₀) (hq : SameSide a b q z₀) (hpq : |q| < |p|) :
    SameOrder a b p q z₀ (z₀ / 2) := by
  have h1 := sameSide_div hz₀ 1
  rw [show ((1 : ℕ) : ℚ) + 1 = 2 by norm_num] at h1
  have hne : p ≠ q := fun h => hpq.ne (by rw [h])
  have hne' : z₀ ≠ z₀ / 2 := fun h => hz₀.2 (by linarith)
  have h2 : SameSide a b q (z₀ / 2) := by
    rcases hq with hq | hq <;> rcases h1 with h1 | h1
    · exact .inl ⟨hq.1, hq.2.1, h1.1, h1.2.1⟩
    · exact absurd hq.2.2.2 h1.2.2.1.not_gt
    · exact absurd hq.2.2.1 h1.2.2.2.not_gt
    · exact .inr ⟨hq.1, hq.2.1, h1.1, h1.2.1⟩
  refine ⟨hp, h2, hne, hne', ?_⟩
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · rw [abs_of_neg hp.2.1, abs_of_neg hq.2.1, neg_lt_neg_iff] at hpq
    simp only [hpq, true_iff]
    linarith [hp.2.2.2]
  · linarith [hp.2.2.2, hq.2.2.1]
  · linarith [hp.2.2.1, hq.2.2.2]
  · rw [abs_of_pos hp.1, abs_of_pos hq.1] at hpq
    simp only [hpq.not_gt, false_iff, not_lt]
    linarith [hp.2.2.1]

/-- The sum over the pairs of different points, if the positions approach `0` and the types repeat
periodically. -/
theorem le_integral_pairSum (h0 : a < 0 ∧ 0 < b) {I : ℝ} {z₀ : ℚ}
    (hz₀ : (a < z₀ ∧ z₀ < b) ∧ z₀ ≠ 0)
    (hI : ∑ r, ∑ r', ∫ w, Z.nearTrivial R (z₀, r) (z₀ / 2, r') w ∂R.ν = I)
    {A : Type*} [Fintype A] [DecidableEq A] {M : ℕ} (E : A ≃ Fin M) {q : A → ℚ}
    (hq : ∀ t, SameSide a b (q t) z₀) (hqE : ∀ t t', E t' < E t → |q t| < |q t'|) :
    (M / s : ℕ) * ((M / s : ℕ) - 1) * I ≤
      ∫ w, Z.pairSum R (fun t => (q t, Fin.ofNat s (E t))) w ∂R.ν := by
  rw [(Z.hasInt_pairSum R _).2, ← hI]
  refine (le_sum_type_pairs (fun r r' => integral_nonneg fun w =>
    Z.nearTrivial_nonneg R (z₀, r) (z₀ / 2, r') w) M).trans (le_of_eq ?_)
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun t' _ => ?_
  by_cases htt' : t = t'
  · simp [htt']
  · rw [ite_eq_right (E.injective.ne htt'), ite_eq_right htt']
    rcases lt_or_gt_of_ne (E.injective.ne htt') with h | h
    · rw [ite_eq_left h]
      exact (Z.integral_nearTrivial_eq R h0 (sameOrder_half hz₀ (hq t) (hq t') (hqE _ _ h)) _
        _).symm
    · rw [ite_eq_right h.not_gt]
      refine (Z.integral_nearTrivial_eq R h0 (sameOrder_half hz₀ (hq t') (hq t) (hqE _ _ h)) _
        _).symm.trans (integral_congr_ae (.of_forall fun w => ?_))
      exact Z.nearTrivial_comm R _ _ w

end CurveFamily

end P0160.System
