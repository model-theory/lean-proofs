module

public import Formalized.P0160.FamilyCollision
public import Formalized.P0160.Intervals
public import Formalized.P0160.PlaceIntegrals
public import Formalized.P0160.TrivialPlaces

/-!
# The integrals of the distances of pairs of points of a family

Let `Y` be a family of points of a plane curve in a system, and let `near x y = log⁺ (1 / δ)`, where
`δ` is the distance of the points `x` and `y`. The places are divided into two classes: those that
are trivial on the field `k` of the position `0`, and the others.

* `P0160.System.CurveFamily.integral_nearTrivial_eq`: the integral of `near x y` over the places
  that are trivial on `k` depends only on the types of `x` and `y` and on the order of the two
  positions and `0`.
* `P0160.System.CurveFamily.exists_integral_excess_le`: for every `ε > 0` there is an integrable
  function `g` such that the integral of `(near x y - g)⁺` over the places that are not trivial on
  `k` is at most `ε`, for all pairs of points in different positions.
-/

@[expose] public section

open MvPolynomial P0102 MeasureTheory Function Filter Topology

universe w

namespace P0160

section Point

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L} (R : H.Repr)

theorem ptDist_eq_iSup (P Q : Fin 2 → L) (w : R.Ω) :
    ptDist R P Q w = ⨆ k, R.abv w (P k - Q k) :=
  le_antisymm (max_le (le_ciSup (f := fun k => R.abv w (P k - Q k))
      (Set.finite_range _).bddAbove 0) (le_ciSup (f := fun k => R.abv w (P k - Q k))
      (Set.finite_range _).bddAbove 1)) (ciSup_le fun k => abv_le_ptDist R P Q w k)

theorem integrable_ptNear (P Q : Fin 2 → L) : Integrable (ptNear R P Q) R.ν := by
  have h1 : ptNear R P Q = fun w => max 0 (-Real.log (⨆ k, R.abv w (P k - Q k))) := by
    funext w
    rw [ptNear, ptDist_eq_iSup]
  rw [h1]
  exact (integrable_zero _ _ _).sup (integrable_log_iSup R _).neg

end Point

namespace System

/-- The positions `p`, `q`, `0` have the same order as the positions `p'`, `q'`, `0`, and all of
them lie in the interval. -/
def SameOrder (a b p q p' q' : ℚ) : Prop :=
  SameSide a b p p' ∧ SameSide a b q q' ∧ p ≠ q ∧ p' ≠ q' ∧ (p < q ↔ p' < q')

theorem SameOrder.exists_shift {a b p q p' q' : ℚ} (h : SameOrder a b p q p' q')
    (h0 : a < 0 ∧ 0 < b) : ∃ σ : ℚ ↪o ℚ, (∀ x, x < a ∨ b < x → σ x = x) ∧ σ 0 = 0 ∧
      σ p = p' ∧ σ q = q' := by
  -- we may assume that `p < q`
  have key {p q p' q' : ℚ} (hp : SameSide a b p p') (hq : SameSide a b q q') (hpq : p < q)
      (hpq' : p' < q') : ∃ σ : ℚ ↪o ℚ, (∀ x, x < a ∨ b < x → σ x = x) ∧ σ 0 = 0 ∧
        σ p = p' ∧ σ q = q' := by
    rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · rcases hq with ⟨h5, h6, h7, h8⟩ | ⟨h5, h6, h7, h8⟩
      · obtain ⟨σ, hσ, h9, h10⟩ := exists_shift_interval_two h1 hpq h6 h3 hpq' h8
        exact ⟨σ, fun x hx => hσ x (hx.imp le_of_lt fun h => (h0.2.trans h).le),
          hσ 0 (.inr le_rfl), h9, h10⟩
      · obtain ⟨σ, hσ, h9⟩ := exists_shift_interval (a := a) (b := 0) ⟨h1, h2⟩ ⟨h3, h4⟩
        obtain ⟨τ, hτ, h10⟩ := exists_shift_interval (a := 0) (b := b) ⟨h5, h6⟩ ⟨h7, h8⟩
        refine ⟨σ.trans τ, fun x hx => ?_, ?_, ?_, ?_⟩
        · change τ (σ x) = x
          rw [hσ x (hx.imp le_of_lt fun h => (h0.2.trans h).le),
            hτ x (hx.imp (fun h => (h.trans h0.1).le) le_of_lt)]
        · change τ (σ 0) = 0
          rw [hσ 0 (.inr le_rfl), hτ 0 (.inl le_rfl)]
        · change τ (σ p) = p'
          rw [h9, hτ p' (.inl h4.le)]
        · change τ (σ q) = q'
          rw [hσ q (.inr h5.le), h10]
    · rcases hq with ⟨h5, h6, h7, h8⟩ | ⟨h5, h6, h7, h8⟩
      · linarith
      · obtain ⟨σ, hσ, h9, h10⟩ := exists_shift_interval_two h1 hpq h6 h3 hpq' h8
        exact ⟨σ, fun x hx => hσ x (hx.imp (fun h => (h.trans h0.1).le) le_of_lt),
          hσ 0 (.inl le_rfl), h9, h10⟩
  obtain ⟨hp, hq, hpq, hpq', h⟩ := h
  rcases hpq.lt_or_gt with h1 | h1
  · exact key hp hq h1 (h.1 h1)
  · obtain ⟨σ, h2, h3, h4, h5⟩ := key hq hp h1
      (lt_of_le_of_ne (not_lt.1 fun h6 => h1.not_gt (h.2 h6)) hpq'.symm)
    exact ⟨σ, h2, h3, h5, h4⟩

namespace CurveFamily

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {ρ : Type} (Y : CurveFamily S a b ρ) (R : S.H.Repr)

/-- The integral of a function of the distance of two points of the family and of the absolute
values of the elements of the field of the position `0` depends only on the types and on the order
of the positions. -/
theorem integral_pair_eq [Countable S.L] (h0 : a < 0 ∧ 0 < b) {p q p' q' : ℚ}
    (h : SameOrder a b p q p' q') (r r' : ρ) {Ψ : ℝ → (S.sector a b {0} → ℝ) → ℝ}
    (hΨ : Measurable fun x : ℝ × _ => Ψ x.1 x.2)
    (hhom : ∀ s > 0, ∀ u v, 0 ≤ u → (∀ c, 0 ≤ v c) → Ψ (u ^ s) (fun c => v c ^ s) = s * Ψ u v)
    (hint : ∀ x y, Integrable
      (fun w => Ψ (ptDist R (Y.pt x) (Y.pt y) w) fun c => R.abv w c) R.ν) :
    ∫ w, Ψ (ptDist R (Y.pt (p, r)) (Y.pt (q, r')) w) (fun c => R.abv w c) ∂R.ν =
      ∫ w, Ψ (ptDist R (Y.pt (p', r)) (Y.pt (q', r')) w) (fun c => R.abv w c) ∂R.ν := by
  obtain ⟨σ, hσ, hσ0, hσp, hσq⟩ := h.exists_shift h0
  have hσK : ∀ c ∈ S.sector a b {0}, S.shift σ c = c := fun c hc =>
    shift_eq_self_of_mem_sector (by simpa using hσ0) hσ hc
  have hm : Measurable fun v : Fin 2 ⊕ S.sector a b {0} → ℝ =>
      Ψ (max (v (.inl 0)) (v (.inl 1))) fun c => v (.inr c) :=
    Measurable.comp (g := fun x : ℝ × (S.sector a b {0} → ℝ) => Ψ x.1 x.2)
      (f := fun v : Fin 2 ⊕ S.sector a b {0} → ℝ =>
        (max (v (.inl 0)) (v (.inl 1)), fun c => v (.inr c))) hΨ
      (((measurable_pi_apply (Sum.inl 0)).max (measurable_pi_apply (Sum.inl 1))).prodMk
        (Measurable.of_eval fun c => measurable_pi_apply (Sum.inr c)))
  obtain ⟨⟨hpg, hpg'⟩, hqg, hqg'⟩ : (((a < p ∧ p < b) ∧ p ≠ 0) ∧ (a < p' ∧ p' < b) ∧ p' ≠ 0) ∧
      ((a < q ∧ q < b) ∧ q ≠ 0) ∧ (a < q' ∧ q' < b) ∧ q' ≠ 0 := ⟨h.1.good h0, h.2.1.good h0⟩
  have hshift (k : Fin 2) : S.shift σ (Y.pt (p, r) k - Y.pt (q, r') k) =
      Y.pt (p', r) k - Y.pt (q', r') k := by
    have hσF : ∀ f ∈ Y.F, σ f = f := fun f hf => hσ f (Y.isOuter f hf)
    rw [map_sub, Y.shift_pt hσF hσ0 hpg.1 hpg.2 (by rw [hσp]; exact hpg'.1),
      Y.shift_pt hσF hσ0 hqg.1 hqg.2 (by rw [hσq]; exact hqg'.1), hσp, hσq]
  have h1 := integral_law_abv R (preserves_shift σ)
    (X := Fin 2 ⊕ S.sector a b {0}) (Sum.elim (fun k => Y.pt (p, r) k - Y.pt (q, r') k)
      fun c => (c : S.L))
    (Ψ := fun v => Ψ (max (v (.inl 0)) (v (.inl 1))) fun c => v (.inr c)) hm
    (fun s v hs hv => by
      rw [← hhom s hs _ _ (le_max_of_le_left (hv _)) fun c => hv _]
      congr 1
      rcases le_total (v (.inl 0)) (v (.inl 1)) with h | h
      · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow (hv _) h hs.le)]
      · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow (hv _) h hs.le)])
    (by
      simp only [Sum.elim_inl, Sum.elim_inr, hshift]
      refine (integrable_congr (.of_forall fun w => ?_)).1 (hint (p', r) (q', r'))
      refine congrArg (Ψ _) (funext fun c => ?_)
      rw [hσK c c.2])
    (hint (p, r) (q, r'))
  simp only [Sum.elim_inl, Sum.elim_inr, hshift] at h1
  refine h1.symm.trans (integral_congr_ae (.of_forall fun w => ?_))
  refine congrArg (Ψ _) (funext fun c => ?_)
  rw [hσK c c.2]

open Classical in
/-- The function `near x y` at the places that are trivial on the field of the position `0`, and
`0` at the other places. -/
noncomputable def nearTrivial (x y : ℚ × ρ) (w : R.Ω) : ℝ :=
  if IsTrivial R a b {0} w then ptNear R (Y.pt x) (Y.pt y) w else 0

open Classical in
/-- The part of `near x y` that is larger than the function `g`, at the places that are not trivial
on the field of the position `0`, and `0` at the other places. -/
noncomputable def excess (g : R.Ω → ℝ) (x y : ℚ × ρ) (w : R.Ω) : ℝ :=
  if IsTrivial R a b {0} w then 0 else max 0 (ptNear R (Y.pt x) (Y.pt y) w - g w)

theorem excess_nonneg (g : R.Ω → ℝ) (x y : ℚ × ρ) (w : R.Ω) : 0 ≤ Y.excess R g x y w := by
  rw [excess]
  split
  exacts [le_rfl, le_max_left _ _]

theorem nearTrivial_nonneg (x y : ℚ × ρ) (w : R.Ω) : 0 ≤ Y.nearTrivial R x y w := by
  rw [nearTrivial]
  split
  exacts [ptNear_nonneg R _ _ w, le_rfl]

theorem nearTrivial_comm (x y : ℚ × ρ) (w : R.Ω) :
    Y.nearTrivial R x y w = Y.nearTrivial R y x w := by
  rw [nearTrivial, nearTrivial, ptNear_comm]

variable [Countable S.L]

theorem integrable_nearTrivial (x y : ℚ × ρ) : Integrable (Y.nearTrivial R x y) R.ν := by
  classical
  have h1 : Y.nearTrivial R x y =
      {w | IsTrivial R a b {0} w}.indicator (ptNear R (Y.pt x) (Y.pt y)) := by
    funext w
    rw [nearTrivial, Set.indicator_apply]
    congr
  rw [h1]
  exact (integrable_ptNear R _ _).indicator (measurableSet_isTrivial R {0})

theorem integrable_excess {g : R.Ω → ℝ} (hg : Integrable g R.ν) (x y : ℚ × ρ) :
    Integrable (Y.excess R g x y) R.ν := by
  classical
  have h1 : Y.excess R g x y =
      {w | IsTrivial R a b {0} w}ᶜ.indicator
        fun w => max 0 (ptNear R (Y.pt x) (Y.pt y) w - g w) := by
    funext w
    rw [excess, Set.indicator_apply]
    by_cases h : IsTrivial R a b {0} w <;> simp [h]
  rw [h1]
  exact ((integrable_zero _ _ _).sup ((integrable_ptNear R _ _).sub hg)).indicator
    (measurableSet_isTrivial R {0}).compl

/-! ### The two integrals -/

omit [Countable S.L] in
private theorem measurableSet_forall_log [Countable S.L] :
    MeasurableSet {x : ℝ × (S.sector a b {0} → ℝ) | ∀ c, Real.log (x.2 c) = 0} := by
  have : {x : ℝ × (S.sector a b {0} → ℝ) | ∀ c, Real.log (x.2 c) = 0} =
      ⋂ c, {x | Real.log (x.2 c) = 0} := by
    ext x
    simp
  rw [this]
  exact MeasurableSet.iInter fun c => (Real.measurable_log.comp
    ((measurable_pi_apply c).comp measurable_snd)) (measurableSet_singleton 0)

/-- The integral of `near x y` over the places that are trivial on the field of the position `0`
depends only on the types and on the order of the positions. -/
theorem integral_nearTrivial_eq (h0 : a < 0 ∧ 0 < b) {p q p' q' : ℚ}
    (h : SameOrder a b p q p' q') (r r' : ρ) :
    ∫ w, Y.nearTrivial R (p, r) (q, r') w ∂R.ν =
      ∫ w, Y.nearTrivial R (p', r) (q', r') w ∂R.ν := by
  classical
  let Ψ (u : ℝ) (v : S.sector a b {0} → ℝ) : ℝ :=
    if ∀ c, Real.log (v c) = 0 then max 0 (-Real.log u) else 0
  have h1 (x y : ℚ × ρ) : Y.nearTrivial R x y =
      fun w => Ψ (ptDist R (Y.pt x) (Y.pt y) w) fun c => R.abv w c := by
    funext w
    simp only [nearTrivial, Ψ, IsTrivial, Subtype.forall]
    rfl
  rw [h1, h1]
  refine Y.integral_pair_eq R h0 h r r' (Ψ := Ψ) ?_ (fun s hs u v hu hv => ?_)
    fun x y => by
      rw [← h1]
      exact Y.integrable_nearTrivial R x y
  · exact Measurable.ite measurableSet_forall_log (measurable_const.max
      (Real.measurable_log.comp measurable_fst).neg) measurable_const
  · simp only [Ψ, log_eq_zero_rpow_iff (hv _) hs, log_rpow_of_nonneg hu hs]
    split
    · rw [mul_max_of_nonneg _ _ hs.le, mul_zero, mul_neg]
    · rw [mul_zero]

theorem integral_excess_eq (h0 : a < 0 ∧ 0 < b) (c : ℕ → S.sector a b {0}) (n : ℕ)
    {p q p' q' : ℚ} (h : SameOrder a b p q p' q') (r r' : ρ) :
    ∫ w, Y.excess R (outerSum R (fun i => c i) n) (p, r) (q, r') w ∂R.ν =
      ∫ w, Y.excess R (outerSum R (fun i => c i) n) (p', r) (q', r') w ∂R.ν := by
  classical
  let Ψ (u : ℝ) (v : S.sector a b {0} → ℝ) : ℝ :=
    if ∀ c, Real.log (v c) = 0 then 0 else
      max 0 (max 0 (-Real.log u) - n * ∑ i ∈ Finset.range n, |Real.log (v (c i))|)
  have h1 (x y : ℚ × ρ) : Y.excess R (outerSum R (fun i => c i) n) x y =
      fun w => Ψ (ptDist R (Y.pt x) (Y.pt y) w) fun c => R.abv w c := by
    funext w
    simp only [excess, Ψ, IsTrivial, Subtype.forall]
    rfl
  rw [h1, h1]
  refine Y.integral_pair_eq R h0 h r r' (Ψ := Ψ) ?_ (fun s hs u v hu hv => ?_)
    fun x y => by
      rw [← h1]
      exact Y.integrable_excess R (integrable_outerSum R _ n) x y
  · refine Measurable.ite measurableSet_forall_log measurable_const (measurable_const.max
      ((measurable_const.max (Real.measurable_log.comp measurable_fst).neg).sub
        ((Finset.measurable_fun_sum _ fun i _ => ?_).const_mul _)))
    exact continuous_abs.measurable.comp (Real.measurable_log.comp
      ((measurable_pi_apply (c i)).comp measurable_snd))
  · by_cases h : ∀ c, Real.log (v c) = 0
    · have h' : ∀ c, Real.log (v c ^ s) = 0 := fun c => (log_eq_zero_rpow_iff (hv c) hs).2 (h c)
      simp only [Ψ, h, h', implies_true, ite_true, mul_zero]
    · have h' : ¬ ∀ c, Real.log (v c ^ s) = 0 := fun h' =>
        h fun c => (log_eq_zero_rpow_iff (hv c) hs).1 (h' c)
      have h2 : Ψ (u ^ s) (fun c => v c ^ s) = max 0 (max 0 (-Real.log (u ^ s)) -
          n * ∑ i ∈ Finset.range n, |Real.log (v (c i) ^ s)|) := ite_eq_right h'
      have h3 : Ψ u v = max 0 (max 0 (-Real.log u) -
          n * ∑ i ∈ Finset.range n, |Real.log (v (c i))|) := ite_eq_right h
      simp only [h2, h3, log_rpow_of_nonneg hu hs, log_rpow_of_nonneg (hv _) hs, abs_mul,
        abs_of_pos hs, ← Finset.mul_sum]
      rw [mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, mul_max_of_nonneg _ _ hs.le, mul_zero,
        mul_neg, mul_left_comm]

theorem tendsto_integral_excess {c : ℕ → S.sector a b {0}} (hc : Surjective c) (x y : ℚ × ρ) :
    Tendsto (fun n => ∫ w, Y.excess R (outerSum R (fun i => c i) n) x y w ∂R.ν) atTop (𝓝 0) := by
  classical
  have h1 : Tendsto (fun n => ∫ w, Y.excess R (outerSum R (fun i => c i) n) x y w ∂R.ν) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂R.ν)) := by
    refine tendsto_integral_of_dominated_convergence (ptNear R (Y.pt x) (Y.pt y))
      (fun n => (Y.integrable_excess R (integrable_outerSum R _ n) x y).aestronglyMeasurable)
      (integrable_ptNear R _ _) (fun n => .of_forall fun w => ?_) (.of_forall fun w => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (Y.excess_nonneg R _ _ _ _), excess]
      split
      · exact ptNear_nonneg R _ _ w
      · exact max_le (ptNear_nonneg R _ _ w) (sub_le_self _ (outerSum_nonneg R _ n w))
    · by_cases hw : IsTrivial R a b {0} w
      · simp only [excess, hw, ite_true]
        exact tendsto_const_nhds
      · refine tendsto_const_nhds.congr' ?_
        simp only [IsTrivial, not_forall] at hw
        obtain ⟨d, hd, hdw⟩ := hw
        obtain ⟨i, hi⟩ := hc ⟨d, hd⟩
        have h2 : 0 < |lg R w d| := abs_pos.2 hdw
        filter_upwards [eventually_ge_atTop (i + 1),
          eventually_ge_atTop ⌈ptNear R (Y.pt x) (Y.pt y) w / |lg R w d|⌉₊] with n hn hn'
        rw [excess]
        split
        · rfl
        · refine (max_eq_left (sub_nonpos.2 ?_)).symm
          have h3 : |lg R w d| ≤ ∑ i ∈ Finset.range n, |lg R w (c i)| := by
            have := Finset.single_le_sum (f := fun i => |lg R w (c i)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (show i < n by lia))
            simpa only [hi] using this
          calc ptNear R (Y.pt x) (Y.pt y) w =
                ptNear R (Y.pt x) (Y.pt y) w / |lg R w d| * |lg R w d| :=
                (div_mul_cancel₀ _ h2.ne').symm
            _ ≤ n * ∑ i ∈ Finset.range n, |lg R w (c i)| := by
                refine mul_le_mul ((Nat.le_ceil _).trans (by exact_mod_cast hn')) h3 h2.le
                  (Nat.cast_nonneg _)
  rwa [integral_zero] at h1

/-- Every pair of different positions has the same order as one of finitely many pairs. -/
theorem _root_.P0160.System.exists_sameOrder {a b : ℚ} (h0 : a < 0 ∧ 0 < b) {p q : ℚ}
    (hp : (a < p ∧ p < b) ∧ p ≠ 0) (hq : (a < q ∧ q < b) ∧ q ≠ 0) (hpq : p ≠ q) :
    ∃ p' ∈ ({a / 2, a / 3, b / 3, b / 2} : Finset ℚ),
      ∃ q' ∈ ({a / 2, a / 3, b / 3, b / 2} : Finset ℚ), SameOrder a b p q p' q' := by
  obtain ⟨ha, hb⟩ := h0
  have h1 : a < a / 2 ∧ a / 2 < 0 ∧ a < a / 3 ∧ a / 3 < 0 ∧ a / 2 < a / 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have h2 : 0 < b / 2 ∧ b / 2 < b ∧ 0 < b / 3 ∧ b / 3 < b ∧ b / 3 < b / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  rcases hp.2.lt_or_gt with h3 | h3 <;> rcases hq.2.lt_or_gt with h4 | h4
  · rcases hpq.lt_or_gt with h5 | h5
    · exact ⟨a / 2, by simp, a / 3, by simp, .inl ⟨hp.1.1, h3, h1.1, h1.2.1⟩,
        .inl ⟨hq.1.1, h4, h1.2.2.1, h1.2.2.2.1⟩, hpq, h1.2.2.2.2.ne, by simp [h5, h1.2.2.2.2]⟩
    · exact ⟨a / 3, by simp, a / 2, by simp, .inl ⟨hp.1.1, h3, h1.2.2.1, h1.2.2.2.1⟩,
        .inl ⟨hq.1.1, h4, h1.1, h1.2.1⟩, hpq, h1.2.2.2.2.ne',
        by simp [h5.not_gt, h1.2.2.2.2.not_gt]⟩
  · exact ⟨a / 2, by simp, b / 2, by simp, .inl ⟨hp.1.1, h3, h1.1, h1.2.1⟩,
      .inr ⟨h4, hq.1.2, h2.1, h2.2.1⟩, hpq, (h1.2.1.trans h2.1).ne,
      by simp [h3.trans h4, h1.2.1.trans h2.1]⟩
  · exact ⟨b / 2, by simp, a / 2, by simp, .inr ⟨h3, hp.1.2, h2.1, h2.2.1⟩,
      .inl ⟨hq.1.1, h4, h1.1, h1.2.1⟩, hpq, (h1.2.1.trans h2.1).ne',
      by simp [(h4.trans h3).not_gt, (h1.2.1.trans h2.1).not_gt]⟩
  · rcases hpq.lt_or_gt with h5 | h5
    · exact ⟨b / 3, by simp, b / 2, by simp, .inr ⟨h3, hp.1.2, h2.2.2.1, h2.2.2.2.1⟩,
        .inr ⟨h4, hq.1.2, h2.1, h2.2.1⟩, hpq, h2.2.2.2.2.ne, by simp [h5, h2.2.2.2.2]⟩
    · exact ⟨b / 2, by simp, b / 3, by simp, .inr ⟨h3, hp.1.2, h2.1, h2.2.1⟩,
        .inr ⟨h4, hq.1.2, h2.2.2.1, h2.2.2.2.1⟩, hpq, h2.2.2.2.2.ne',
        by simp [h5.not_gt, h2.2.2.2.2.not_gt]⟩

/-- At the places that are not trivial on the field of the position `0` the function `near x y` is
bounded by an integrable function `g`, up to a function of small integral. The function `g` is the
same for all pairs of points in different positions. -/
theorem exists_integral_excess_le [Finite ρ] (h0 : a < 0 ∧ 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : R.Ω → ℝ, (∀ w, 0 ≤ g w) ∧ Integrable g R.ν ∧ ∀ x y : ℚ × ρ, Good a b x → Good a b y →
      x.1 ≠ y.1 → ∫ w, Y.excess R g x y w ∂R.ν ≤ ε := by
  classical
  obtain ⟨c, hc⟩ := exists_surjective_nat (S.sector a b {0})
  let T : Finset ℚ := {a / 2, a / 3, b / 3, b / 2}
  have h1 : ∀ᶠ n in atTop, ∀ z : (T × ρ) × (T × ρ),
      ∫ w, Y.excess R (outerSum R (fun i => c i) n) (z.1.1, z.1.2) (z.2.1, z.2.2) w ∂R.ν ≤ ε :=
    eventually_all.2 fun z => (Y.tendsto_integral_excess R hc _ _).eventually (ge_mem_nhds hε)
  obtain ⟨n, hn⟩ := h1.exists
  refine ⟨outerSum R (fun i => c i) n, outerSum_nonneg R _ n, integrable_outerSum R _ n,
    fun x y hx hy hxy => ?_⟩
  obtain ⟨p', hp', q', hq', h⟩ := exists_sameOrder h0 hx hy hxy
  exact (Y.integral_excess_eq R h0 c n h x.2 y.2).trans_le
    (hn ((⟨p', hp'⟩, x.2), (⟨q', hq'⟩, y.2)))

end CurveFamily

end System

end P0160
