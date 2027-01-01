module

public import Formalized.P0160.Codimension
public import Formalized.P0160.Limit
public import Formalized.P0160.LimitInequality

/-!
# Two independent conditions are almost never satisfied at the same place: the limit

We finish the proof of the statement that is described in `Formalized.P0160.Codimension`. The
logarithm of the absolute value of the determinant is estimated at almost every place
(`P0160.System.CodimData.ae_lg_det_le`). By the product formula its integral is `0`. The integral
of the upper bound is at most `N D A + N log₂ N B - N n G / 2`, where `N` is the number of the
rows, `n` is the number of the copies of the coefficients, which can be chosen of order `D ^ 2`, and
`G` is the integral of the function that measures the simultaneous zeros. So `G = 0`
(`P0160.System.CodimData.ae_coll_eq_zero`).
-/

@[expose] public section

open P0102 MeasureTheory Function MvPolynomial

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

/-- The theorem on places that are trivial on the fields of two positions, but not on the field of
both, for all positions and all finite sets simultaneously. -/
theorem ae_forall_isTrivial_of_pair [Countable S.L] (R : S.H.Repr) (a b : ℚ) :
    ∀ᵐ w ∂R.ν, ∀ (p q : ℚ) (J : Finset ℚ), a < p ∧ p < b → a < q ∧ q < b → p ≠ q →
      (∀ i ∈ J, a < i ∧ i < b) → ¬ (p ∈ J ∧ q ∈ J) → IsTrivial R a b {p} w →
        IsTrivial R a b {q} w → ¬ IsTrivial R a b {p, q} w → IsTrivial R a b J w := by
  refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ae_all_iff.2 fun J => ?_
  by_cases h : (a < p ∧ p < b) ∧ (a < q ∧ q < b) ∧ p ≠ q ∧ (∀ i ∈ J, a < i ∧ i < b) ∧
      ¬ (p ∈ J ∧ q ∈ J)
  · obtain ⟨hp, hq, hpq, hJ, hpqJ⟩ := h
    exact (ae_isTrivial_of_pair R hp hq hpq hJ hpqJ).mono fun w hw _ _ _ _ _ => hw
  · exact .of_forall fun w h1 h2 h3 h4 h5 => absurd ⟨h1, h2, h3, h4, h5⟩ h

namespace CodimData

variable {s : ℚ} {d : ℕ} (𝔇 : CodimData S a b s d) (R : S.H.Repr) {n D m : ℕ}
  {I B : Type} [Fintype I] [Fintype B] [DecidableEq B] {ℓ : I → Box d D → S.sector a b {s}}
  {j : Fin n → ℚ} {β : B → Fin n × I} {c : Fin m → ℚ} {T : Finset S.L} {s₀ : ℕ}
  {μ : I → S.L}

/-- The estimate at a place at which one copy of `(z, y₁, y₂)` is close to a common zero. -/
theorem lg_det_le_of_coll (h0 : a < 0 ∧ 0 < b) (hs : a < s ∧ s < b)
    (hid : ∀ ν, ∃ Q ∈ Algebra.adjoin (S.sector a b {s}) (Set.range 𝔇.z ∪ {𝔇.y₁, 𝔇.y₂}),
      ∃ Q' ∈ Algebra.adjoin (S.sector a b {s}) (Set.range 𝔇.z ∪ {𝔇.y₁, 𝔇.y₂}),
        𝔇.lead₁ ^ D * 𝔇.lead₂ ^ D * boxMon 𝔇.z 𝔇.y₁ 𝔇.y₂ ν =
          ∑ i, (ℓ i ν : S.L) * μ i + 𝔇.val₁ * Q + 𝔇.val₂ * Q')
    (hspan : ∀ l i, (fun ν => S.copy a b s (j l) (ℓ i ν)) ∈ Submodule.span S.L
      (Set.range fun (i : B) ν => S.copy a b s (j (β i).1) (ℓ (β i).2 ν)))
    (hc : ∀ k, a < c k ∧ c k < b) (hj : ∀ l, a < j l ∧ j l < b)
    (E : B ⊕ Fin m ≃ Box d D) (hδ : (Matrix.of fun t t' => 𝔇.row ℓ j β c t (E t')).det ≠ 0)
    {k : Fin m} {l : Fin n} {σ : ℚ ↪o ℚ} (hσ : ∀ q, q < a ∨ b < q → σ q = q) (hσ0 : σ 0 = c k)
    (hσs : σ s = j l) {w : R.Ω} (hpos : 0 < 𝔇.coll R (S.shift σ) w)
    (hJ : ∀ J : Finset ℚ, (∀ i ∈ J, a < i ∧ i < b) → ¬ (c k ∈ J ∧ j l ∈ J) → IsTrivial R a b J w)
    (hck : ∀ l, c k ≠ j l) (hjl : ∀ k, c k ≠ j l) :
    lg R w (Matrix.of fun t t' => 𝔇.row ℓ j β c t (E t')).det ≤ -𝔇.coll R (S.shift σ) w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := 𝔇.of_coll_pos hpos
  have hna : IsNonarchimedean (R.abv w) :=
    (hJ ∅ (by simp) (by simp)).isNonarchimedean
  have hle {u : S.L} (h : lg R w u = 0) : R.abv w u ≤ 1 := by
    by_cases hu : u = 0
    · rw [hu, map_zero]
      exact zero_le_one
    · rw [← exp_lg R w hu, h, Real.exp_zero]
  have hc1 {u : S.L} (hu : u ∈ S.sector a b {0}) (k' : Fin m) :
      R.abv w (S.copy a b 0 (c k') u) ≤ 1 := by
    refine (hJ {c k'} (by simpa using hc k') fun h => ?_).abv_le_one (copy_mem h0 (hc k') hu)
    exact hjl k' (Finset.mem_singleton.1 h.2).symm
  have hj1 {u : S.L} (hu : u ∈ S.sector a b {s}) (l' : Fin n) :
      R.abv w (S.copy a b s (j l') u) ≤ 1 := by
    refine (hJ {j l'} (by simpa using hj l') fun h => ?_).abv_le_one (copy_mem hs (hj l') hu)
    exact hck l' (Finset.mem_singleton.1 h.1)
  have hσc {u : S.L} (hu : u ∈ S.sector a b {0}) : S.shift σ u = S.copy a b 0 (c k) u :=
    shift_eq_copy hσ h0 (hc k) hσ0 hu
  have hσj {u : S.L} (hu : u ∈ S.sector a b {s}) : S.shift σ u = S.copy a b s (j l) u :=
    shift_eq_copy hσ hs (hj l) hσs hu
  rw [← Real.log_exp (-𝔇.coll R (S.shift σ) w)]
  refine Real.log_le_log ((R.abv w).pos hδ) ?_
  -- the combination of the other rows
  refine abv_det_le_of_row_congr hna (Real.exp_pos _).le (by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (by linarith))
    (s₀ := .inr k) (c := S.shift σ 𝔇.lead₁ ^ D * S.shift σ 𝔇.lead₂ ^ D)
    (u := ∑ i, S.shift σ (μ i) • fun t' => S.copy a b s (j l) (ℓ i (E t')))
    (fun t t' => ?_) ?_ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_) fun t' => ?_
  · rcases t with i | k'
    · exact hj1 (Subtype.coe_prop _) _
    · exact hc1 (𝔇.boxMon_mem _) _
  · rw [map_mul, map_pow, map_pow, h3, h4, one_pow, one_mul]
  · -- a linear map that renumbers the columns
    let φ : (Box d D → S.L) →ₗ[S.L] (B ⊕ Fin m → S.L) := LinearMap.funLeft S.L S.L E
    have h7 := Submodule.mem_map_of_mem (f := φ) (hspan l i)
    rw [Submodule.map_span] at h7
    refine Submodule.span_mono ?_ h7
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨.inl i, by simp, rfl⟩
  · obtain ⟨Q, hQ, Q', hQ', h7⟩ := hid (E t')
    have hint := 𝔇.abv_le_one_of_mem_adjoin (ρ := S.shift σ) hna (fun u hu => hle (h1 u hu))
      fun u hu => hle (h2 u hu)
    have h8 : S.shift σ 𝔇.lead₁ ^ D * S.shift σ 𝔇.lead₂ ^ D *
        (Matrix.of fun t t' => 𝔇.row ℓ j β c t (E t')) (.inr k) t' -
          (∑ i, S.shift σ (μ i) • fun t' => S.copy a b s (j l) (ℓ i (E t'))) t' =
            S.shift σ 𝔇.val₁ * S.shift σ Q + S.shift σ 𝔇.val₂ * S.shift σ Q' := by
      have h9 := congrArg (S.shift σ) h7
      simp only [map_mul, map_pow, map_add, map_sum] at h9
      have h10 : (Matrix.of fun t t' => 𝔇.row ℓ j β c t (E t')) (.inr k) t' =
          S.shift σ (boxMon 𝔇.z 𝔇.y₁ 𝔇.y₂ (E t')) := (hσc (𝔇.boxMon_mem _)).symm
      rw [h10, h9, Finset.sum_apply]
      have h11 : ∑ i, (S.shift σ (μ i) • fun t' => S.copy a b s (j l) (ℓ i (E t'))) t' =
          ∑ i, S.shift σ (ℓ i (E t') : S.L) * S.shift σ (μ i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, hσj (Subtype.coe_prop _), mul_comm]
      rw [h11]
      ring
    rw [h8]
    refine (hna _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul h5 (hint Q hQ) ((R.abv w).nonneg _) (Real.exp_pos _).le).trans_eq
        (mul_one _)
    · rw [map_mul]
      exact (mul_le_mul h6 (hint Q' hQ') ((R.abv w).nonneg _) (Real.exp_pos _).le).trans_eq
        (mul_one _)

omit [Fintype I] in
/-- The general estimate. -/
theorem lg_det_le
    (hℓ : ∀ i ν, ∀ (v : AbsoluteValue S.L ℝ) (t : ℝ), Tame v t →
      v (ℓ i ν) ≤ Real.exp ((2 * D : ℕ) * (setSize T v + Real.logb 2 (2 * s₀) * t)))
    (E : B ⊕ Fin m ≃ Box d D) (hδ : (Matrix.of fun t t' => 𝔇.row ℓ j β c t (E t')).det ≠ 0)
    (w : R.Ω) : lg R w (Matrix.of fun t t' => 𝔇.row ℓ j β c t (E t')).det ≤
      ∑ i, (2 * D : ℕ) * coeffSize a b s T s₀ R (j (β i).1) w + ∑ k, D * 𝔇.pointSize R (c k) w +
        Real.logb 2 (Fintype.card (B ⊕ Fin m)).factorial * two R w := by
  let rs : B ⊕ Fin m → ℝ := Sum.elim (fun i => (2 * D : ℕ) * coeffSize a b s T s₀ R (j (β i).1) w)
    fun k => D * 𝔇.pointSize R (c k) w
  have hrs (t t') : R.abv w ((Matrix.of fun t t' => 𝔇.row ℓ j β c t (E t')) t t') ≤
      Real.exp (rs t) := by
    rcases t with i | k
    · exact hℓ (β i).2 (E t') _ _ (tame_comp R w (S.copy a b s (j (β i).1)))
    · have h1 := abv_boxMon_le R w (fun l => S.copy a b 0 (c k) (𝔇.z l))
        (S.copy a b 0 (c k) 𝔇.y₁) (S.copy a b 0 (c k) 𝔇.y₂) (E t')
      rwa [← map_boxMon] at h1
  rw [← Real.exp_le_exp, exp_lg R w hδ]
  refine abv_det_le R w _ fun σ => ?_
  calc ∏ t, R.abv w ((Matrix.of fun t t' => 𝔇.row ℓ j β c t (E t')) (σ t) t)
      ≤ ∏ t, Real.exp (rs (σ t)) :=
        Finset.prod_le_prod₀ (fun _ _ => (R.abv w).nonneg _) fun t _ => hrs _ _
    _ = Real.exp (∑ t, rs t) := by rw [← Real.exp_sum, Equiv.sum_comp σ rs]
    _ = _ := by rw [Fintype.sum_sum_type]; rfl

/-- The estimate at almost every place. The double sum has at most one term that is not zero. -/
theorem ae_lg_det_le [Countable S.L] (h0 : a < 0 ∧ 0 < b) (hs : a < s ∧ s < b)
    (hℓ : ∀ i ν, ∀ (v : AbsoluteValue S.L ℝ) (t : ℝ), Tame v t →
      v (ℓ i ν) ≤ Real.exp ((2 * D : ℕ) * (setSize T v + Real.logb 2 (2 * s₀) * t)))
    (hid : ∀ ν, ∃ Q ∈ Algebra.adjoin (S.sector a b {s}) (Set.range 𝔇.z ∪ {𝔇.y₁, 𝔇.y₂}),
      ∃ Q' ∈ Algebra.adjoin (S.sector a b {s}) (Set.range 𝔇.z ∪ {𝔇.y₁, 𝔇.y₂}),
        𝔇.lead₁ ^ D * 𝔇.lead₂ ^ D * boxMon 𝔇.z 𝔇.y₁ 𝔇.y₂ ν =
          ∑ i, (ℓ i ν : S.L) * μ i + 𝔇.val₁ * Q + 𝔇.val₂ * Q')
    (hspan : ∀ l i, (fun ν => S.copy a b s (j l) (ℓ i ν)) ∈ Submodule.span S.L
      (Set.range fun (i : B) ν => S.copy a b s (j (β i).1) (ℓ (β i).2 ν)))
    (hc : ∀ k, a < c k ∧ c k < b) (hj : ∀ l, a < j l ∧ j l < b) (hci : Injective c)
    (hji : Injective j) (hcj : ∀ k l, c k ≠ j l)
    (E : B ⊕ Fin m ≃ Box d D) (hδ : (Matrix.of fun t t' => 𝔇.row ℓ j β c t (E t')).det ≠ 0)
    {σ : Fin m → Fin n → ℚ ↪o ℚ} (hσ : ∀ k l q, q < a ∨ b < q → σ k l q = q)
    (hσ0 : ∀ k l, σ k l 0 = c k) (hσs : ∀ k l, σ k l s = j l) :
    ∀ᵐ w ∂R.ν, lg R w (Matrix.of fun t t' => 𝔇.row ℓ j β c t (E t')).det ≤
      ∑ i, (2 * D : ℕ) * coeffSize a b s T s₀ R (j (β i).1) w + ∑ k, D * 𝔇.pointSize R (c k) w +
        Real.logb 2 (Fintype.card (B ⊕ Fin m)).factorial * two R w -
          ∑ k, ∑ l, 𝔇.coll R (S.shift (σ k l)) w := by
  filter_upwards [ae_forall_isTrivial_of_pair R a b] with w hw
  have hnot {k l} (hpos : 0 < 𝔇.coll R (S.shift (σ k l)) w) : ¬ IsTrivial R a b {c k, j l} w := by
    intro h
    obtain ⟨-, -, -, -, h5, -, h7⟩ := 𝔇.of_coll_pos hpos
    have h8 := shift_mem_sector_map (hσ k l) 𝔇.val₁_mem
    have h9 : ({0, s} : Finset ℚ).map (σ k l).toEmbedding = {c k, j l} := by
      rw [Finset.map_insert, Finset.map_singleton]
      congr 1
      · exact hσ0 k l
      · exact congrArg _ (hσs k l)
    rw [h9] at h8
    rw [h.abv_eq_one h8 h7] at h5
    have h10 : Real.exp (-𝔇.coll R (S.shift (σ k l)) w) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    exact absurd h5 (not_le.2 h10)
  -- a place at which one of the functions is positive
  have htriv {k l} (hpos : 0 < 𝔇.coll R (S.shift (σ k l)) w) {J : Finset ℚ}
      (hJ : ∀ i ∈ J, a < i ∧ i < b) (hJ' : ¬ (c k ∈ J ∧ j l ∈ J)) : IsTrivial R a b J w := by
    obtain ⟨h1, h2, -⟩ := 𝔇.of_coll_pos hpos
    refine hw (c k) (j l) J (hc k) (hj l) (hcj k l) hJ hJ' ?_ ?_ (hnot hpos)
    · refine (isTrivial_iff_copy h0 (hc k)).2 fun u hu => ?_
      rw [← shift_eq_copy (hσ k l) h0 (hc k) (hσ0 k l) hu]
      exact h1 u hu
    · refine (isTrivial_iff_copy hs (hj l)).2 fun u hu => ?_
      rw [← shift_eq_copy (hσ k l) hs (hj l) (hσs k l) hu]
      exact h2 u hu
  by_cases h : ∃ k l, 0 < 𝔇.coll R (S.shift (σ k l)) w
  · obtain ⟨k, l, hpos⟩ := h
    have h1 := 𝔇.lg_det_le_of_coll R h0 hs hid hspan hc hj E hδ (hσ k l) (hσ0 k l) (hσs k l) hpos
      (fun J hJ hJ' => htriv hpos hJ hJ') (hcj k) fun k => hcj k l
    -- the other functions vanish
    have h2 : ∑ k', ∑ l', 𝔇.coll R (S.shift (σ k' l')) w = 𝔇.coll R (S.shift (σ k l)) w := by
      have h3 (k' l') (hne : ¬ (k' = k ∧ l' = l)) : 𝔇.coll R (S.shift (σ k' l')) w = 0 := by
        by_contra h4
        have h5 := lt_of_le_of_ne (𝔇.coll_nonneg R _ w) (Ne.symm h4)
        refine hnot hpos (htriv h5 (J := {c k, j l}) (fun i hi => ?_) fun ⟨h6, h7⟩ => hne ?_)
        · rcases Finset.mem_insert.1 hi with rfl | hi
          · exact hc k
          · rw [Finset.mem_singleton.1 hi]
            exact hj l
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h6 h7
          exact ⟨hci (h6.resolve_right (hcj k' l)), hji (h7.resolve_left (hcj k l').symm)⟩
      rw [Finset.sum_eq_single k (fun k' _ hk' => Finset.sum_eq_zero fun l' _ =>
        h3 k' l' fun h => hk' h.1) (fun h => absurd (Finset.mem_univ k) h),
        Finset.sum_eq_single l (fun l' _ hl' => h3 k l' fun h => hl' h.2)
          fun h => absurd (Finset.mem_univ l) h]
    have h3 : 0 ≤ ∑ i, (2 * D : ℕ) * coeffSize a b s T s₀ R (j (β i).1) w +
        ∑ k, D * 𝔇.pointSize R (c k) w +
          Real.logb 2 (Fintype.card (B ⊕ Fin m)).factorial * two R w :=
      add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
        (coeffSize_nonneg _ _ _ _ _)) (Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _)
          (𝔇.pointSize_nonneg _ _ _))) (mul_nonneg (logb_natCast_nonneg _) (two_nonneg R w))
    rw [h2]
    linarith
  · push Not at h
    have h1 : ∑ k, ∑ l, 𝔇.coll R (S.shift (σ k l)) w = 0 :=
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
        le_antisymm (h k l) (𝔇.coll_nonneg R _ w)
    rw [h1, sub_zero]
    exact 𝔇.lg_det_le R hℓ E hδ w

/-! ### The integrals -/

/-- The integral of the function that measures the distance to a common zero does not depend on the
positions. -/
theorem integral_coll_shift [Countable S.L] (σ : ℚ ↪o ℚ) :
    Integrable (𝔇.coll R (RingHom.id S.L)) R.ν ∧ HasInt R.ν (𝔇.coll R (S.shift σ))
      (∫ w, 𝔇.coll R (RingHom.id S.L) w ∂R.ν) := by
  classical
  let Ψ (v : S.L → ℝ) : ℝ :=
    if (∀ u ∈ S.sector a b {0}, Real.log (v u) = 0) ∧
      (∀ u ∈ S.sector a b {s}, Real.log (v u) = 0) ∧ v 𝔇.lead₁ = 1 ∧ v 𝔇.lead₂ = 1 then
        max 0 (min (-Real.log (v 𝔇.val₁)) (-Real.log (v 𝔇.val₂))) else 0
  have hmem (p : ℚ) : MeasurableSet {v : S.L → ℝ | ∀ u ∈ S.sector a b {p}, Real.log (v u) = 0} := by
    have h1 : {v : S.L → ℝ | ∀ u ∈ S.sector a b {p}, Real.log (v u) = 0} =
        ⋂ u : S.sector a b {p}, {v | Real.log (v u) = 0} := by
      ext v
      simp
    rw [h1]
    exact MeasurableSet.iInter fun u =>
      (Real.measurable_log.comp (measurable_pi_apply _)) (measurableSet_singleton 0)
  have hΨ : Measurable Ψ := by
    refine Measurable.ite ((hmem 0).inter ((hmem s).inter (((measurable_pi_apply _)
      (measurableSet_singleton 1)).inter ((measurable_pi_apply _) (measurableSet_singleton 1)))))
        ?_ measurable_const
    exact measurable_const.max ((Real.measurable_log.comp (measurable_pi_apply _)).neg.min
      (Real.measurable_log.comp (measurable_pi_apply _)).neg)
  have hhom (r : ℝ) (v : S.L → ℝ) (hr : 0 < r) (hv : ∀ i, 0 ≤ v i) :
      Ψ (fun i => v i ^ r) = r * Ψ v := by
    have h1 (u) : v u ^ r = 1 ↔ v u = 1 := by
      refine ⟨fun h => ?_, fun h => by rw [h, Real.one_rpow]⟩
      have h2 := congrArg (fun x : ℝ => x ^ r⁻¹) h
      simp only [Real.one_rpow] at h2
      rwa [← Real.rpow_mul (hv u), mul_inv_cancel₀ hr.ne', Real.rpow_one] at h2
    simp only [Ψ, log_eq_zero_rpow_iff (hv _) hr, h1]
    split_ifs
    · rw [log_rpow_of_nonneg (hv _) hr, log_rpow_of_nonneg (hv _) hr, ← mul_neg, ← mul_neg,
        ← mul_min_of_nonneg _ _ hr.le, mul_max_of_nonneg _ _ hr.le, mul_zero]
    · rw [mul_zero]
  have hint (ρ : S.L →+* S.L) : Integrable (fun w => Ψ fun i => R.abv w (ρ i)) R.ν := by
    refine (integrable_lg R (ρ 𝔇.val₁)).abs.mono'
      (hΨ.comp (Measurable.of_eval fun i => R.measurable_abv _)).aestronglyMeasurable
      (.of_forall fun w => ?_)
    have h1 := 𝔇.coll_nonneg R ρ w
    change |𝔇.coll R ρ w| ≤ |lg R w (ρ 𝔇.val₁)|
    rw [abs_of_nonneg h1, coll]
    split
    · refine max_le (abs_nonneg _) ((min_le_left _ _).trans ?_)
      rw [← abs_neg]
      exact le_abs_self _
    · exact abs_nonneg _
  exact ⟨hint _, hint _, integral_law_abv R (preserves_shift σ) id hΨ hhom (hint _)
    (hint (RingHom.id S.L))⟩

theorem hasInt_max_lg [Countable S.L] (σ : ℚ ↪o ℚ) (u : S.L) :
    HasInt R.ν (fun w => max 0 (lg R w (S.shift σ u))) (∫ w, max 0 (lg R w u) ∂R.ν) := by
  have h1 (x : S.L) : Integrable (fun w => max 0 (lg R w x)) R.ν :=
    (integrable_zero _ _ _).sup (integrable_lg R x)
  refine ⟨h1 _, ?_⟩
  exact integral_law R (preserves_shift σ) (fun _ : Unit => u)
    (Φ := fun v => max 0 (v ())) (measurable_const.max (measurable_pi_apply _))
    (fun r v hr => by
      change max 0 (r * v ()) = r * max 0 (v ())
      rw [mul_max_of_nonneg _ _ hr.le, mul_zero]) (h1 _) (h1 _)

/-- The integral of the sizes does not depend on the position. -/
theorem hasInt_pointSize [Countable S.L] (c : ℚ) : HasInt R.ν (𝔇.pointSize R c)
    (∑ k, ∫ w, max 0 (lg R w (𝔇.z k)) ∂R.ν +
      (∫ w, max 0 (lg R w 𝔇.y₁) ∂R.ν + ∫ w, max 0 (lg R w 𝔇.y₂) ∂R.ν)) :=
  (HasInt.finsetSum fun _ => hasInt_max_lg R _ _).add
    ((hasInt_max_lg R _ _).add (hasInt_max_lg R _ _))

theorem hasInt_coeffSize [Countable S.L] (T : Finset S.L) (s₀ : ℕ) (j : ℚ) :
    HasInt R.ν (coeffSize a b s T s₀ R j) (∑ κ : T, ∫ w, max 0 (lg R w κ) ∂R.ν +
      Real.logb 2 (2 * s₀) * ∫ w, two R w ∂R.ν) := by
  have h1 : HasInt R.ν (two R) (∫ w, two R w ∂R.ν) := ⟨integrable_two R, rfl⟩
  have h2 : HasInt R.ν (fun w => ∑ κ : T, max 0 (lg R w (S.copy a b s j κ)))
    (∑ κ : T, ∫ w, max 0 (lg R w κ) ∂R.ν) := HasInt.finsetSum fun _ => hasInt_max_lg R _ _
  have h3 := h2.add (h1.const_mul (Real.logb 2 (2 * s₀)))
  have h4 : coeffSize a b s T s₀ R j = fun w => ∑ κ : T, max 0 (lg R w (S.copy a b s j κ)) +
      Real.logb 2 (2 * s₀) * two R w := by
    funext w
    rw [Finset.sum_coe_sort T fun κ => max 0 (lg R w (S.copy a b s j κ))]
    rfl
  rw [h4]
  exact h3

end CodimData

theorem _root_.P0160.exists_basic {L : Type*} [Field L] {M : Subfield L} {d : ℕ}
    (P : Finset (MvPolynomial (Fin d) M)) :
    ∃ (T : Finset L) (s Δ : ℕ), 1 ≤ s ∧ ∀ u ∈ P, Basic T s Δ u := by
  classical
  refine ⟨P.biUnion fun u => u.support.image fun γ => (u.coeff γ : L),
    P.sup (fun u => u.support.card) + 1, P.sup totalDegree, Nat.le_add_left _ _, fun u hu =>
      ⟨Finset.le_sup (f := totalDegree) hu, ?_, fun γ hγ => ?_⟩⟩
  · exact (Finset.le_sup (f := fun u : MvPolynomial (Fin d) M => u.support.card) hu).trans
      (Nat.le_succ _)
  · exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_image_of_mem _ hγ⟩

namespace CodimData

variable {s : ℚ} {d : ℕ} (𝔇 : CodimData S a b s d) (R : S.H.Repr) [Countable S.L]

/-- The inequality for the integral, for a determinant of a given size. -/
theorem exists_le (h0 : a < 0 ∧ 0 < b) (hs : (a < s ∧ s < b) ∧ s ≠ 0) :
    ∃ A : ℝ, ∀ t : ℕ, 1 ≤ t → t * ∫ w, 𝔇.coll R (RingHom.id S.L) w ∂R.ν ≤ A := by
  classical
  obtain ⟨T, s₀, Δ, hs₀, hT⟩ := exists_basic
    ((Finset.range (𝔇.p.natDegree + 1)).image 𝔇.p.coeff ∪
      (Finset.range (𝔇.r.natDegree + 1)).image 𝔇.r.coeff)
  have hp (i) : Basic T s₀ Δ (𝔇.p.coeff i) := by
    rcases lt_or_ge 𝔇.p.natDegree i with h | h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
      exact .zero
    · exact hT _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_range.2 (Nat.lt_succ_of_le h))))
  have hr (i) : Basic T s₀ Δ (𝔇.r.coeff i) := by
    rcases lt_or_ge 𝔇.r.natDegree i with h | h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
      exact .zero
    · exact hT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_range.2 (Nat.lt_succ_of_le h))))
  have hG : 0 ≤ ∫ w, 𝔇.coll R (RingHom.id S.L) w ∂R.ν :=
    integral_nonneg fun w => 𝔇.coll_nonneg R _ w
  set G := ∫ w, 𝔇.coll R (RingHom.id S.L) w ∂R.ν
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, ∀ j, HasInt R.ν (coeffSize a b s T s₀ R j) A₁ :=
    ⟨_, hasInt_coeffSize R T s₀⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, ∀ c, HasInt R.ν (𝔇.pointSize R c) A₂ := ⟨_, 𝔇.hasInt_pointSize R⟩
  have h1₀ : 0 ≤ A₁ := by
    rw [← (hA₁ 0).2]
    exact integral_nonneg fun w => coeffSize_nonneg _ _ _ _ w
  have h2₀ : 0 ≤ A₂ := by
    rw [← (hA₂ 0).2]
    exact integral_nonneg fun w => 𝔇.pointSize_nonneg _ _ w
  have h3₀ : 0 ≤ ∫ w, two R w ∂R.ν := integral_nonneg fun w => two_nonneg R w
  have hA₃ : HasInt R.ν (two R) (∫ w, two R w ∂R.ν) := ⟨integrable_two R, rfl⟩
  set A₃ := ∫ w, two R w ∂R.ν
  refine ⟨2 * (2 * A₁ + A₂ + (d + 2) * A₃), fun t ht => ?_⟩
  -- the sizes
  let M : ℕ := (1 + 2 * Δ) ^ d * ((𝔇.δ₁ + 1) * (𝔇.δ₂ + 1))
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨D, hD⟩ : ∃ D, D + 1 = 2 * M * t :=
    ⟨2 * M * t - 1, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))⟩
  obtain ⟨ℓ, hℓ, hid⟩ := exists_functionals (z := 𝔇.z) (y₁ := 𝔇.y₁) (y₂ := 𝔇.y₂) 𝔇.hδ₁ 𝔇.hδ₂ hs₀
    hp hr D
  -- the positions
  obtain ⟨j, hji, hj⟩ : ∃ j : Fin (2 * M * t ^ 2) → ℚ, Injective j ∧
      ∀ l, (a < j l ∧ j l < b) ∧ (0 < s ∧ 0 < j l ∨ s < 0 ∧ j l < 0) := by
    have hinf : {q : ℚ | (a < q ∧ q < b) ∧ (0 < s ∧ 0 < q ∨ s < 0 ∧ q < 0)}.Infinite := by
      rcases hs.2.lt_or_gt with h | h
      · refine (Set.Ioo_infinite h0.1).mono ?_
        rintro q ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans h0.2⟩, .inr ⟨h, h2⟩⟩
      · refine (Set.Ioo_infinite h0.2).mono ?_
        rintro q ⟨h1, h2⟩
        exact ⟨⟨h0.1.trans h1, h2⟩, .inl ⟨h, h1⟩⟩
    let f := hinf.natEmbedding
    exact ⟨fun l => f l, fun l l' h => Fin.ext (f.injective (Subtype.ext h)), fun l => (f l).2⟩
  obtain ⟨B, _, _, β, m, c, hβ, hcard, hci, hc, hspan, hli⟩ := 𝔇.exists_rows h0 hs ℓ j
  let E : B ⊕ Fin m ≃ Box d D := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, hcard])
  have hδ : (Matrix.of fun t t' => 𝔇.row ℓ j β c t (E t')).det ≠ 0 := by
    refine (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 ?_)
      |>.ne_zero
    exact hli.map' (LinearMap.funLeft S.L S.L E) (LinearMap.ker_eq_bot.2
      (LinearMap.funLeft_injective_of_surjective _ _ _ E.surjective))
  have hcj (k l) : c k ≠ j l := by
    rintro h
    rcases (hc k).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases (hj l).2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      linarith
  choose σ hσ hσ0 hσs using fun k l => exists_shift_copy h0 hs.1 (hc k).1 (hj l).1 (by
    rcases (hc k).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases (hj l).2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact .inl ⟨h1, h2.trans h4⟩
    · linarith
    · linarith
    · exact .inr ⟨h1, h4.trans h2⟩)
  have h1 := 𝔇.ae_lg_det_le R h0 hs.1 hℓ hid hspan (fun k => (hc k).1) (fun l => (hj l).1) hci hji
    hcj E hδ hσ hσ0 hσs
  -- the integral of the upper bound
  have h2 := (((HasInt.finsetSum fun i : B => (hA₁ (j (β i).1)).const_mul (2 * D : ℕ)).add
    (HasInt.finsetSum fun k => (hA₂ (c k)).const_mul D)).add
      (hA₃.const_mul (Real.logb 2 (Fintype.card (B ⊕ Fin m)).factorial))).sub
        (HasInt.finsetSum fun k => HasInt.finsetSum fun l => (𝔇.integral_coll_shift R (σ k l)).2)
  have h3 := integral_mono_ae (integrable_lg R _) h2.1 h1
  rw [integral_lg R hδ, h2.2] at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_sum, hcard] at h3
  -- the number of the rows
  set N := Fintype.card (Box d D) with hN
  have hN' : N = (D + 1) ^ (d + 2) := by
    rw [hN]
    simp only [Box, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have h4 : Fintype.card B ≤ 2 * M * t ^ 2 * (M * (D + 1) ^ d) := by
    refine (Fintype.card_le_of_injective β hβ).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine Nat.mul_le_mul_left _ ?_
    calc (D + 2 * D * Δ + 1) ^ d * ((𝔇.δ₁ + 1) * (𝔇.δ₂ + 1))
        ≤ ((1 + 2 * Δ) * (D + 1)) ^ d * ((𝔇.δ₁ + 1) * (𝔇.δ₂ + 1)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by nlinarith) _)
      _ = M * (D + 1) ^ d := by
          rw [mul_pow]
          ring
  have h5 : N ≤ 2 * m := by
    have h6 : 2 * (2 * M * t ^ 2 * (M * (D + 1) ^ d)) = N := by
      rw [hN', pow_add, hD]
      ring
    omega
  have hN0 : 0 < N := by
    rw [hN']
    positivity
  have h6 : Real.logb 2 N.factorial ≤ N * ((d + 2) * (D + 1)) := by
    refine (logb_factorial_le N).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [hN', Nat.cast_pow, Real.logb_pow]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
    exact_mod_cast (Nat.lt_two_pow_self (n := D + 1)).le
  have h7 : (Fintype.card B : ℝ) ≤ N := by
    exact_mod_cast hcard ▸ Nat.le_add_right _ _
  have h8 : (m : ℝ) ≤ N := by
    exact_mod_cast hcard ▸ Nat.le_add_left _ _
  have h9 : (N : ℝ) ≤ 2 * m := by exact_mod_cast h5
  have hD' : (D : ℝ) + 1 = 2 * M * t := by exact_mod_cast hD
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hMt : (0 : ℝ) < M * t := by positivity
  push_cast at h3
  -- the conclusion
  have h10 : (Fintype.card B : ℝ) * (2 * D * A₁) ≤ N * ((D + 1) * (2 * A₁)) :=
    mul_le_mul h7 (by nlinarith) (by positivity) hN0'.le
  have h11 : (m : ℝ) * (D * A₂) ≤ N * ((D + 1) * A₂) :=
    mul_le_mul h8 (by nlinarith) (by positivity) hN0'.le
  have h12 := mul_le_mul_of_nonneg_right h6 h3₀
  have h13 : (N : ℝ) * (M * t ^ 2 * G) ≤ m * (2 * M * t ^ 2 * G) := by
    have : (0 : ℝ) ≤ M * t ^ 2 * G := by positivity
    nlinarith
  have h14 : (N : ℝ) * (M * t * (t * G)) ≤
      N * (M * t * (2 * (2 * A₁ + A₂ + (d + 2) * A₃))) := by
    have h15 : (N : ℝ) * (M * t * (2 * (2 * A₁ + A₂ + (d + 2) * A₃))) =
        N * ((D + 1) * (2 * A₁)) + N * ((D + 1) * A₂) + N * ((d + 2) * (D + 1)) * A₃ := by
      rw [hD']
      ring
    rw [h15]
    linarith
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h14 hN0') hMt

/-- **Two independent conditions are almost never satisfied at the same place.** -/
theorem ae_coll_eq_zero (h0 : a < 0 ∧ 0 < b) (hs : (a < s ∧ s < b) ∧ s ≠ 0) :
    ∀ᵐ w ∂R.ν, 𝔇.coll R (RingHom.id S.L) w = 0 := by
  obtain ⟨A, hA⟩ := 𝔇.exists_le R h0 hs
  have hG : 0 ≤ ∫ w, 𝔇.coll R (RingHom.id S.L) w ∂R.ν :=
    integral_nonneg fun w => 𝔇.coll_nonneg R _ w
  have h1 : ∫ w, 𝔇.coll R (RingHom.id S.L) w ∂R.ν = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) hG
    obtain ⟨t, ht⟩ := exists_nat_gt (A / ∫ w, 𝔇.coll R (RingHom.id S.L) w ∂R.ν)
    have h2 := hA (t + 1) (Nat.le_add_left _ _)
    rw [div_lt_iff₀ h] at ht
    push_cast at h2
    linarith
  exact (integral_eq_zero_iff_of_nonneg (fun w => 𝔇.coll_nonneg R _ w)
    (𝔇.integral_coll_shift R (RelEmbedding.refl _)).1).1 h1

end CodimData

end P0160.System
