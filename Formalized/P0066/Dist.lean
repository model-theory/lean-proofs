module

public import Formalized.P0066.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# P0066: the distance to a set, cut off at one

The function `dst X w` is the distance of the point `w` of `ℝ ^ d` to the set `X`, with respect to
the maximum norm, cut off at `1`. For `r ≤ 1` we have `dst X w < r` if and only if `X` has a point
whose distance to `w` is less than `r` (`dst_lt_iff`), and all other facts follow from this. We need
the behaviour of `dst X` under unions, closures, monotone limits of `X` and projections, and we need
that `dst {h = 0}` is a limit of the functions `w ↦ min_{w'} (|w' - w| + h w' / t)` for `t → 0`.
-/

@[expose] public section

namespace P0066

open Set Filter Topology

variable {d : ℕ} {X Y : Set (Fin d → ℝ)} {w : Fin d → ℝ} {r : ℝ}

theorem dst_nonneg (X : Set (Fin d → ℝ)) (w : Fin d → ℝ) : 0 ≤ dst X w := ENNReal.toReal_nonneg

theorem dst_le_one (X : Set (Fin d → ℝ)) (w : Fin d → ℝ) : dst X w ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)

theorem dst_empty (w : Fin d → ℝ) : dst ∅ w = 1 := by simp [dst]

/-- The basic property of `dst`. -/
theorem dst_lt_iff (hr : r ≤ 1) : dst X w < r ↔ ∃ x ∈ X, dist w x < r := by
  rcases le_or_gt r 0 with h | h
  · exact iff_of_false (not_lt.2 (h.trans (dst_nonneg X w)))
      (by rintro ⟨x, -, hx⟩; exact absurd (dist_nonneg.trans_lt hx) (not_lt.2 h))
  · rw [dst, ← ENNReal.lt_ofReal_iff_toReal_lt (by simp), min_lt_iff,
      or_iff_left (by rw [not_lt]; exact ENNReal.ofReal_le_one.2 hr), Metric.infEDist_lt_iff]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff h]

theorem le_dst_iff (hr : r ≤ 1) : r ≤ dst X w ↔ ∀ x ∈ X, r ≤ dist w x := by
  simpa using not_congr (dst_lt_iff (X := X) (w := w) hr)

/-- A number `v ≤ 1` is the distance `dst X w` if it has the property in `dst_lt_iff`. -/
theorem dst_eq_of_forall {v : ℝ} (hv : v ≤ 1) (h : ∀ r ≤ 1, v < r ↔ ∃ x ∈ X, dist w x < r) :
    dst X w = v := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_)
    (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_)
  · rcases le_or_gt r 1 with h1 | h1
    · exact ((dst_lt_iff h1).2 ((h r h1).1 hr)).le
    · exact (dst_le_one X w).trans h1.le
  · rcases le_or_gt r 1 with h1 | h1
    · exact ((h r h1).2 ((dst_lt_iff h1).1 hr)).le
    · exact hv.trans h1.le

theorem dst_le_dist {x : Fin d → ℝ} (hx : x ∈ X) : dst X w ≤ dist w x := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  rcases le_or_gt r 1 with h1 | h1
  · exact ((dst_lt_iff h1).2 ⟨x, hx, hr⟩).le
  · exact (dst_le_one X w).trans h1.le

theorem dst_anti (h : X ⊆ Y) (w : Fin d → ℝ) : dst Y w ≤ dst X w := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  rcases le_or_gt r 1 with h1 | h1
  · obtain ⟨x, hx, hxr⟩ := (dst_lt_iff h1).1 hr
    exact ((dst_lt_iff h1).2 ⟨x, h hx, hxr⟩).le
  · exact (dst_le_one Y w).trans h1.le

theorem continuous_dst (X : Set (Fin d → ℝ)) : Continuous (dst X) := by
  refine continuous_iff_continuousAt.2 fun w ↦ (ENNReal.continuousAt_toReal (by simp)).comp ?_
  exact (Metric.continuous_infEDist.min continuous_const).continuousAt

theorem dst_closure (X : Set (Fin d → ℝ)) : dst (closure X) = dst X := by
  ext w; simp [dst, Metric.infEDist_closure]

theorem dst_eq_zero_iff (hX : IsClosed X) : dst X w = 0 ↔ w ∈ X := by
  rw [← hX.closure_eq, dst_closure, hX.closure_eq]
  constructor
  · intro h
    rw [← hX.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x, hx, hxε⟩ := (dst_lt_iff (X := X) (w := w) (min_le_right ε 1)).1
      (h.trans_lt (lt_min hε one_pos))
    exact ⟨x, hx, hxε.trans_le (min_le_left _ _)⟩
  · intro h
    exact le_antisymm (by simpa using dst_le_dist (w := w) h) (dst_nonneg X w)

theorem dst_pos_iff (hX : IsClosed X) : 0 < dst X w ↔ w ∉ X := by
  rw [← dst_eq_zero_iff hX]
  exact (dst_nonneg X w).lt_iff_ne'

theorem dst_union (X Y : Set (Fin d → ℝ)) (w : Fin d → ℝ) :
    dst (X ∪ Y) w = min (dst X w) (dst Y w) := by
  refine dst_eq_of_forall (min_le_of_left_le (dst_le_one X w)) fun r hr ↦ ?_
  rw [min_lt_iff, dst_lt_iff hr, dst_lt_iff hr]
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    exacts [⟨x, .inl hx, h⟩, ⟨x, .inr hx, h⟩]
  · rintro ⟨x, hx | hx, h⟩
    exacts [.inl ⟨x, hx, h⟩, .inr ⟨x, hx, h⟩]

theorem dst_singleton (x w : Fin d → ℝ) : dst {x} w = min (dist w x) 1 :=
  dst_eq_of_forall (min_le_right _ _) fun r hr ↦ by simp [min_lt_iff, hr.not_gt]

/-- If the sets `X t` increase to `Y` as `t` decreases to `0`, then the distances converge. -/
theorem tendsto_dst_iUnion {X : ℝ → Set (Fin d → ℝ)}
    (hX : ∀ s t, 0 < s → s ≤ t → X t ⊆ X s) (w : Fin d → ℝ) :
    Tendsto (fun t ↦ dst (X t) w) (𝓝[>] 0) (𝓝 (dst (⋃ t ∈ Ioi (0 : ℝ), X t) w)) := by
  refine tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hr.trans_le (dst_anti (subset_biUnion_of_mem (u := X) ht) w)
  · rcases le_or_gt r 1 with h1 | h1
    · obtain ⟨x, hx, hxr⟩ := (dst_lt_iff h1).1 hr
      obtain ⟨t₀, ht₀, hxt⟩ := mem_iUnion₂.1 hx
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < t₀ from ht₀)] with t ht
      exact (dst_lt_iff h1).2 ⟨x, hX t t₀ ht.1 ht.2 hxt, hxr⟩
    · exact Eventually.of_forall fun t ↦ (dst_le_one _ w).trans_lt h1

/-- If the closed sets `X t` decrease to `Y` as `t` decreases to `0`, then the distances
converge. -/
theorem tendsto_dst_iInter {X : ℝ → Set (Fin d → ℝ)} (hcl : ∀ t, 0 < t → IsClosed (X t))
    (hX : ∀ s t, 0 < s → s ≤ t → X s ⊆ X t) (w : Fin d → ℝ) :
    Tendsto (fun t ↦ dst (X t) w) (𝓝[>] 0) (𝓝 (dst (⋂ t ∈ Ioi (0 : ℝ), X t) w)) := by
  refine tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · -- Otherwise the sets `X t ∩ closedBall w r` are compact and nonempty, with a common point.
    have h1 : r < 1 := hr.trans_le (dst_le_one _ w)
    by_contra hcon
    have hne : ∀ t, 0 < t → (X t ∩ Metric.closedBall w r).Nonempty := by
      intro t ht
      by_contra hempty
      refine hcon ?_
      filter_upwards [Ioc_mem_nhdsGT ht] with s hs
      -- the distance to `X s` is larger than `r` because `X s` is closed and misses the ball
      have hmiss : ∀ x ∈ X s, r < dist w x := fun x hx ↦ by
        by_contra hle
        exact hempty ⟨x, hX s t hs.1 hs.2 hx, by
          rw [Metric.mem_closedBall, dist_comm]; exact not_lt.1 hle⟩
      rcases (X s ∩ Metric.closedBall w 1).eq_empty_or_nonempty with he | hne
      · refine h1.trans_le ((le_dst_iff le_rfl).2 fun x hx ↦ ?_)
        by_contra hlt
        have : x ∈ X s ∩ Metric.closedBall w 1 := ⟨hx, by
          rw [Metric.mem_closedBall, dist_comm]; exact (not_le.1 hlt).le⟩
        rw [he] at this
        exact this
      · obtain ⟨x₀, hx₀, hmin⟩ :=
          ((isCompact_closedBall w 1).inter_left (hcl s hs.1)).exists_isMinOn hne
            (continuous_const.dist continuous_id (f := fun _ ↦ w)).continuousOn
        refine (lt_min (hmiss x₀ hx₀.1) h1).trans_le
          ((le_dst_iff (min_le_right _ _)).2 fun x hx ↦ ?_)
        rcases le_or_gt (dist w x) 1 with hx1 | hx1
        · exact (min_le_left _ _).trans
            (hmin ⟨hx, by rw [Metric.mem_closedBall, dist_comm]; exact hx1⟩)
        · exact (min_le_right _ _).trans hx1.le
    have hdir : Directed (· ⊇ ·) fun t : Ioi (0 : ℝ) ↦ X t ∩ Metric.closedBall w r := by
      rintro ⟨s, hs⟩ ⟨t, ht⟩
      have hm : 0 < min s t := lt_min hs ht
      exact ⟨⟨min s t, hm⟩, inter_subset_inter_left _ (hX _ _ hm (min_le_left _ _)),
        inter_subset_inter_left _ (hX _ _ hm (min_le_right _ _))⟩
    have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hdir
      (fun t ↦ hne t t.2) (fun t ↦ (isCompact_closedBall w r).inter_left (hcl t t.2))
      (fun t ↦ (hcl t t.2).inter Metric.isClosed_closedBall)
    rw [mem_iInter] at hx
    have hxX : x ∈ ⋂ t ∈ Ioi (0 : ℝ), X t := mem_iInter₂.2 fun t ht ↦ (hx ⟨t, ht⟩).1
    have hxr : dist w x ≤ r := by
      rw [dist_comm]; exact (hx ⟨1, one_pos⟩).2
    exact absurd ((dst_le_dist hxX).trans hxr) (not_le.2 hr)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (dst_anti (biInter_subset_of_mem (show t ∈ Ioi (0 : ℝ) from ht)) w).trans_lt hr

/-! ### Projections -/

theorem dist_snoc (w w' : Fin d → ℝ) (x x' : ℝ) :
    dist (Fin.snoc w x : Fin (d + 1) → ℝ) (Fin.snoc w' x') = max (dist w w') (dist x x') := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (dist_pi_le_iff (le_max_of_le_right dist_nonneg)).2 fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simpa using .inl (dist_le_pi_dist w w' j)
  · refine (dist_pi_le_iff dist_nonneg).2 fun j ↦ ?_
    simpa using dist_le_pi_dist (Fin.snoc w x : Fin (d + 1) → ℝ) (Fin.snoc w' x') j.castSucc
  · simpa using dist_le_pi_dist (Fin.snoc w x : Fin (d + 1) → ℝ) (Fin.snoc w' x') (Fin.last d)

/-- If the last coordinate is bounded by `ρ` on `X`, then the values of `dst X` on a line in the
direction of the last coordinate become smaller if we go to a point whose last coordinate is at
most `ρ + 1`. -/
theorem exists_dst_snoc_le {X : Set (Fin (d + 1) → ℝ)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hX : ∀ x ∈ X, |x (Fin.last d)| ≤ ρ) (w : Fin d → ℝ) (x : ℝ) :
    ∃ x', |x'| ≤ ρ + 1 ∧ dst X (Fin.snoc w x') ≤ dst X (Fin.snoc w x) := by
  rcases le_or_gt |x| (ρ + 1) with h | h
  · exact ⟨x, h, le_rfl⟩
  · refine ⟨0, by simpa using by linarith, (dst_le_one _ _).trans ?_⟩
    refine (le_dst_iff le_rfl).2 fun y hy ↦ ?_
    have h1 := dist_le_pi_dist (Fin.snoc w x : Fin (d + 1) → ℝ) y (Fin.last d)
    rw [Fin.snoc_last, Real.dist_eq] at h1
    have h2 := abs_sub_abs_le_abs_sub x (y (Fin.last d))
    have h3 := hX y hy
    linarith

/-- The distance to the projection of `X` is the least distance to `X` on the line. -/
theorem isLeast_dst_image_init {X : Set (Fin (d + 1) → ℝ)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hX : ∀ x ∈ X, |x (Fin.last d)| ≤ ρ) (w : Fin d → ℝ) :
    IsLeast (range fun x ↦ dst X (Fin.snoc w x)) (dst (Fin.init '' X) w) := by
  have hc : Continuous fun x : ℝ ↦ dst X (Fin.snoc w x) :=
    (continuous_dst X).comp (Continuous.finSnoc continuous_const continuous_id)
  obtain ⟨x₀, -, hmin⟩ := (isCompact_Icc (a := -(ρ + 1)) (b := ρ + 1)).exists_isMinOn
    ⟨0, by constructor <;> linarith⟩ hc.continuousOn
  have hmin' : ∀ x, dst X (Fin.snoc w x₀) ≤ dst X (Fin.snoc w x) := fun x ↦ by
    obtain ⟨x', hx', hle⟩ := exists_dst_snoc_le hρ hX w x
    exact (hmin (abs_le.1 hx')).trans hle
  have hkey : dst (Fin.init '' X) w = dst X (Fin.snoc w x₀) := by
    refine dst_eq_of_forall (dst_le_one _ _) fun r hr ↦ ?_
    constructor
    · intro h
      obtain ⟨y, hy, hyr⟩ := (dst_lt_iff hr).1 h
      refine ⟨Fin.init y, mem_image_of_mem _ hy, lt_of_le_of_lt ?_ hyr⟩
      conv_rhs => rw [← Fin.snoc_init_self y, dist_snoc]
      exact le_max_left _ _
    · rintro ⟨_, ⟨y, hy, rfl⟩, hyr⟩
      refine (hmin' (y (Fin.last d))).trans_lt ((dst_lt_iff hr).2 ⟨y, hy, ?_⟩)
      conv_lhs => rw [← Fin.snoc_init_self y, dist_snoc]
      simpa using hyr
  exact ⟨⟨x₀, hkey.symm⟩, by rintro _ ⟨x, rfl⟩; exact hkey.trans_le (hmin' x)⟩

/-! ### Zero sets -/

/-- Let `h ≥ 0` be continuous, and let `g t` be the least value of `w' ↦ |w' - w| + h w' / t`. Then
`min (g t) 1` converges to the distance of `w` to the zero set of `h` as `t → 0`. -/
theorem tendsto_dst_zero {h : (Fin d → ℝ) → ℝ} (hc : Continuous h) (h0 : ∀ w, 0 ≤ h w)
    (w : Fin d → ℝ) {g : ℝ → ℝ}
    (hg : ∀ t, 0 < t → IsLeast (range fun w' ↦ dist w w' + h w' / t) (g t)) :
    Tendsto (fun t ↦ min (g t) 1) (𝓝[>] 0) (𝓝 (dst {w | h w = 0} w)) := by
  have hcl : IsClosed {w | h w = 0} := isClosed_eq hc continuous_const
  refine tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have h1 : r < 1 := hr.trans_le (dst_le_one _ w)
    -- `h` has a positive lower bound on the ball of radius `r`
    have hδ : ∃ δ > 0, ∀ w', dist w w' ≤ r → δ ≤ h w' := by
      rcases (Metric.closedBall w r).eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun w' hw' ↦ ?_⟩
        have : w' ∈ Metric.closedBall w r := by rwa [Metric.mem_closedBall, dist_comm]
        rw [he] at this
        exact absurd this (notMem_empty _)
      · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall w r).exists_isMinOn hne hc.continuousOn
        refine ⟨h x₀, (h0 x₀).lt_of_ne' fun hz ↦ ?_, fun w' hw' ↦ hmin ?_⟩
        · refine absurd ((dst_le_dist (X := {w | h w = 0}) (w := w) hz).trans ?_) (not_le.2 hr)
          rw [dist_comm]; exact hx₀
        · rwa [Metric.mem_closedBall, dist_comm]
    obtain ⟨δ, hδ0, hδ⟩ := hδ
    filter_upwards [Ioo_mem_nhdsGT hδ0] with t ht
    refine lt_min ?_ h1
    obtain ⟨w', hw'⟩ := (hg t ht.1).1
    by_contra hcon
    have hle : dist w w' + h w' / t ≤ r := hw'.le.trans (not_lt.1 hcon)
    have h2 : 0 ≤ h w' / t := div_nonneg (h0 w') ht.1.le
    have h3 : 1 < h w' / t := by
      rw [one_lt_div ht.1]
      exact ht.2.trans_le (hδ w' (by linarith))
    have h4 : 0 ≤ dist w w' := dist_nonneg
    linarith
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rcases le_or_gt r 1 with h1 | h1
    · obtain ⟨x, hx, hxr⟩ := (dst_lt_iff h1).1 hr
      refine (min_le_left _ _).trans_lt (((hg t ht).2 ⟨x, rfl⟩).trans_lt ?_)
      simpa [show h x = 0 from hx] using hxr
    · exact (min_le_right _ _).trans_lt h1

end P0066
