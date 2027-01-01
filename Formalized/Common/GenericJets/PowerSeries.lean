module

public import Formalized.Common.GenericJets.Category
public import Formalized.Common.GenericJets.Chain
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Generic series of powers

Let `0 = μ 0 < μ 1 < μ 2 < ⋯` be rational numbers, with the differences `ν k = μ (k + 1) - μ k`. We
consider the functions

    g s = L s + c 0 + c 1 * ε 1 * s ^ μ 1 + c 2 * ε 2 * s ^ μ 2 + ⋯      (0 ≤ s ≤ 1)

where the numbers `c k` are in `[-1, 1]`, the positive numbers `ε k` are so small that the series
converges, and `L` is a fixed function with an expansion in the same powers
(`Formalized.Common.GenericJets.Chain`). Then `g` is generic for all sequences `c` outside of a
meagre set (`GenericJets.eventually_isGeneric`).
-/

@[expose] public section

open Filter Matrix Set Topology

namespace GenericJets

variable {ν : ℕ → ℚ}

theorem unchain_congr {g g' : ℕ → ℝ → ℝ} {s : ℝ} (h : ∀ k, g k s = g' k s) (i : ℕ) :
    unchain ν g i s = unchain ν g' i s := by
  by_cases hs : s = 0
  · subst hs
    rw [unchain_zero, unchain_zero, h]
  · simp only [unchain_of_ne _ _ hs, h]

/-- The positive numbers `ε m` are small: the functions of the chain of `ε m * s ^ μ m`, which are
multiples of `GenericJets.chainPow`, are bounded by `(1 / 2) ^ m` on `[0, 2]`. -/
structure IsFactor (ν : ℕ → ℚ) (ε : ℕ → ℝ) : Prop where
  pos : ∀ m, 0 < ε m
  le : ∀ m k, ∀ s ∈ Icc (0 : ℝ) 2, |ε m * chainPow ν m k s| ≤ (1 / 2) ^ m

theorem exists_isFactor (hν : ∀ k, 0 < ν k) : ∃ ε, IsFactor ν ε := by
  choose M hM using fun m k => isCompact_Icc.exists_bound_of_continuousOn
    (continuous_chainPow hν m k).continuousOn (s := Icc (0 : ℝ) 2)
  have hM0 (m k : ℕ) : 0 ≤ M m k := (norm_nonneg _).trans (hM m k 0 (by simp))
  have hpos (m : ℕ) : 0 < 1 + ∑ k ∈ Finset.range (m + 1), M m k :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => hM0 m k)
  refine ⟨fun m => (1 / 2) ^ m / (1 + ∑ k ∈ Finset.range (m + 1), M m k),
    fun m => div_pos (by positivity) (hpos m), fun m k s hs => ?_⟩
  rw [abs_mul, abs_of_pos (div_pos (by positivity) (hpos m)), div_mul_eq_mul_div,
    div_le_iff₀ (hpos m)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hk : m < k
  · rw [chainPow_of_lt hk, abs_zero]
    exact (hpos m).le
  · have h1 := Finset.single_le_sum (f := M m) (fun k _ => hM0 m k)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 hk)))
    exact ((hM m k s hs).trans h1).trans (by linarith)

/-- The functions of the chain of the series with the coefficients `c m * ε m`. -/
noncomputable def series (ν : ℕ → ℚ) (ε c : ℕ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑' m, c m * (ε m * chainPow ν m k s)

namespace IsFactor

variable {ε : ℕ → ℝ} (hε : IsFactor ν ε)

include hε

theorem norm_le {c : ℕ → ℝ} (hc : ∀ m, |c m| ≤ 1) (m k : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    ‖c m * (ε m * chainPow ν m k s)‖ ≤ (1 / 2) ^ m := by
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc m)).trans (hε.le m k s hs)

theorem summable {c : ℕ → ℝ} (hc : ∀ m, |c m| ≤ 1) (k : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    Summable fun m => c m * (ε m * chainPow ν m k s) :=
  .of_norm_bounded summable_geometric_two fun m => hε.norm_le hc m k hs

theorem hasDerivAt_series (hν : ∀ k, 0 < ν k) {c : ℕ → ℝ} (hc : ∀ m, |c m| ≤ 1) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (series ν ε c k) (s ^ ((ν k : ℝ) - 1) * series ν ε c (k + 1) s) s := by
  have hpos {x : ℝ} (hx : x ∈ Icc (s / 2) 2) : 0 < x := lt_of_lt_of_le (half_pos hs.1) hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (s / 2) 2)
    (f := fun x : ℝ => x ^ ((ν k : ℝ) - 1))
    (continuousOn_id.rpow_const fun x hx => .inl (hpos hx).ne')
  have hmem : s ∈ Ioo (s / 2) 2 := ⟨half_lt_self hs.1, hs.2⟩
  have h1 := hasDerivAt_tsum_of_isPreconnected (summable_geometric_two.mul_left M)
    (isOpen_Ioo (a := s / 2) (b := 2)) isPreconnected_Ioo
    (g := fun m x => c m * (ε m * chainPow ν m k x))
    (g' := fun m x => c m * (ε m * (x ^ ((ν k : ℝ) - 1) * chainPow ν m (k + 1) x)))
    (fun m x hx => ((hasDerivAt_chainPow hν m k
      (hpos (Ioo_subset_Icc_self hx))).const_mul (ε m)).const_mul (c m))
    (fun m x hx => ?_) hmem (hε.summable hc k (Ioo_subset_Icc_self hs)) hmem
  · refine h1.congr_deriv ?_
    rw [series, ← tsum_mul_left]
    exact tsum_congr fun m => by ring
  · have hx' := Ioo_subset_Icc_self hx
    have h2 := hε.norm_le hc m (k + 1) (s := x) ⟨(hpos hx').le, hx'.2⟩
    calc ‖c m * (ε m * (x ^ ((ν k : ℝ) - 1) * chainPow ν m (k + 1) x))‖
        = ‖x ^ ((ν k : ℝ) - 1)‖ * ‖c m * (ε m * chainPow ν m (k + 1) x)‖ := by
          rw [← norm_mul]; congr 1; ring
      _ ≤ M * (1 / 2) ^ m := mul_le_mul (hM x hx') h2 (norm_nonneg _)
          ((norm_nonneg _).trans (hM x hx'))

theorem continuousOn_series (hν : ∀ k, 0 < ν k) (k : ℕ) : ContinuousOn
    (fun p : (ℕ → Icc (-1 : ℝ) 1) × ℝ => series ν ε (fun m => p.1 m) k p.2)
    (univ ×ˢ Icc 0 2) := by
  refine continuousOn_tsum (fun m => Continuous.continuousOn ?_) summable_geometric_two
    fun m p hp => hε.norm_le (c := fun m => p.1 m) (fun m => abs_le.2 (p.1 m).2) m k hp.2
  exact (continuous_subtypeVal.comp ((continuous_apply m).comp continuous_fst)).mul
    (continuous_const.mul ((continuous_chainPow hν m k).comp continuous_snd))

/-- A change of finitely many coefficients. -/
theorem series_add {c : ℕ → ℝ} (hc : ∀ m, |c m| ≤ 1) {κ : Type} [Fintype κ] (K : κ → ℕ) (u : κ → ℝ)
    (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    series ν ε (fun m => c m + ∑ s, if K s = m then u s else 0) k x =
      series ν ε c k x + ∑ s, u s * (ε (K s) * chainPow ν (K s) k x) := by
  have h1 (m : ℕ) : (c m + ∑ s, if K s = m then u s else 0) * (ε m * chainPow ν m k x) =
      c m * (ε m * chainPow ν m k x) +
        ∑ s, if K s = m then u s * (ε m * chainPow ν m k x) else 0 := by
    rw [add_mul, Finset.sum_mul]
    simp only [ite_mul, zero_mul]
  have h2 : HasSum (fun m => ∑ s, if K s = m then u s * (ε m * chainPow ν m k x) else 0)
      (∑ s, u s * (ε (K s) * chainPow ν (K s) k x)) := by
    refine hasSum_sum fun s _ => ?_
    convert hasSum_ite_eq (K s) (u s * (ε (K s) * chainPow ν (K s) k x)) using 2 with m
    by_cases h : K s = m
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [series, h1]
  exact ((hε.summable hc k hx).hasSum.add h2).tsum_eq

end IsFactor

/-! ### The family of all series -/

/-- The sets on which the Baire argument works: the point `0`, and the intervals `[1 / n, 1]`. -/
noncomputable def chart : ℕ → Set ℝ
  | 0 => {0}
  | n + 1 => Icc (1 / ((n : ℝ) + 1)) 1

theorem chart_subset (l : ℕ) : chart l ⊆ Icc 0 1 := by
  cases l with
  | zero => exact singleton_subset_iff.2 (left_mem_Icc.2 zero_le_one)
  | succ n => exact Icc_subset_Icc_left (by positivity)

theorem exists_mem_chart {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ∃ l, x ∈ chart l := by
  rcases hx.1.eq_or_lt with rfl | h
  · exact ⟨0, rfl⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
    exact ⟨n + 1, hn.le, hx.2⟩

/-- The derivatives of a function with a chain are differentiable on the charts. -/
theorem IsChain.differentiableOn_unchain {g : ℕ → ℝ → ℝ} (hg : IsChain 0 1 ν g) (l i : ℕ) :
    DifferentiableOn ℝ (unchain ν g i) (chart l) := by
  cases l with
  | zero => exact differentiableOn_singleton
  | succ n =>
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    exact ((hg.hasDerivWithinAt_unchain i ⟨hx0, hx.2⟩).mono
      (chart_subset (n + 1))).differentiableWithinAt

section Family

variable {ε : ℕ → ℝ} (hε : IsFactor ν ε) (hν : ∀ k, 0 < ν k) {L : ℕ → ℝ → ℝ}
  (hL : IsChain 0 1 ν L) (hLc : ∀ k, ContinuousOn (L k) (Icc 0 1))

include hε hν hL in
theorem isChain_series_add {c : ℕ → ℝ} (hc : ∀ m, |c m| ≤ 1) :
    IsChain 0 1 ν fun k s => series ν ε c k s + L k s := fun k s hs => by
  have h1 := (hε.hasDerivAt_series hν hc k (s := s)
    ⟨hs.1, hs.2.trans_lt one_lt_two⟩).hasDerivWithinAt (s := Icc 0 1)
  refine (h1.add (hL k s hs)).congr_deriv ?_
  rw [sub_zero]
  ring

include hε hν hLc in
theorem continuousOn_series_add {c : ℕ → ℝ} (hc : ∀ m, |c m| ≤ 1) (k : ℕ) :
    ContinuousOn (fun s => series ν ε c k s + L k s) (Icc 0 1) := by
  refine ContinuousOn.add ?_ (hLc k)
  have h1 := (hε.continuousOn_series hν k).comp (f := fun s : ℝ => ((fun m => ⟨c m,
    abs_le.1 (hc m)⟩ : ℕ → Icc (-1 : ℝ) 1), s)) (s := Icc 0 1) (by fun_prop)
    fun s hs => ⟨mem_univ _, hs.1, hs.2.trans one_le_two⟩
  exact h1

include hν in
theorem isChain_chainPow (m : ℕ) : IsChain 0 1 ν fun k s => ε m * chainPow ν m k s :=
  fun k s hs => by
    refine (((hasDerivAt_chainPow hν m k hs.1).const_mul (ε m)).congr_deriv ?_).hasDerivWithinAt
    rw [sub_zero]
    ring

/-- The functions with their derivatives, on the charts. -/
noncomputable def family : ParamFamily ℕ where
  Z := chart
  isCompact l := by
    cases l with
    | zero => exact isCompact_singleton
    | succ n => exact isCompact_Icc
  v c _ i x := unchain ν (fun k s => series ν ε c k s + L k s) i x
  e m _ i x := unchain ν (fun k s => ε m * chainPow ν m k s) i x
  add c hc κ _ K u l i x hx := by
    have hx' := chart_subset l hx
    rw [← unchain_sum, ← unchain_add]
    refine unchain_congr (fun k => ?_) i
    rw [hε.series_add hc K u k ⟨hx'.1, hx'.2.trans one_le_two⟩]
    ring
  continuousOn l i := by
    have h1 (k : ℕ) : ContinuousOn (fun p : (ℕ → Icc (-1 : ℝ) 1) × ℝ =>
        series ν ε (fun m => p.1 m) k p.2 + L k p.2) (univ ×ˢ chart l) :=
      ((hε.continuousOn_series hν k).mono (prod_mono_right ((chart_subset l).trans
        (Icc_subset_Icc_right one_le_two)))).add
        ((hLc k).comp continuousOn_snd fun p hp => chart_subset l hp.2)
    cases l with
    | zero =>
      refine (h1 i).congr fun p hp => ?_
      have hp2 : p.2 = 0 := hp.2
      simp only [hp2, unchain_zero]
    | succ n =>
      have h2 : ∀ p ∈ (univ : Set (ℕ → Icc (-1 : ℝ) 1)) ×ˢ chart (n + 1), p.2 ≠ 0 :=
        fun p hp => (lt_of_lt_of_le (by positivity) hp.2.1).ne'
      refine ContinuousOn.congr (f := fun p => ∑ k ∈ Finset.range (i + 1),
        (unchainCoeff ν i k : ℝ) * p.2 ^ ((expo ν k : ℝ) - i) *
          (series ν ε (fun m => p.1 m) k p.2 + L k p.2)) ?_ fun p hp => unchain_of_ne _ _ (h2 p hp)
      exact continuousOn_finsetSum _ fun k _ => (continuousOn_const.mul
        (continuousOn_snd.rpow_const fun p hp => .inl (h2 p hp))).mul (h1 k)
  differentiableOn_v c hc l i := (isChain_series_add hε hν hL hc).differentiableOn_unchain l i
  differentiableOn_e m l i := (isChain_chainPow hν m).differentiableOn_unchain l i

/-- The first functions have independent jets at finitely many different points. -/
theorem exists_det_ne_zero {N h : ℕ} (l : Fin N → ℕ) {z : Fin N → ℝ} (hz : Function.Injective z)
    (hz0 : ∀ t, 0 ≤ z t) :
    ∃ K : Fin N × Fin h → ℕ, ((family hε hν hL hLc).jetMatrix l K z).det ≠ 0 := by
  refine ⟨fun s => finProdFinEquiv s, fun hdet => ?_⟩
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine hu0 (funext fun s => ?_)
  let w : Fin (N * h) → ℝ := fun m => u (finProdFinEquiv.symm m) * ε m
  have h1 (t : Fin N) : ∀ i < h, unchain ν (powSum ν w) i (z t) = 0 := fun i hi => by
    have h2 := congrFun hu (t, ⟨i, hi⟩)
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at h2
    rw [← h2]
    let g (s : Fin N × Fin h) (k : ℕ) (x : ℝ) : ℝ :=
      ε (finProdFinEquiv s) * chainPow ν (finProdFinEquiv s) k x
    have h3 (k : ℕ) : powSum ν w k (z t) = ∑ s, u s * g s k (z t) := by
      rw [powSum, ← finProdFinEquiv.sum_comp]
      exact Finset.sum_congr rfl fun s _ => by simp only [w, g, Equiv.symm_apply_apply]; ring
    rw [unchain_congr (g' := fun k x => ∑ s, u s * g s k x) h3, unchain_sum]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have h2 := eq_zero_of_interpolation hν hz hz0 fun t => eq_zero_of_unchain (hz0 t) (h1 t)
  have h3 : u s * ε (finProdFinEquiv s) = 0 := by
    have h4 := congrFun h2 (finProdFinEquiv s)
    simpa only [w, Equiv.symm_apply_apply, Pi.zero_apply] using h4
  exact (mul_eq_zero.1 h3).resolve_right (hε.pos _).ne'

/-- **Generic series of powers.** For all sequences `c` of numbers in `[-1, 1]` outside of a meagre
set the function `L 0 + ∑ m, c m * ε m * chainPow ν m 0` is generic on `[0, 1]`. -/
theorem eventually_isGeneric : ∀ᶠ c : ℕ → Icc (-1 : ℝ) 1 in residual _,
    (JetData.ofChain hν (fun k s => series ν ε (fun m => c m) k s + L k s)
      (isChain_series_add hε hν hL fun m => abs_le.2 (c m).2)
      (continuousOn_series_add hε hν hLc fun m => abs_le.2 (c m).2)).IsGeneric := by
  filter_upwards [(family hε hν hL hLc).eventually_residual] with c hc Y hY h
  let e : Fin Y.card ≃ Y := Y.equivFin.symm
  have hz : Function.Injective fun t => (e t).1.2 := fun s t hst =>
    e.injective (Subtype.ext (Prod.ext rfl hst))
  have hzI (t) : (e t).1.2 ∈ Icc (0 : ℝ) 1 := by
    have h1 := hY _ (e t).2
    change _ ∈ Icc ((0 : ℚ) : ℝ) ((1 : ℚ) : ℝ) at h1
    rwa [Rat.cast_zero, Rat.cast_one] at h1
  choose l hl using fun t => exists_mem_chart (hzI t)
  refine (hc Y.card h l _ hl (exists_det_ne_zero hε hν hL hLc l hz fun t => (hzI t).1)).trans_eq
    (congrArg _ ?_)
  have h1 (P) (hP : P ∈ Y) (i l : ℕ) : crd (JetData.ofChain hν
      (fun k s => series ν ε (fun m => c m) k s + L k s)
      (isChain_series_add hε hν hL fun m => abs_le.2 (c m).2)
      (continuousOn_series_add hε hν hLc fun m => abs_le.2 (c m).2)).f P.1 P.2 i =
        crd ((family hε hν hL hLc).v fun m => c m) l P.2 i := by
    cases i with
    | zero => rfl
    | succ i =>
      have h2 := hY P hP
      change _ ∈ Icc ((0 : ℚ) : ℝ) ((1 : ℚ) : ℝ) at h2
      rw [Rat.cast_zero, Rat.cast_one] at h2
      exact indicator_of_mem h2 _
  ext a
  constructor
  · rintro ⟨⟨t, i⟩, rfl⟩
    exact ⟨_, (e t).2, i, Nat.lt_succ_iff.1 i.2, (h1 _ (e t).2 i _).symm⟩
  · rintro ⟨P, hP, i, hi, rfl⟩
    refine ⟨(e.symm ⟨P, hP⟩, ⟨i, Nat.lt_succ_iff.2 hi⟩),
      Eq.trans ?_ (h1 P hP i (l (e.symm ⟨P, hP⟩))).symm⟩
    simp [ParamFamily.coords]

end Family

end GenericJets
