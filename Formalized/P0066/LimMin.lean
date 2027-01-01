module

public import Formalized.Common.OMinimalReal
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# P0066: partial derivatives of limits and of minima

Let `D` be an o-minimal structure on the real field. We prove two facts about partial derivatives
of definable functions.

* `ae_tendsto_partialDeriv`: if `H (z, t) → h z` for `t → 0`, then the partial derivatives of
  `H (·, t)` converge to those of `h` at almost every point `z`.
* `ae_mem_of_isLeast`: let `g z` be the least value of `x ↦ h (z, x)`, and suppose that at almost
  every point some of the partial derivatives of `h` form a vector in the set `W₁`. Then, at almost
  every point, the same partial derivatives of `g` form a vector in the closed set `W₂`, if `W₂`
  contains `α • v + β • v'` for all `v` and `v'` in `W₁` and all `α, β ≥ 0`.

In the second statement there may be no point `x` at which the minimum is attained and `h` is well
behaved. We therefore approach the minimum from both sides; the unknown derivative of the point
where the minimum is attained cancels in a suitable convex combination.
-/

@[expose] public section

namespace P0066

open Set Filter Topology MeasureTheory Real.OMinimalStructure

/-! ### Functions of one variable -/

/-- If the functions `f t` have derivative at least `c > 0` on a segment for all small `t > 0`, then
they cannot converge to the same limit at both ends of the segment as `t → 0`. -/
theorem false_of_le_deriv {f : ℝ → ℝ → ℝ} {s₀ s₁ c l : ℝ} (hs : s₀ < s₁) (hc : 0 < c)
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc s₀ s₁, DifferentiableAt ℝ (f t) s ∧ c ≤ deriv (f t) s)
    (h₀ : Tendsto (fun t ↦ f t s₀) (𝓝[>] 0) (𝓝 l))
    (h₁ : Tendsto (fun t ↦ f t s₁) (𝓝[>] 0) (𝓝 l)) : False := by
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), c * (s₁ - s₀) ≤ f t s₁ - f t s₀ := by
    filter_upwards [hd] with t ht
    refine (convex_Icc s₀ s₁).mul_sub_le_image_sub_of_le_deriv
      (fun s hs ↦ (ht s hs).1.continuousAt.continuousWithinAt)
      (fun s hs ↦ (ht s (interior_subset hs)).1.differentiableWithinAt)
      (fun s hs ↦ (ht s (interior_subset hs)).2) s₀ (left_mem_Icc.2 hs.le) s₁
      (right_mem_Icc.2 hs.le) hs.le
  have h3 := ge_of_tendsto (h₁.sub h₀) h2
  rw [sub_self] at h3
  exact absurd h3 (not_le.2 (mul_pos hc (sub_pos.2 hs)))

/-- At a minimum of a continuous function the derivative on the right is not negative. -/
theorem not_eventually_deriv_neg {f : ℝ → ℝ} (hf : Continuous f) {ξ : ℝ} (hξ : ∀ x, f ξ ≤ f x) :
    ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv f (ξ + t) < 0 := by
  intro h
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  have hε : 0 < ε := hε
  have hanti : StrictAntiOn f (Icc ξ (ξ + ε)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hf.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have : x - ξ ∈ Ioo 0 ε := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa using hsub this
  exact absurd (hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)) (not_lt.2 (hξ _))

/-- At a minimum of a continuous function the derivative on the left is not positive. -/
theorem not_eventually_deriv_pos {f : ℝ → ℝ} (hf : Continuous f) {ξ : ℝ} (hξ : ∀ x, f ξ ≤ f x) :
    ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv f (ξ - t) := by
  intro h
  refine not_eventually_deriv_neg (f := fun x ↦ f (-x)) (hf.comp continuous_neg) (ξ := -ξ)
    (fun x ↦ by simpa using hξ (-x)) ?_
  filter_upwards [h] with t ht
  rw [deriv_comp_neg]
  have : -(-ξ + t) = ξ - t := by ring
  rw [this]
  linarith

/-- The last step in the proof of the lemma on minima. -/
theorem mem_of_frequently {m : ℕ} {W₁ W₂ : Set (Fin m → ℝ)} (hW₂ : IsClosed W₂)
    (hWW : ∀ v ∈ W₁, ∀ v' ∈ W₁, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α • v + β • v' ∈ W₂)
    {l : Filter ℝ} {P Q G H : ℝ → Fin m → ℝ} {α β : ℝ → ℝ} {X g : Fin m → ℝ}
    (hG : Tendsto G l (𝓝 g)) (hH : Tendsto H l (𝓝 g))
    (h : ∃ᶠ t in l, P t ∈ W₁ ∧ Q t ∈ W₁ ∧ 0 ≤ α t ∧ 0 ≤ β t ∧
      G t = P t + α t • X ∧ H t = Q t - β t • X) : g ∈ W₂ := by
  rw [← hW₂.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ⟨hP, hQ, hα, hβ, hGt, hHt⟩, h1, h2⟩ :=
    (h.and_eventually ((Metric.tendsto_nhds.1 hG ε hε).and (Metric.tendsto_nhds.1 hH ε hε))).exists
  rcases (add_nonneg hα hβ).eq_or_lt with h0 | h0
  · have hα0 : α t = 0 := le_antisymm (by linarith) hα
    refine ⟨G t, ?_, by rwa [dist_comm]⟩
    have := hWW _ hP _ hP 1 0 zero_le_one le_rfl
    simpa [hGt, hα0] using this
  · refine ⟨(β t / (α t + β t)) • G t + (α t / (α t + β t)) • H t, ?_, ?_⟩
    · have := hWW _ hP _ hQ (β t / (α t + β t)) (α t / (α t + β t)) (by positivity) (by positivity)
      convert this using 1
      rw [hGt, hHt, smul_add, smul_sub, smul_smul, smul_smul]
      have h3 : β t / (α t + β t) * α t = α t / (α t + β t) * β t := by ring
      rw [h3]
      abel
    · have hconv := (convex_ball g ε) (Metric.mem_ball.2 h1) (Metric.mem_ball.2 h2)
        (a := β t / (α t + β t)) (b := α t / (α t + β t)) (by positivity) (by positivity)
        (by field_simp; ring)
      rw [dist_comm]
      exact hconv

/-! ### Limits -/

variable {D : Real.OMinimalStructure} {N : ℕ}

theorem partialDeriv_castSucc_snoc (H : (Fin (N + 1) → ℝ) → ℝ) (i : Fin N) (z : Fin N → ℝ) (t : ℝ) :
    partialDeriv i.castSucc H (Fin.snoc z t) =
      deriv (fun s ↦ H (Fin.snoc (Function.update z i s) t)) (z i) := by
  simp only [partialDeriv, Fin.snoc_castSucc, ← Fin.snoc_update]

/-- The set of all `z` such that the partial derivative of `K (·, t)` at `z` exists and is at least
`c` for all `t` in `(0, ε)` is a null set if `K (z, t) → 0` for `t → 0`. -/
theorem volume_setOf_le_partialDeriv_eq_zero {K : (Fin (N + 1) → ℝ) → ℝ}
    (hK : D.IsDefinableFun univ K)
    (hlim : ∀ z, Tendsto (fun t ↦ K (Fin.snoc z t)) (𝓝[>] 0) (𝓝 0)) (i : Fin N) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) :
    volume {z : Fin N → ℝ | ∀ t, 0 < t ∧ t < ε →
      DifferentiableAt ℝ (fun s ↦ K (Fin.snoc (Function.update z i s) t)) (z i) ∧
        c ≤ deriv (fun s ↦ K (Fin.snoc (Function.update z i s) t)) (z i)} = 0 := by
  by_contra hne
  have hdef : D.IsDefinable {z : Fin N → ℝ | ∀ t, 0 < t ∧ t < ε →
      DifferentiableAt ℝ (fun s ↦ K (Fin.snoc (Function.update z i s) t)) (z i) ∧
        c ≤ deriv (fun s ↦ K (Fin.snoc (Function.update z i s) t)) (z i)} := by
    have h1 := isDefinable_setOf_differentiableAt_update hK i.castSucc
    have h2 := isDefinable_setOf_le (isDefinableFun_const D (N + 1) c)
      (isDefinableFun_partialDeriv hK i.castSucc)
    have h3 := (((IsDefinable.const_lt_coord D 0 (Fin.last N)).inter
      (IsDefinable.coord_lt_const D (Fin.last N) ε)).compl.union (h1.inter h2)).forall_snoc
    refine h3.of_eq ?_
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, Fin.snoc_last,
      Fin.snoc_castSucc, ← Fin.snoc_update, partialDeriv_castSucc_snoc, ← imp_iff_not_or]
  obtain ⟨a, b, hab, hsub⟩ := hdef.exists_openBox_subset hne
  -- a segment in the direction of the `i`-th coordinate
  let z : Fin N → ℝ := fun j ↦ (a j + b j) / 2
  have hz : z ∈ Real.OpenBox a b := fun j ↦ by constructor <;> simp only [z] <;> linarith [hab j]
  let s₁ : ℝ := (z i + b i) / 2
  have hs : z i < s₁ := by simp only [s₁]; linarith [(hz i).2]
  have hmem : ∀ s ∈ Icc (z i) s₁, Function.update z i s ∈ Real.OpenBox a b := by
    intro s hs' j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      refine ⟨(hz j).1.trans_le hs'.1, hs'.2.trans_lt ?_⟩
      simp only [s₁]; linarith [(hz j).2]
    · rw [Function.update_of_ne hj]; exact hz j
  refine false_of_le_deriv (f := fun t s ↦ K (Fin.snoc (Function.update z i s) t)) (l := 0) hs hc
    ?_ (hlim _) (hlim _)
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht s hs'
  have := hsub (hmem s hs') t ht
  simpa using this

/-- **Derivatives of limits.** If `H (z, t) → h z` for `t → 0`, then the partial derivatives of
`H (·, t)` converge to those of `h` at almost every point. -/
theorem ae_tendsto_partialDeriv {H : (Fin (N + 1) → ℝ) → ℝ} (hH : D.IsDefinableFun univ H)
    {h : (Fin N → ℝ) → ℝ}
    (hlim : ∀ z, Tendsto (fun t ↦ H (Fin.snoc z t)) (𝓝[>] 0) (𝓝 (h z))) (i : Fin N) :
    ∀ᵐ z, Tendsto (fun t ↦ partialDeriv i.castSucc H (Fin.snoc z t)) (𝓝[>] 0)
      (𝓝 (partialDeriv i h z)) := by
  have hh : D.IsDefinableFun univ h := isDefinableFun_of_tendsto hH hlim
  -- the difference `K`, which tends to `0`
  let K : (Fin (N + 1) → ℝ) → ℝ := fun y ↦ H y - h (Fin.init y)
  have hK : D.IsDefinableFun univ K :=
    hH.sub (hh.comp_univ (g := Fin.init) fun j ↦ isDefinableFun_apply D j.castSucc)
  have hK0 : ∀ z, Tendsto (fun t ↦ K (Fin.snoc z t)) (𝓝[>] 0) (𝓝 0) := fun z ↦ by
    simpa [K] using (hlim z).sub_const (h z)
  have hK0' : ∀ z, Tendsto (fun t ↦ -K (Fin.snoc z t)) (𝓝[>] 0) (𝓝 0) := fun z ↦ by
    simpa using (hK0 z).neg
  -- the exceptional sets
  have h1 : ∀ᵐ z : Fin N → ℝ, ∀ n : ℕ, ¬ ∀ t, 0 < t ∧ t < 1 / ((n : ℝ) + 1) →
      DifferentiableAt ℝ (fun s ↦ K (Fin.snoc (Function.update z i s) t)) (z i) ∧
        1 / ((n : ℝ) + 1) ≤ deriv (fun s ↦ K (Fin.snoc (Function.update z i s) t)) (z i) :=
    ae_all_iff.2 fun n ↦ measure_eq_zero_iff_ae_notMem.1
      (volume_setOf_le_partialDeriv_eq_zero hK hK0 i (by positivity) (by positivity))
  have h2 : ∀ᵐ z : Fin N → ℝ, ∀ n : ℕ, ¬ ∀ t, 0 < t ∧ t < 1 / ((n : ℝ) + 1) →
      DifferentiableAt ℝ (fun s ↦ -K (Fin.snoc (Function.update z i s) t)) (z i) ∧
        1 / ((n : ℝ) + 1) ≤ deriv (fun s ↦ -K (Fin.snoc (Function.update z i s) t)) (z i) :=
    ae_all_iff.2 fun n ↦ measure_eq_zero_iff_ae_notMem.1
      (volume_setOf_le_partialDeriv_eq_zero (K := fun y ↦ -K y) hK.neg hK0' i (by positivity)
        (by positivity))
  have h3 : ∀ᵐ z : Fin N → ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      DifferentiableAt ℝ (fun s ↦ H (Function.update (Fin.snoc z t : Fin (N + 1) → ℝ)
        i.castSucc s)) ((Fin.snoc z t : Fin (N + 1) → ℝ) i.castSucc) := by
    refine (isDefinable_setOf_differentiableAt_update hH i.castSucc).ae_eventually_snoc ?_
    filter_upwards [ae_differentiableAt hH] with y hy
    refine DifferentiableAt.comp (y i.castSucc) (g := H) ?_
      (hasDerivAt_update y i.castSucc _).differentiableAt
    simpa using hy
  have h4 : ∀ᵐ z : Fin N → ℝ, DifferentiableAt ℝ (fun s ↦ h (Function.update z i s)) (z i) := by
    filter_upwards [ae_differentiableAt hh] with z hz
    refine DifferentiableAt.comp (z i) (g := h) ?_ (hasDerivAt_update z i _).differentiableAt
    simpa using hz
  filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
  have hz3 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      DifferentiableAt ℝ (fun s ↦ H (Fin.snoc (Function.update z i s) t)) (z i) := by
    filter_upwards [hz3] with t ht
    simpa only [Fin.snoc_castSucc, ← Fin.snoc_update] using ht
  -- the derivative of `K`
  have hKd : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      DifferentiableAt ℝ (fun s ↦ K (Fin.snoc (Function.update z i s) t)) (z i) ∧
      deriv (fun s ↦ K (Fin.snoc (Function.update z i s) t)) (z i) =
        partialDeriv i.castSucc H (Fin.snoc z t) - partialDeriv i h z := by
    filter_upwards [hz3] with t ht
    have : (fun s ↦ K (Fin.snoc (Function.update z i s) t)) =
        (fun s ↦ H (Fin.snoc (Function.update z i s) t)) - fun s ↦ h (Function.update z i s) := by
      ext s; simp [K]
    rw [this]
    exact ⟨ht.sub hz4, by rw [deriv_sub ht hz4, partialDeriv_castSucc_snoc]; rfl⟩
  rw [← tendsto_sub_nhds_zero_iff]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  -- by the dichotomy, a failure gives an exceptional set
  have key : ∀ {L : (Fin (N + 1) → ℝ) → ℝ}, D.IsDefinableFun univ L →
      (¬ ∀ k : ℕ, ¬ ∀ t, 0 < t ∧ t < 1 / ((k : ℝ) + 1) →
        DifferentiableAt ℝ (fun s ↦ L (Fin.snoc (Function.update z i s) t)) (z i) ∧
        1 / ((k : ℝ) + 1) ≤ deriv (fun s ↦ L (Fin.snoc (Function.update z i s) t)) (z i)) ∨
      ((∀ᶠ t in 𝓝[>] (0 : ℝ),
        DifferentiableAt ℝ (fun s ↦ L (Fin.snoc (Function.update z i s) t)) (z i)) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        deriv (fun s ↦ L (Fin.snoc (Function.update z i s) t)) (z i) < 1 / ((n : ℝ) + 1)) := by
    intro L hL
    have hS := isDefinable_setOf_le (isDefinableFun_const D (N + 1) (1 / ((n : ℝ) + 1)))
      (isDefinableFun_partialDeriv hL i.castSucc)
    rcases hS.eventually_mem_or_eventually_notMem z with h5 | h5
    · by_cases h6 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          DifferentiableAt ℝ (fun s ↦ L (Fin.snoc (Function.update z i s) t)) (z i)
      · left
        intro hall
        obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h5.and h6)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
        refine hall (max n k) fun t ht ↦ ?_
        have h7 : 1 / (((max n k : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          Nat.one_div_le_one_div (le_max_left n k)
        have h8 : 1 / (((max n k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          Nat.one_div_le_one_div (le_max_right n k)
        obtain ⟨h9, h10⟩ := hsub ⟨ht.1, ht.2.trans_le (h8.trans hk.le)⟩
        rw [mem_ofPred_eq, partialDeriv_castSucc_snoc] at h9
        exact ⟨h10, h7.trans h9⟩
      · exact .inr fun h ↦ absurd h h6
    · right
      intro _
      filter_upwards [h5] with t ht
      rw [partialDeriv_castSucc_snoc] at ht
      exact not_le.1 ht
  have hup := (key hK).resolve_left (not_not.2 hz1) (hKd.mono fun t ht ↦ ht.1)
  have hdown := (key hK.neg).resolve_left (not_not.2 hz2) (hKd.mono fun t ht ↦ ht.1.neg)
  filter_upwards [hup, hdown, hKd] with t h5 h6 h7
  rw [show (fun s ↦ -K (Fin.snoc (Function.update z i s) t)) =
    -fun s ↦ K (Fin.snoc (Function.update z i s) t) from rfl, deriv.neg, h7.2] at h6
  rw [h7.2] at h5
  rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-! ### Minima -/

/-- A property that holds almost everywhere holds for arbitrarily small `t > 0`. -/
theorem frequently_of_ae {P : ℝ → Prop} (h : ∀ᵐ t, P t) : ∃ᶠ t in 𝓝[>] (0 : ℝ), P t := by
  intro hn
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hn
  have h1 : volume (Ioo (0 : ℝ) ε) = 0 :=
    measure_mono_null (fun t ht ↦ hsub ht) (ae_iff.1 h)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_zero] at h1
  exact absurd h1 (not_le.2 hε)

theorem partialDeriv_last_snoc (h : (Fin (N + 1) → ℝ) → ℝ) (z : Fin N → ℝ) (x : ℝ) :
    partialDeriv (Fin.last N) h (Fin.snoc z x) = deriv (fun s ↦ h (Fin.snoc z s)) x := by
  simp only [partialDeriv, Fin.snoc_last, Fin.update_snoc_last]

/-- The chain rule for the partial derivatives of `z ↦ h (z, ξ z + c)`. -/
theorem deriv_comp_shear {h : (Fin (N + 1) → ℝ) → ℝ} {ξ : (Fin N → ℝ) → ℝ} {z : Fin N → ℝ} {c : ℝ}
    (hξ : DifferentiableAt ℝ ξ z) (hh : DifferentiableAt ℝ h (Fin.snoc z (ξ z + c))) (j : Fin N) :
    deriv (fun s ↦ h (Fin.snoc (Function.update z j s) (ξ (Function.update z j s) + c))) (z j) =
      partialDeriv j.castSucc h (Fin.snoc z (ξ z + c)) +
        deriv (fun x ↦ h (Fin.snoc z x)) (ξ z + c) * partialDeriv j ξ z := by
  set A := fderiv ℝ h (Fin.snoc z (ξ z + c)) with hA
  -- the three curves
  have h1 : HasDerivAt (fun s ↦ ξ (Function.update z j s)) (partialDeriv j ξ z) (z j) := by
    refine DifferentiableAt.hasDerivAt (DifferentiableAt.comp (z j) (g := ξ) ?_
      (hasDerivAt_update z j _).differentiableAt)
    simpa using hξ
  have h2 : HasDerivAt (fun s ↦ (Fin.snoc (Function.update z j s)
      (ξ (Function.update z j s) + c) : Fin (N + 1) → ℝ))
      (Fin.snoc (Pi.single j 1) (partialDeriv j ξ z)) (z j) := by
    refine hasDerivAt_pi.2 fun i ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simpa using h1.add_const c
    · simpa using hasDerivAt_pi.1 (hasDerivAt_update z j (z j)) i
  have h3 : HasDerivAt (fun s ↦ (Fin.snoc z s : Fin (N + 1) → ℝ))
      (Pi.single (Fin.last N) 1) (ξ z + c) := by
    have h5 : (fun s ↦ (Fin.snoc z s : Fin (N + 1) → ℝ)) =
        Function.update (Fin.snoc z 0 : Fin (N + 1) → ℝ) (Fin.last N) := by
      ext1 s; rw [Fin.update_snoc_last]
    rw [h5]
    exact hasDerivAt_update _ _ _
  have h4 : HasDerivAt (fun s ↦ (Function.update (Fin.snoc z (ξ z + c)) j.castSucc s :
      Fin (N + 1) → ℝ)) (Pi.single j.castSucc 1) (z j) :=
    hasDerivAt_update (Fin.snoc z (ξ z + c) : Fin (N + 1) → ℝ) j.castSucc (z j)
  have e2 : deriv (fun s ↦ h (Fin.snoc (Function.update z j s) (ξ (Function.update z j s) + c)))
      (z j) = A (Fin.snoc (Pi.single j 1) (partialDeriv j ξ z)) :=
    (hh.hasFDerivAt.comp_hasDerivAt_of_eq (z j) h2 (by simp)).deriv
  have e3 : deriv (fun x ↦ h (Fin.snoc z x)) (ξ z + c) = A (Pi.single (Fin.last N) 1) :=
    (hh.hasFDerivAt.comp_hasDerivAt_of_eq (ξ z + c) h3 rfl).deriv
  have e4 : partialDeriv j.castSucc h (Fin.snoc z (ξ z + c)) = A (Pi.single j.castSucc 1) := by
    rw [partialDeriv, Fin.snoc_castSucc]
    refine (hh.hasFDerivAt.comp_hasDerivAt_of_eq (z j) h4 ?_).deriv
    rw [← Fin.snoc_update, Function.update_eq_self]
  have e5 : (Fin.snoc (Pi.single j 1) (partialDeriv j ξ z) : Fin (N + 1) → ℝ) =
      Pi.single j.castSucc 1 + partialDeriv j ξ z • Pi.single (Fin.last N) (1 : ℝ) := by
    ext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp [(Fin.castSucc_lt_last j).ne']
    · simp [Pi.single_apply, (Fin.castSucc_lt_last i).ne]
  rw [e2, e3, e4, e5, map_add, map_smul, smul_eq_mul, mul_comm]

/-- **Derivatives of minima.** Let `g z` be the least value of `x ↦ h (z, x)`. If at almost every
point some of the partial derivatives of `h` form a vector in `W₁`, then at almost every point the
same partial derivatives of `g` form a vector in `W₂`. -/
theorem ae_mem_of_isLeast {m : ℕ} {h : (Fin (N + 1) → ℝ) → ℝ} (hh : D.IsDefinableFun univ h)
    (hcont : ∀ z, Continuous fun x ↦ h (Fin.snoc z x))
    {g : (Fin N → ℝ) → ℝ} (hg : ∀ z, IsLeast (range fun x ↦ h (Fin.snoc z x)) (g z))
    (ι : Fin m → Fin N) {W₁ W₂ : Set (Fin m → ℝ)} (hW₂ : IsClosed W₂)
    (hWW : ∀ v ∈ W₁, ∀ v' ∈ W₁, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α • v + β • v' ∈ W₂)
    (hae : ∀ᵐ y, (fun i ↦ partialDeriv (ι i).castSucc h y) ∈ W₁) :
    ∀ᵐ z, (fun i ↦ partialDeriv (ι i) g z) ∈ W₂ := by
  -- a definable point `ξ z` where the minimum is attained
  obtain ⟨ξ, hξd, hξ⟩ : ∃ ξ : (Fin N → ℝ) → ℝ, D.IsDefinableFun univ ξ ∧
      ∀ z x, h (Fin.snoc z (ξ z)) ≤ h (Fin.snoc z x) := by
    have hS : D.IsDefinable {y : Fin (N + 1) → ℝ | ∀ x, h y ≤ h (Fin.snoc (Fin.init y) x)} := by
      have h1 : D.IsDefinableFun univ fun w : Fin (N + 1 + 1) → ℝ ↦ h (Fin.init w) :=
        hh.comp_univ fun j ↦ isDefinableFun_apply D j.castSucc
      have h2 : D.IsDefinableFun univ fun w : Fin (N + 1 + 1) → ℝ ↦
          h (Fin.snoc (Fin.init (Fin.init w)) (w (Fin.last _))) := by
        refine hh.comp_univ fun j ↦ ?_
        refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · simpa using isDefinableFun_apply D (Fin.last (N + 1))
        · simpa [Fin.init] using isDefinableFun_apply D j.castSucc.castSucc
      refine (isDefinable_setOf_le h1 h2).forall_snoc.of_eq ?_
      ext y; simp
    obtain ⟨ξ, hξd, hξ⟩ := exists_definableFun_skolem hS
    refine ⟨ξ, hξd, fun z x ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := (hg z).1
    have h3 := hξ z ⟨x₀, fun x ↦ by simpa [hx₀] using (hg z).2 ⟨x, rfl⟩⟩
    simpa using h3 x
  have hgξ : ∀ z, h (Fin.snoc z (ξ z)) = g z := fun z ↦ by
    obtain ⟨x₀, hx₀⟩ := (hg z).1
    exact le_antisymm ((hξ z x₀).trans hx₀.le) ((hg z).2 ⟨ξ z, rfl⟩)
  -- the functions `h (z, ξ z + σ t)`, for `σ = 1` and `σ = -1`
  have hsh : ∀ σ : ℝ, ∀ j : Fin (N + 1), D.IsDefinableFun univ fun y : Fin (N + 1) → ℝ ↦
      (Fin.snoc (Fin.init y) (ξ (Fin.init y) + σ * y (Fin.last N)) : Fin (N + 1) → ℝ) j := by
    intro σ j
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp only [Fin.snoc_last]
      exact (hξd.comp_univ fun j ↦ isDefinableFun_apply D j.castSucc).add
        ((isDefinableFun_const D _ σ).mul (isDefinableFun_apply D _))
    · simpa [Fin.init] using isDefinableFun_apply D j.castSucc
  have hG : ∀ σ : ℝ, ∀ᵐ z, ∀ i, Tendsto (fun t ↦ deriv (fun s ↦
      h (Fin.snoc (Function.update z (ι i) s) (ξ (Function.update z (ι i) s) + σ * t)))
      (z (ι i))) (𝓝[>] 0) (𝓝 (partialDeriv (ι i) g z)) := by
    intro σ
    refine ae_all_iff.2 fun i ↦ ?_
    have h1 := ae_tendsto_partialDeriv (hh.comp_univ (hsh σ)) (h := g) (fun z ↦ ?_) (ι i)
    · filter_upwards [h1] with z hz
      simpa only [partialDeriv_castSucc_snoc, Fin.init_snoc, Fin.snoc_last] using hz
    · simp only [Fin.init_snoc, Fin.snoc_last]
      have h2 : Tendsto (fun t : ℝ ↦ ξ z + σ * t) (𝓝[>] 0) (𝓝 (ξ z)) := by
        have : Tendsto (fun t : ℝ ↦ ξ z + σ * t) (𝓝 0) (𝓝 (ξ z + σ * 0)) :=
          Continuous.tendsto (by fun_prop) 0
        simpa using this.mono_left nhdsWithin_le_nhds
      rw [← hgξ z]
      exact ((hcont z).tendsto (ξ z)).comp h2
  -- the sign of the derivative of `x ↦ h (z, x)` next to the minimum is constant
  have hsign : ∀ σ : ℝ, D.IsDefinable {y : Fin (N + 1) → ℝ | 0 ≤ σ *
      partialDeriv (Fin.last N) h (Fin.snoc (Fin.init y) (ξ (Fin.init y) + σ * y (Fin.last N)))} :=
    fun σ ↦ isDefinable_setOf_le (isDefinableFun_const D _ 0)
      ((isDefinableFun_const D _ σ).mul ((isDefinableFun_partialDeriv hh _).comp_univ (hsh σ)))
  -- almost every point is good
  have hgood : ∀ᵐ z : Fin N → ℝ, ∀ᵐ x : ℝ, DifferentiableAt ℝ h (Fin.snoc z x) ∧
      (fun i ↦ partialDeriv (ι i).castSucc h (Fin.snoc z x)) ∈ W₁ :=
    ae_ae_snoc (P := fun y ↦ DifferentiableAt ℝ h y ∧
      (fun i ↦ partialDeriv (ι i).castSucc h y) ∈ W₁) ((ae_differentiableAt hh).and hae)
  filter_upwards [hG 1, hG (-1), ae_differentiableAt hξd, hgood] with z hz1 hz2 hz3 hz4
  have h1 : ∀ᵐ t : ℝ, DifferentiableAt ℝ h (Fin.snoc z (ξ z + t)) ∧
      (fun i ↦ partialDeriv (ι i).castSucc h (Fin.snoc z (ξ z + t))) ∈ W₁ :=
    (measurePreserving_add_left volume (ξ z)).quasiMeasurePreserving.ae hz4
  have h2 : ∀ᵐ t : ℝ, DifferentiableAt ℝ h (Fin.snoc z (ξ z + -t)) ∧
      (fun i ↦ partialDeriv (ι i).castSucc h (Fin.snoc z (ξ z + -t))) ∈ W₁ := by
    simpa only [sub_eq_add_neg] using
      (Measure.measurePreserving_sub_left volume (ξ z)).quasiMeasurePreserving.ae hz4
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ deriv (fun x ↦ h (Fin.snoc z x)) (ξ z + t) := by
    rcases (hsign 1).eventually_mem_or_eventually_notMem z with h | h
    · simpa [partialDeriv_last_snoc] using h
    · refine absurd ?_ (not_eventually_deriv_neg (hcont z) (hξ z))
      simpa [partialDeriv_last_snoc] using h
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ -deriv (fun x ↦ h (Fin.snoc z x)) (ξ z + -t) := by
    rcases (hsign (-1)).eventually_mem_or_eventually_notMem z with h | h
    · simpa [partialDeriv_last_snoc] using h
    · refine absurd ?_ (not_eventually_deriv_pos (hcont z) (hξ z))
      simpa [partialDeriv_last_snoc, sub_eq_add_neg] using h
  refine mem_of_frequently hW₂ hWW (X := fun i ↦ partialDeriv (ι i) ξ z)
    (P := fun t i ↦ partialDeriv (ι i).castSucc h (Fin.snoc z (ξ z + t)))
    (Q := fun t i ↦ partialDeriv (ι i).castSucc h (Fin.snoc z (ξ z + -t)))
    (α := fun t ↦ deriv (fun x ↦ h (Fin.snoc z x)) (ξ z + t))
    (β := fun t ↦ -deriv (fun x ↦ h (Fin.snoc z x)) (ξ z + -t))
    (tendsto_pi_nhds.2 hz1) (tendsto_pi_nhds.2 hz2)
    (((frequently_of_ae (h1.and h2)).and_eventually (h3.and h4)).mono ?_)
  rintro t ⟨⟨⟨ht1, ht2⟩, ht3, ht4⟩, ht5, ht6⟩
  refine ⟨ht2, ht4, ht5, ht6, ?_, ?_⟩
  · ext i
    simpa using deriv_comp_shear hz3 ht1 (ι i)
  · ext i
    simpa using deriv_comp_shear hz3 ht3 (ι i)

end P0066
