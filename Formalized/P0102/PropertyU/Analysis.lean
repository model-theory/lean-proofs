module

public import Formalized.P0102.PropertyU.VolumeTheory
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A point of small height from a volume theory

This file contains the argument of Proposition 5.13 of the paper on P0102, for the interface
`P0102.VolumeTheory`. Write `u_A = ℓ(A) + η` and `v = ℓ(B) + η` for a small `η > 0`, and let `M` be
the supremum of `vol A / u_A ^ N` over all metrics `A`. Re-embedding shows that `M` is finite and
that `vol A - N s D_A ≤ M (u_A - s) ^ N` for `0 ≤ s ≤ u_A`. For a metric `A` at which the supremum
is almost attained, the second inequality with `s = τ u_A` bounds `D_A` from below, and the
property `move` with `t v = σ u_A`, where `σ` is close to `1 / N`, bounds the height of `B` at a
point from above. Together they give `h(B(φ)) ≤ (1 + 1 / N) ^ N * ℓ(B) + ε`, and
`(1 + 1 / N) ^ N < 3`.

* `P0102.VolumeTheory.vol_le`: the volume of a metric `A` is at most `N ℓ(A) D_A`.
* `P0102.VolumeTheory.exists_bound`: the supremum `M` is finite, positive, and almost attained.
* `P0102.VolumeTheory.vol_sub_le`: the bound for `vol A - N s D_A`.
* `P0102.VolumeTheory.exists_point_le`: the bound for the height of `B` at a point.
* `P0102.VolumeTheory.exists_point`: a volume theory gives a point `φ` over `K` with
  `h(B(φ)) < 3 * ℓ(B) + ε`.
-/

@[expose] public section

open Filter Topology

universe w

namespace P0102

open GVFHeight

/-! ### Three facts on real numbers -/

/-- The number `(1 + 1 / N) ^ N` is less than `3`. -/
theorem one_add_one_div_pow_lt_three {N : ℕ} (hN : 1 ≤ N) : (1 + 1 / N : ℝ) ^ N < 3 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  calc (1 + 1 / N : ℝ) ^ N ≤ Real.exp (1 / N) ^ N := by
        gcongr
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ = Real.exp 1 := by
        rw [← Real.exp_natCast_mul, mul_one_div_cancel hN0]
    _ < 3 := Real.exp_one_lt_three

/-- The choice of the small number `τ` in the proof of `P0102.VolumeTheory.exists_point`. For
`τ → 0` the two sides tend to `N (1 + 1 / N) ^ N` and to `3 N`. -/
theorem exists_small_lt_three_mul {N : ℕ} (hN : 1 ≤ N) : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
    N * ((1 + 1 / N + τ) ^ N + τ) < 3 * (∑ i ∈ Finset.range N, (1 - τ) ^ i - τ) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h : ∀ᶠ τ : ℝ in 𝓝 0,
      N * ((1 + 1 / N + τ) ^ N + τ) < 3 * (∑ i ∈ Finset.range N, (1 - τ) ^ i - τ) := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    have h1 := mul_lt_mul_of_pos_left (one_add_one_div_pow_lt_three hN) hN0
    simpa [mul_comm (3 : ℝ)] using h1
  obtain ⟨τ, ⟨h1, h2⟩, h3⟩ := (((h.and (Iio_mem_nhds one_pos)).filter_mono
    nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  exact ⟨τ, h3, h2, h1⟩

/-- The computation at the end of the proof of `P0102.VolumeTheory.exists_point`. Here `u` is the
height of the metric plus `η`, `V` its volume, `D` its degree, `M` the number of
`P0102.VolumeTheory.exists_bound`, `v` the height of `B` plus `η`, and `h` the height of `B` at
the point. -/
theorem lt_three_mul_of_le {N : ℕ} {τ M u v V D t h : ℝ} (hN : 1 ≤ N) (hτ : 0 < τ)
    (hτN : N * ((1 + 1 / N + τ) ^ N + τ) < 3 * (∑ i ∈ Finset.range N, (1 - τ) ^ i - τ))
    (hM : 0 < M) (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) (hh : 0 ≤ h)
    (h1 : (1 - τ ^ 2) * M * u ^ N ≤ V) (h2 : V - N * (τ * u) * D ≤ M * (u - τ * u) ^ N)
    (h3 : N * t * D * h ≤ M * (u + t * v) ^ N + τ * M * u ^ N)
    (h4 : u ≤ N * (t * v)) (h5 : t * v ≤ (1 / N + τ) * u) : h < 3 * v := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set S : ℝ := ∑ i ∈ Finset.range N, (1 - τ) ^ i - τ with hS
  set E : ℝ := (1 + 1 / N + τ) ^ N + τ with hE
  have hE0 : 0 < E := by positivity
  have hS0 : 0 < S := by
    have := (mul_pos hN0 hE0).trans hτN
    linarith
  have hMu : 0 < M * u ^ N := by positivity
  -- the lower bound for the degree
  have hτS : τ * S = 1 - τ ^ 2 - (1 - τ) ^ N := by
    have h6 := mul_neg_geom_sum (1 - τ) N
    rw [sub_sub_cancel] at h6
    rw [hS, mul_sub, h6]
    ring
  have h6 : M * u ^ N * S ≤ N * u * D := by
    have h7 : (u - τ * u) ^ N = (1 - τ) ^ N * u ^ N := by rw [← mul_pow]; ring
    rw [h7] at h2
    refine le_of_mul_le_mul_left ?_ hτ
    linear_combination h1 + h2 + M * u ^ N * hτS
  -- the upper bound for the height
  have h7 : N * t * D * h ≤ M * u ^ N * E := by
    have h8 : (u + t * v) ^ N ≤ (1 + 1 / N + τ) ^ N * u ^ N := by
      rw [← mul_pow]
      gcongr
      linarith
    have h9 := mul_le_mul_of_nonneg_left h8 hM.le
    rw [hE]
    linear_combination h3 + h9
  have h8 : S * (t * h) ≤ u * E := by
    refine le_of_mul_le_mul_left ?_ hMu
    linear_combination mul_le_mul_of_nonneg_right h6 (mul_nonneg ht.le hh) +
      mul_le_mul_of_nonneg_left h7 hu.le
  have h9 : S * h ≤ N * v * E := by
    refine le_of_mul_le_mul_left ?_ ht
    linear_combination h8 + mul_le_mul_of_nonneg_right h4 hE0.le
  refine lt_of_mul_lt_mul_left ?_ hS0.le
  linear_combination h9 + mul_lt_mul_of_pos_left hτN hv

namespace VolumeTheory

variable {e : ℝ} {K : Type w} [Field K] {H : GVFHeight e K} {R : Type w} [CommRing R]
  [IsDomain R] [Algebra K R] {ℓ : GVFHeight e (FractionRing R)} {n : ℕ} {B : Fin n → R} {g : R}
  (T : VolumeTheory H R ℓ B g)

/-- The volume of a metric `A` is at most `N ℓ(A) D_A`: otherwise re-embedding gives a metric of
negative height. -/
theorem vol_le (A : T.Metric) : T.vol A ≤ T.N * T.ht A * T.deg A := by
  by_contra! h
  have hN : (0 : ℝ) < T.N * T.deg A :=
    mul_pos (Nat.cast_pos.2 T.one_le_N) (T.deg_pos A)
  obtain ⟨s, hs1, hs2⟩ := exists_between (show T.ht A < T.vol A / (T.N * T.deg A) by
    rw [lt_div_iff₀ hN]
    linarith)
  rw [lt_div_iff₀ hN] at hs2
  obtain ⟨P, -, hP⟩ := T.reembed A s ((T.ht_nonneg A).trans hs1.le) (by linarith)
    ((s - T.ht A) / 2) (by linarith)
  linarith [T.ht_nonneg P]

/-- For `η > 0` let `M` be the supremum of `vol A / (ℓ(A) + η) ^ N` over all metrics `A`. It is
finite and positive, and it is almost attained. -/
theorem exists_bound {η : ℝ} (hη : 0 < η) : ∃ M : ℝ, 0 < M ∧
    (∀ A, T.vol A ≤ M * (T.ht A + η) ^ T.N) ∧
      ∀ c < 1, ∃ A, c * M * (T.ht A + η) ^ T.N ≤ T.vol A := by
  obtain ⟨A₀, hA₀⟩ := T.exists_vol_pos
  obtain ⟨D, hD⟩ := T.deg_bounded
  have hu (A : T.Metric) : 0 < (T.ht A + η) ^ T.N :=
    pow_pos (add_pos_of_nonneg_of_pos (T.ht_nonneg A) hη) _
  have hD0 : 0 ≤ D := (T.deg_pos A₀).le.trans (hD A₀)
  have hbdd : BddAbove (Set.range fun A => T.vol A / (T.ht A + η) ^ T.N) := by
    refine ⟨T.N * D / η ^ (T.N - 1), ?_⟩
    rintro _ ⟨A, rfl⟩
    have h0 := T.ht_nonneg A
    have h1 : η ^ (T.N - 1) ≤ (T.ht A + η) ^ (T.N - 1) := by
      gcongr
      linarith
    have h2 : (T.ht A + η) ^ T.N = (T.ht A + η) ^ (T.N - 1) * (T.ht A + η) := by
      rw [← pow_succ, Nat.sub_add_cancel T.one_le_N]
    have h3 : T.vol A ≤ T.N * D * (T.ht A + η) := by
      calc T.vol A ≤ T.N * T.ht A * T.deg A := T.vol_le A
        _ ≤ T.N * (T.ht A + η) * D := by
            have := hD A
            have := (T.deg_pos A).le
            gcongr
            linarith
        _ = T.N * D * (T.ht A + η) := by ring
    beta_reduce
    rw [div_le_div_iff₀ (hu A) (pow_pos hη _), h2]
    calc T.vol A * η ^ (T.N - 1) ≤ T.N * D * (T.ht A + η) * (T.ht A + η) ^ (T.N - 1) := by
          gcongr
      _ = T.N * D * ((T.ht A + η) ^ (T.N - 1) * (T.ht A + η)) := by ring
  have hM : 0 < ⨆ A, T.vol A / (T.ht A + η) ^ T.N :=
    (div_pos hA₀ (hu A₀)).trans_le (le_ciSup hbdd A₀)
  refine ⟨_, hM, fun A => (div_le_iff₀ (hu A)).1 (le_ciSup hbdd A), fun c hc => ?_⟩
  have : Nonempty T.Metric := ⟨A₀⟩
  obtain ⟨A, hA⟩ := exists_lt_of_lt_ciSup (mul_lt_of_lt_one_left hM hc)
  exact ⟨A, ((lt_div_iff₀ (hu A)).1 hA).le⟩

variable {T}

/-- The bound for `vol A - N s D_A`, for `s` between `0` and `ℓ(A) + η`. It follows from
re-embedding. -/
theorem vol_sub_le {η M : ℝ} (hM : 0 < M) (hη : 0 < η)
    (h : ∀ A, T.vol A ≤ M * (T.ht A + η) ^ T.N) (A : T.Metric) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ T.ht A + η) :
    T.vol A - T.N * s * T.deg A ≤ M * (T.ht A + η - s) ^ T.N := by
  rcases le_or_gt (T.vol A - T.N * s * T.deg A) 0 with h0 | h0
  · exact h0.trans (mul_nonneg hM.le (pow_nonneg (sub_nonneg.2 hs') _))
  have key (δ : ℝ) (hδ : δ ∈ Set.Ioi (0 : ℝ)) :
      T.vol A - T.N * s * T.deg A ≤ M * (T.ht A + η - s + δ) ^ T.N + δ := by
    obtain ⟨P, hP1, hP2⟩ := T.reembed A s hs h0 δ hδ
    have h1 : (T.ht P + η) ^ T.N ≤ (T.ht A + η - s + δ) ^ T.N :=
      pow_le_pow_left₀ (add_nonneg (T.ht_nonneg P) hη.le) (by linarith) _
    have h2 := mul_le_mul_of_nonneg_left h1 hM.le
    linarith [h P]
  have hlim : Tendsto (fun δ : ℝ => M * (T.ht A + η - s + δ) ^ T.N + δ) (𝓝[>] 0)
      (𝓝 (M * (T.ht A + η - s) ^ T.N)) := by
    have hc : Continuous fun δ : ℝ => M * (T.ht A + η - s + δ) ^ T.N + δ := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

/-- The bound for the height of `B` at a suitable point. It follows from the property `move`. -/
theorem exists_point_le {η M : ℝ} (h : ∀ A, T.vol A ≤ M * (T.ht A + η) ^ T.N) (A : T.Metric)
    {t : ℚ} (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ) : ∃ φ : R →ₐ[K] K, φ g ≠ 0 ∧ (∃ i, φ (B i) ≠ 0) ∧
      T.N * t * T.deg A * H.height (fun i => φ (B i)) ≤
        M * (T.ht A + η + t * (ℓ.height (fun i => algebraMap R (FractionRing R) (B i)) + η)) ^ T.N
          + δ := by
  obtain ⟨A', φ, h1, h2, h3, h4⟩ := T.move A t ht δ hδ
  refine ⟨φ, h2, h3, h4.trans ?_⟩
  have ht0 : (0 : ℝ) < 1 + t := by
    have : (0 : ℝ) < t := Rat.cast_pos.2 ht
    linarith
  have h5 := mul_le_mul_of_nonneg_left (h A') (pow_pos ht0 T.N).le
  have h6 : (1 + t : ℝ) * (T.ht A' + η) =
      T.ht A + η + t * (ℓ.height (fun i => algebraMap R (FractionRing R) (B i)) + η) := by
    rw [mul_add, h1]
    ring
  rw [← h6, mul_pow]
  linarith

end VolumeTheory

variable {e : ℝ} {K : Type w} [Field K]

/-- A volume theory gives a point over `K` at which the height of `B` is less than
`3 * ℓ(B) + ε`. -/
theorem VolumeTheory.exists_point {H : GVFHeight e K} {R : Type w} [CommRing R] [IsDomain R]
    [Algebra K R] {ℓ : GVFHeight e (FractionRing R)} {n : ℕ} {B : Fin n → R} {g : R}
    (T : VolumeTheory H R ℓ B g) (hB : ∃ i, B i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : R →ₐ[K] K, φ g ≠ 0 ∧ (∃ i, φ (B i) ≠ 0) ∧
      H.height (fun i => φ (B i)) <
        3 * ℓ.height (fun i => algebraMap R (FractionRing R) (B i)) + ε := by
  obtain ⟨i₀, hi₀⟩ := hB
  have hb : 0 ≤ ℓ.height (fun i => algebraMap R (FractionRing R) (B i)) :=
    ℓ.height_nonneg (Function.ne_iff.2 ⟨i₀, fun h =>
      hi₀ (IsFractionRing.injective R (FractionRing R) (h.trans (map_zero _).symm))⟩)
  have hη : 0 < ε / 3 := by positivity
  have hN0 : (0 : ℝ) < T.N := Nat.cast_pos.2 T.one_le_N
  obtain ⟨M, hM, hle, hsup⟩ := T.exists_bound hη
  obtain ⟨τ, hτ, hτ1, hτN⟩ := exists_small_lt_three_mul T.one_le_N
  obtain ⟨A, hA⟩ := hsup (1 - τ ^ 2) (by linarith [pow_pos hτ 2])
  have hu : 0 < T.ht A + ε / 3 := add_pos_of_nonneg_of_pos (T.ht_nonneg A) hη
  have hv := add_pos_of_nonneg_of_pos hb hη
  -- the rational number `t`
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show (T.ht A + ε / 3) /
      (T.N * (ℓ.height (fun i => algebraMap R (FractionRing R) (B i)) + ε / 3)) <
      (1 / T.N + τ) * (T.ht A + ε / 3) /
        (ℓ.height (fun i => algebraMap R (FractionRing R) (B i)) + ε / 3) by
    rw [← div_div, div_lt_div_iff_of_pos_right hv, add_mul, one_div_mul_eq_div]
    exact lt_add_of_pos_right _ (mul_pos hτ hu))
  have ht0 : (0 : ℝ) < t := lt_of_le_of_lt (by positivity) ht1
  rw [div_lt_iff₀ (mul_pos hN0 hv)] at ht1
  rw [lt_div_iff₀ hv] at ht2
  obtain ⟨φ, hφg, hφB, hφ⟩ := exists_point_le hle A (Rat.cast_pos.1 ht0)
    (show 0 < τ * M * (T.ht A + ε / 3) ^ T.N by positivity)
  refine ⟨φ, hφg, hφB, ?_⟩
  have h1 := lt_three_mul_of_le T.one_le_N hτ hτN hM hu hv ht0
    (H.height_nonneg (Function.ne_iff.2 hφB)) hA
    (vol_sub_le hM hη hle A (mul_pos hτ hu).le (mul_le_of_le_one_left hu.le hτ1.le)) hφ
    (by linarith) ht2.le
  linarith

end P0102
