module

public import Formalized.P0102.Slow.Choice
public import Formalized.P0102.PropertyU.Assembly
public import Formalized.P0102.PropertyU.Volume

/-!
# Re-embedding and the lower volume for defects of slow growth

Let `K` be an algebraically closed globally valued field with an element of positive height whose
defects have slow growth, `R` a finitely generated `K`-algebra without zero divisors, `F` its
field of fractions, of transcendence degree `d`, `N = d + 1`, and `ℓ` a global height on `F` that
extends the height of `K`.

* `P0102.Slow.reembed`: Lemma 5.7 of the paper on P0102 for defects of slow growth. It is
  `P0102.reembed` with two changes: the lower bound `v₀ ≤ N! h_a(n) / n ^ N` is assumed for all
  large `n`, and the lower bound for the new tuple holds for all large degrees.
* `P0102.Slow.lvol`: the lower volume of a tuple, the lower limit of `N! h_a(n) / n ^ N`. For
  fields with condition (S) the proof of property (U) uses the upper limit. For defects of slow
  growth the degrees `n` in which the defect is small are only infinitely many, so the lower
  bounds have to hold for all large degrees. In the paper the two limits agree by the arithmetic
  Hilbert-Samuel formula, which is not used here.
* `P0102.Slow.lvol_le`, `P0102.Slow.le_lvol_tmul_const`, `P0102.Slow.exists_point_le_lvol`: the
  properties of the lower volume that correspond to `P0102.vol_le`, `P0102.le_vol_tmul_const` and
  `P0102.exists_point_le_vol`.
-/

@[expose] public noncomputable section

open Filter Topology

universe w

namespace P0102.Slow

/-- The lower volume of a tuple: the lower limit of `N! * secHeight a n / n ^ N` for `N = d + 1`,
written as the supremum of the numbers that are below almost all terms. -/
def lvol {e : ℝ} {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] (H : GVFHeight e K)
    {ι : Type*} [Finite ι] (a : ι → F) : ℝ :=
  sSup {v : ℝ | ∀ᶠ n : ℕ in atTop,
    v ≤ (dimF K F + 1).factorial * secHeight H a n / (n : ℝ) ^ (dimF K F + 1)}

variable {e : ℝ} {K : Type w} [Field K] [IsAlgClosed K] (H : GVFHeight e K)
  (hpos : ∃ x, 0 < H.ht x) (hslow : H.SlowGrowth) (R : Type w) [CommRing R] [IsDomain R]
  [Algebra K R] [Algebra.FiniteType K R] (ℓ : GVFHeight e (FractionRing R))
  (hℓ : ∀ {n : ℕ} (x : Fin n → K), ℓ.toFun (algebraMap K (FractionRing R) ∘ x) = H.toFun x)
  {ι κ : Type*} [Finite ι] [Finite κ]

include hpos hslow hℓ

/-- Re-embedding (Lemma 5.7 of the paper) for defects of slow growth: a tuple whose arithmetic
Hilbert function is at least `v₀ n ^ N / N!` for all large `n` can be replaced by tuples whose
volume and height are almost those of the metric minus a constant of height `s`. -/
theorem reembed {a : ι → FractionRing R} (ha : IsEmb K a) {s : ℝ} (hs : 0 ≤ s) {v₀ : ℝ}
    (hv : ∀ᶠ n : ℕ in atTop, v₀ ≤ (dimF K (FractionRing R) + 1).factorial * secHeight H a n /
      (n : ℝ) ^ (dimF K (FractionRing R) + 1))
    (h : 0 < v₀ - (dimF K (FractionRing R) + 1 : ℕ) * s * Deg K a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (p : Fin m → FractionRing R) (k : ℕ), 0 < k ∧ IsEmb K p ∧
      Below K p (tpow a k) ∧
      (∀ᶠ n : ℕ in atTop,
        (v₀ - (dimF K (FractionRing R) + 1 : ℕ) * s * Deg K a - δ) *
            (k : ℝ) ^ (dimF K (FractionRing R) + 1) ≤
          (dimF K (FractionRing R) + 1).factorial * secHeight H p n /
            (n : ℝ) ^ (dimF K (FractionRing R) + 1)) ∧
      ℓ.height p / k ≤ ℓ.height a - s + δ := by
  have hF := trdeg_fractionRing_lt_aleph0 K R
  obtain ⟨i₀⟩ := ha.1
  have hi := ha.2.1 i₀
  set d := dimF K (FractionRing R) with hd
  obtain ⟨c, hc, hadm⟩ := exists_admissible hslow hF hi
  rw [← hd] at hc
  have hρ := H.rho_nonneg
  have hr0 (n : ℕ) : (0 : ℝ) ≤ (secRank K a n : ℝ) := Nat.cast_nonneg _
  have hr1 (n : ℕ) : (1 : ℝ) ≤ (secRank K a n : ℝ) := by
    exact_mod_cast Reembed.secRank_pos hi n
  have hr := fun (ε : ℝ) (hε : 0 < ε) => eventually_secRank_le hF a hε
  rw [← hd] at hr
  have hB : ∀ᶠ n : ℕ in atTop, (secRank K a n : ℝ) ≤ (Deg K a + 1) * (n : ℝ) ^ d := by
    filter_upwards [hr 1 one_pos, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_le_iff₀ (by positivity)] at hn
    have h1 : (1 : ℝ) ≤ d.factorial := by exact_mod_cast d.factorial_pos
    nlinarith [hr0 n]
  have herr : Tendsto (fun n : ℕ => (d + 1).factorial *
      (c n + (H.rho * (secRank K a n : ℝ) * Real.log ((secRank K a n : ℝ) + 1) + 1)) /
        (n : ℝ) ^ (d + 1)) atTop (𝓝 0) := by
    have h1 := (hc.const_mul ((d + 1).factorial : ℝ)).add
      (Reembed.tendsto_error_div_pow hr0 hB ((d + 1).factorial : ℝ) H.rho)
    rw [mul_zero, add_zero] at h1
    exact h1.congr fun n => by ring
  have hlg : Tendsto (fun n : ℕ => H.rho * Real.log ((secRank K a n : ℝ) + 1) / (n : ℝ)) atTop
      (𝓝 0) := by
    have h1 := (Reembed.tendsto_log_add_one_div hr0 hB).const_mul H.rho
    rw [mul_zero] at h1
    exact h1.congr fun n => by ring
  obtain ⟨n, hn0, hPn, h1, h2, h3⟩ := exists_degree (t := d + 1)
    (h := fun n => secHeight H a n) (r := fun n => (secRank K a n : ℝ)) hr hv hs h (half_pos hδ)
    herr hlg (ℓ.height a) hadm
  have hfac : H.rho * Real.log (secRank K a n).factorial ≤
      H.rho * (secRank K a n : ℝ) * Real.log ((secRank K a n : ℝ) + 1) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Reembed.log_factorial_le _) hρ
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨m, p, hemb, hbelow, hht, hev⟩ := exists_tuple H hpos
    (fun r _ => hslow.exists_defectLE r) R ℓ hℓ ha n hPn (σ := n * s) (by positivity)
    (by linarith)
  have hk : (0 : ℝ) < ((n + (d + 1) : ℕ) : ℝ) := by positivity
  have hfac0 : (0 : ℝ) < ((d + 1).factorial : ℝ) := by exact_mod_cast (d + 1).factorial_pos
  refine ⟨m, p, n + (d + 1), by omega, hemb, hbelow, ?_, ?_⟩
  · have hy' : (v₀ - (d + 1 : ℕ) * s * Deg K a - δ) * ((n + (d + 1) : ℕ) : ℝ) ^ (d + 1) /
        (d + 1).factorial < secHeight H a n - (secRank K a n : ℝ) * (n * s) -
          (c n + H.rho * Real.log (secRank K a n).factorial + 1) := by
      rw [div_lt_iff₀ hfac0]
      have h4 : (v₀ - (d + 1 : ℕ) * s * Deg K a - δ) * ((n + (d + 1) : ℕ) : ℝ) ^ (d + 1) <
          (v₀ - (d + 1 : ℕ) * s * Deg K a - δ / 2) * ((n + (d + 1) : ℕ) : ℝ) ^ (d + 1) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      have h5 := mul_le_mul_of_nonneg_left hfac hfac0.le
      nlinarith
    filter_upwards [hev _ hy', eventually_gt_atTop 0] with l hl hl0
    have hl0' : (0 : ℝ) < l := by exact_mod_cast hl0
    rw [le_div_iff₀ (by positivity)]
    have h6 := mul_le_mul_of_nonneg_left hl hfac0.le
    rw [← mul_assoc, mul_div_cancel₀ _ hfac0.ne'] at h6
    exact h6
  · rw [div_le_iff₀ hk]
    rw [div_le_iff₀ hk] at h3
    have h7 : H.rho * Real.log (secRank K a n) ≤
        H.rho * Real.log ((secRank K a n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hr1 n]) (by linarith)) hρ
    have h8 : (0 : ℝ) ≤ δ / 2 * ((n + (d + 1) : ℕ) : ℝ) := by positivity
    linarith

/-- A number that is at most `N! h_a(n) / n ^ N` for all large `n` is at most `N ℓ(a) Deg a`
(Corollary 5.11 of the paper). -/
theorem le_of_eventually_le_secHeight {a : ι → FractionRing R} (ha : IsEmb K a) {v₀ : ℝ}
    (hv : ∀ᶠ n : ℕ in atTop, v₀ ≤ (dimF K (FractionRing R) + 1).factorial * secHeight H a n /
      (n : ℝ) ^ (dimF K (FractionRing R) + 1)) :
    v₀ ≤ (dimF K (FractionRing R) + 1 : ℕ) * ℓ.height a * Deg K a := by
  by_contra! hlt
  have hD : 0 < Deg K a := Deg_pos (trdeg_fractionRing_lt_aleph0 K R) ha
  have hN : (0 : ℝ) < (dimF K (FractionRing R) + 1 : ℕ) := by positivity
  have ha0 : 0 ≤ ℓ.height a := by
    obtain ⟨i⟩ := ha.1
    exact ℓ.height_nonneg fun h => ha.2.1 i (congrFun h i)
  obtain ⟨s, hs, hs'⟩ := exists_between
    (show ℓ.height a < v₀ / ((dimF K (FractionRing R) + 1 : ℕ) * Deg K a) by
      rw [lt_div_iff₀ (by positivity)]
      linarith)
  rw [lt_div_iff₀ (by positivity)] at hs'
  obtain ⟨m, p, k, -, hp, -, -, hle⟩ := reembed H hpos hslow R ℓ hℓ ha (ha0.trans hs.le) hv
    (show 0 < v₀ - (dimF K (FractionRing R) + 1 : ℕ) * s * Deg K a by linarith)
    (δ := (s - ℓ.height a) / 2) (by linarith)
  have hp0 : 0 ≤ ℓ.height p := by
    obtain ⟨i⟩ := hp.1
    exact ℓ.height_nonneg fun h => hp.2.1 i (congrFun h i)
  linarith [div_nonneg hp0 (Nat.cast_nonneg (α := ℝ) k)]

/-- The numbers that are below almost all terms `N! h_a(n) / n ^ N` are bounded. -/
theorem bddAbove_lvol {a : ι → FractionRing R} (ha : IsEmb K a) :
    BddAbove {v : ℝ | ∀ᶠ n : ℕ in atTop,
      v ≤ (dimF K (FractionRing R) + 1).factorial * secHeight H a n /
        (n : ℝ) ^ (dimF K (FractionRing R) + 1)} :=
  ⟨_, fun _ hv => le_of_eventually_le_secHeight H hpos hslow R ℓ hℓ ha hv⟩

/-- A number that is at most `N! h_a(n) / n ^ N` for all large `n` is at most the lower
volume. -/
theorem le_lvol {a : ι → FractionRing R} (ha : IsEmb K a) {v : ℝ}
    (hv : ∀ᶠ n : ℕ in atTop, v ≤ (dimF K (FractionRing R) + 1).factorial * secHeight H a n /
      (n : ℝ) ^ (dimF K (FractionRing R) + 1)) : v ≤ lvol H a :=
  le_csSup (bddAbove_lvol H hpos hslow R ℓ hℓ ha) hv

omit [IsAlgClosed K] hpos hslow [Algebra.FiniteType K R] hℓ in
/-- A number below the lower volume is at most `N! h_a(n) / n ^ N` for all large `n`. -/
theorem eventually_le_of_lt_lvol {a : ι → FractionRing R} {v : ℝ} (hv : v < lvol H a) :
    ∀ᶠ n : ℕ in atTop, v ≤ (dimF K (FractionRing R) + 1).factorial * secHeight H a n /
      (n : ℝ) ^ (dimF K (FractionRing R) + 1) := by
  have hne : {v : ℝ | ∀ᶠ n : ℕ in atTop,
      v ≤ (dimF K (FractionRing R) + 1).factorial * secHeight H a n /
        (n : ℝ) ^ (dimF K (FractionRing R) + 1)}.Nonempty :=
    ⟨0, Eventually.of_forall fun n =>
      div_nonneg (factorial_mul_secHeight_nonneg H a n) (by positivity)⟩
  obtain ⟨w, hw, hvw⟩ := exists_lt_of_lt_csSup hne hv
  exact hw.mono fun n hn => hvw.le.trans hn

/-- The lower volume is not negative. -/
theorem lvol_nonneg {a : ι → FractionRing R} (ha : IsEmb K a) : 0 ≤ lvol H a :=
  le_lvol H hpos hslow R ℓ hℓ ha (Eventually.of_forall fun n =>
    div_nonneg (factorial_mul_secHeight_nonneg H a n) (by positivity))

/-- The lower volume of an embedding tuple is at most `N ℓ(a) Deg a`. -/
theorem lvol_le {a : ι → FractionRing R} (ha : IsEmb K a) :
    lvol H a ≤ (dimF K (FractionRing R) + 1 : ℕ) * ℓ.height a * Deg K a :=
  le_of_forall_lt_imp_le_of_dense fun _ hv =>
    le_of_eventually_le_secHeight H hpos hslow R ℓ hℓ ha (eventually_le_of_lt_lvol H R hv)

/-- The passage to the limit in an inequality between the Hilbert function of `a` and the
arithmetic Hilbert function of `b`. -/
theorem mul_Deg_le_lvol_add {a : ι → FractionRing R} (ha : IsEmb K a) {b : κ → FractionRing R}
    (hb : IsEmb K b) {c ε : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ n : ℕ in atTop,
      c * ((dimF K (FractionRing R)).factorial * (secRank K a n : ℝ) /
          (n : ℝ) ^ dimF K (FractionRing R)) ≤
        (dimF K (FractionRing R) + 1).factorial * secHeight H b n /
          (n : ℝ) ^ (dimF K (FractionRing R) + 1) + ε) :
    c * Deg K a ≤ lvol H b + ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hc1 : 0 < c + 1 := by linarith
  have h1 : c * (Deg K a - η / (c + 1)) - ε ≤ lvol H b := by
    refine le_lvol H hpos hslow R ℓ hℓ hb ?_
    refine ((eventually_sub_le_secRank R ha (div_pos hη hc1)).and h).mono fun n hn => ?_
    linarith [mul_le_mul_of_nonneg_left hn.1 hc]
  have h2 : c * (η / (c + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ hc1]
    nlinarith
  linarith [mul_sub c (Deg K a) (η / (c + 1))]

/-- The lower volume of the product with a constant tuple `c` is at least `N Deg a h(c)`. -/
theorem le_lvol_tmul_const {a : ι → FractionRing R} (ha : IsEmb K a) {c : κ → K}
    (hc : ∀ j, c j ≠ 0) [Nonempty κ] :
    (dimF K (FractionRing R) + 1 : ℕ) * Deg K a * H.height c ≤
      lvol H (tmul a (algebraMap K (FractionRing R) ∘ c)) := by
  have hc0 : c ≠ 0 := fun h0 => hc (Classical.arbitrary κ) (congrFun h0 _)
  have h0 := H.height_nonneg hc0
  have hemb : IsEmb K (tmul a (algebraMap K (FractionRing R) ∘ c)) :=
    ha.tmul fun j => (map_ne_zero (algebraMap K (FractionRing R))).2 (hc j)
  have h := mul_Deg_le_lvol_add H hpos hslow R ℓ hℓ ha hemb
    (c := (dimF K (FractionRing R) + 1 : ℕ) * H.height c) (ε := 0) (by positivity) ?_
  · rwa [add_zero, mul_right_comm] at h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [add_zero, secHeight_tmul_const H a hc0, Nat.factorial_succ, pow_succ, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_mul]
  have h1 := secHeight_nonneg H a n
  have h2 : 0 ≤ ((dimF K (FractionRing R) + 1 : ℕ) : ℝ) * (dimF K (FractionRing R)).factorial *
    secHeight H a n * (n : ℝ) ^ dimF K (FractionRing R) := by positivity
  linarith

/-- A point whose height is bounded by a lower volume: for an embedding tuple `a`, a tuple `B` of
nonzero elements of `R` and `g ≠ 0` there is a point `φ` over `K` with `φ g ≠ 0`, `φ ∘ B ≠ 0` and
`N * Deg a * h(φ ∘ B) ≤ lvol (a ⊗ B) + ε`. -/
theorem exists_point_le_lvol [Nonempty κ] {a : ι → FractionRing R} (ha : IsEmb K a) (B : κ → R)
    (hB : ∀ j, B j ≠ 0) {g : R} (hg : g ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : R →ₐ[K] K, φ g ≠ 0 ∧ (∃ j, φ (B j) ≠ 0) ∧
      (dimF K (FractionRing R) + 1 : ℕ) * Deg K a * H.height (fun j => φ (B j)) ≤
        lvol H (tmul a fun j => algebraMap R (FractionRing R) (B j)) + ε := by
  obtain ⟨φ, hφg, ⟨j, hj⟩, h⟩ := exists_point_le_secHeight H ha B hB hg hε
  refine ⟨φ, hφg, ⟨j, hj⟩, ?_⟩
  have h0 : 0 ≤ H.height fun j => φ (B j) := H.height_nonneg fun h => hj (congrFun h j)
  have hemb : IsEmb K (tmul a fun j => algebraMap R (FractionRing R) (B j)) := ha.tmul fun j =>
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 (hB j)
  have h1 := mul_Deg_le_lvol_add H hpos hslow R ℓ hℓ ha hemb
    (c := (dimF K (FractionRing R) + 1 : ℕ) * H.height fun j => φ (B j)) (ε := ε) (by positivity)
    (h.mono fun n hn => by rwa [mul_right_comm] at hn)
  rwa [mul_right_comm] at h1

end P0102.Slow
