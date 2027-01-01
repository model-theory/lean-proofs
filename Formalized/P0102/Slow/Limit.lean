module

public import Formalized.P0102.PropertyU.Reembed.Flag
public import Formalized.P0102.PropertyU.Degree
public import Formalized.P0102.PropertyU.Theory

/-!
# The Hilbert function of an embedding tuple has a limit

Let `K` be an algebraically closed field, `R` a finitely generated `K`-algebra without zero
divisors, `F` its field of fractions, of transcendence degree `d`, and `a` an embedding tuple with
the Hilbert function `r_n = dim W_n`. The degree `Deg a` is defined as the upper limit of
`d! r_n / n ^ d`.

* `P0102.Slow.eventually_mul_pow_le`: a monotone sequence `u` with `c l ^ D ≤ u (m l)` for all
  `l = j q + 1` satisfies `c' L ^ D ≤ m ^ D u L` for every `c' < c` and all large `L`.
* `P0102.Slow.eventually_sub_le_secRank`: `Deg a - δ ≤ d! r_n / n ^ d` for all large `n`. So
  `d! r_n / n ^ d` converges to `Deg a`.

The second statement follows from the first one and from the dimension count
`r_{(n + d + 1) l} ≥ r_n l ^ d` for all `l` prime to some `q`
(`P0102.Reembed.exists_le_finrank_pow_mul`).
-/

@[expose] public noncomputable section

open Filter Topology

universe w

namespace P0102.Slow

/-- A sequence that is monotone from the index `1` on and satisfies `c l ^ D ≤ u (m l)` for all
`l = j q + 1` satisfies `c' L ^ D ≤ m ^ D u L` for every `c' < c` and all large `L`. -/
theorem eventually_mul_pow_le {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hmono : ∀ n n', 0 < n → n ≤ n' → u n ≤ u n') {m q D : ℕ} (hm : 0 < m) (hq : 0 < q) {c : ℝ}
    (h : ∀ j : ℕ, c * ((j * q + 1 : ℕ) : ℝ) ^ D ≤ u (m * (j * q + 1))) {c' : ℝ} (hc' : c' < c) :
    ∀ᶠ L : ℕ in atTop, c' * (L : ℝ) ^ D ≤ (m : ℝ) ^ D * u L := by
  rcases le_or_gt c' 0 with hc0 | hc0
  · exact Eventually.of_forall fun L => (mul_nonpos_of_nonpos_of_nonneg hc0 (by positivity)).trans
      (mul_nonneg (by positivity) (hu L))
  have hc : 0 < c := hc0.trans hc'
  -- `(c' / c) L ^ D ≤ (L - m q) ^ D` for large `L`
  have h1 : Tendsto (fun L : ℕ => (1 - ((m * q : ℕ) : ℝ) / L) ^ D) atTop (𝓝 ((1 - 0) ^ D)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat ((m * q : ℕ) : ℝ)).const_sub 1).pow D
  rw [sub_zero, one_pow] at h1
  have h2 := h1.eventually_const_lt ((div_lt_one hc).2 hc')
  filter_upwards [h2, eventually_ge_atTop (m * q + m)] with L hL hLm
  have hL0 : (0 : ℝ) < L := by
    have : 0 < L := lt_of_lt_of_le (Nat.add_pos_right _ hm) hLm
    exact_mod_cast this
  -- the index `l = j q + 1` with `m l ≤ L < m (l + q)`
  have hdiv : 1 ≤ L / m := (Nat.le_div_iff_mul_le hm).2 (by omega)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = (L / m - 1) / q := ⟨_, rfl⟩
  have hl1 : j * q + 1 ≤ L / m := by
    have := Nat.div_mul_le_self (L / m - 1) q
    rw [← hj] at this
    omega
  have hl2 : L / m < j * q + 1 + q := by
    have := Nat.lt_div_mul_add (a := L / m - 1) hq
    rw [← hj] at this
    omega
  have hml : m * (j * q + 1) ≤ L := (Nat.mul_le_mul_left m hl1).trans (Nat.mul_div_le L m)
  have hLlt : L < m * (j * q + 1 + q) := by
    have h3 : L < m * (L / m + 1) := Nat.lt_mul_div_succ L hm
    exact h3.trans_le (Nat.mul_le_mul_left m hl2)
  have h4 : (L : ℝ) - ((m * q : ℕ) : ℝ) ≤ ((m * (j * q + 1) : ℕ) : ℝ) := by
    have : (L : ℝ) ≤ ((m * (j * q + 1 + q) : ℕ) : ℝ) := by exact_mod_cast hLlt.le
    push_cast at this ⊢
    linarith
  have h5 : (0 : ℝ) ≤ (L : ℝ) - ((m * q : ℕ) : ℝ) := by
    have : ((m * q : ℕ) : ℝ) ≤ L := by exact_mod_cast (Nat.le_add_right _ m).trans hLm
    linarith
  calc c' * (L : ℝ) ^ D = c * (c' / c * (L : ℝ) ^ D) := by field_simp
    _ ≤ c * ((1 - ((m * q : ℕ) : ℝ) / L) ^ D * (L : ℝ) ^ D) := by gcongr
    _ = c * ((L : ℝ) - ((m * q : ℕ) : ℝ)) ^ D := by
        rw [← mul_pow, sub_mul, one_mul, div_mul_cancel₀ _ hL0.ne']
    _ ≤ c * (((m * (j * q + 1) : ℕ) : ℝ)) ^ D := by gcongr
    _ = (m : ℝ) ^ D * (c * ((j * q + 1 : ℕ) : ℝ) ^ D) := by
        rw [Nat.cast_mul, mul_pow]
        ring
    _ ≤ (m : ℝ) ^ D * u (m * (j * q + 1)) := by gcongr; exact h j
    _ ≤ (m : ℝ) ^ D * u L := by
        gcongr
        exact hmono _ _ (Nat.mul_pos hm (Nat.succ_pos _)) hml

variable {K : Type w} [Field K] [IsAlgClosed K] (R : Type w) [CommRing R] [IsDomain R]
  [Algebra K R] [Algebra.FiniteType K R] {ι : Type*} [Finite ι]

/-- The Hilbert function of an embedding tuple is at least `(Deg a - δ) n ^ d / d!` for all large
`n`. Together with `P0102.eventually_secRank_le` this says that `d! r_n / n ^ d` converges to the
degree. -/
theorem eventually_sub_le_secRank {a : ι → FractionRing R} (ha : IsEmb K a) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Deg K a - δ ≤
      (dimF K (FractionRing R)).factorial * (secRank K a n : ℝ) /
        (n : ℝ) ^ dimF K (FractionRing R) := by
  have hF := trdeg_fractionRing_lt_aleph0 K R
  set d := dimF K (FractionRing R) with hd
  obtain ⟨q, hq, hdim⟩ := Reembed.exists_le_finrank_pow_mul R ha
  rw [← hd] at hdim
  -- a degree `n` at which the quotient is large
  have h1 : Tendsto (fun n : ℕ => (Deg K a - δ) * (1 + ((d + 1 : ℕ) : ℝ) / n) ^ d) atTop
      (𝓝 ((Deg K a - δ) * (1 + 0) ^ d)) :=
    (((tendsto_const_div_atTop_nhds_zero_nat ((d + 1 : ℕ) : ℝ)).const_add 1).pow d).const_mul _
  rw [add_zero, one_pow, mul_one] at h1
  obtain ⟨n, hn, hn1, hn0⟩ := ((frequently_le_secRank hF a (half_pos hδ)).and_eventually
    ((h1.eventually_lt_const (by linarith : Deg K a - δ < Deg K a - δ / 2)).and
      (eventually_gt_atTop 0))).exists
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [le_div_iff₀ (by positivity)] at hn
  have hc' : (Deg K a - δ) * ((n + (d + 1) : ℕ) : ℝ) ^ d < d.factorial * (secRank K a n : ℝ) := by
    refine lt_of_lt_of_le ?_ hn
    calc (Deg K a - δ) * ((n + (d + 1) : ℕ) : ℝ) ^ d
        = (Deg K a - δ) * (1 + ((d + 1 : ℕ) : ℝ) / n) ^ d * (n : ℝ) ^ d := by
          rw [mul_assoc, ← mul_pow, add_mul, div_mul_cancel₀ _ hn0'.ne', one_mul, Nat.cast_add]
      _ < (Deg K a - δ / 2) * (n : ℝ) ^ d := by gcongr
  have key := eventually_mul_pow_le (u := fun L => d.factorial * (secRank K a L : ℝ))
    (fun L => by positivity)
    (fun L L' hL hLL' => mul_le_mul_of_nonneg_left
      (by exact_mod_cast secRank_le_secRank a hL hLL') (by positivity))
    (Nat.add_pos_left hn0 (d + 1)) hq (D := d) (c := d.factorial * (secRank K a n : ℝ))
    (fun j => by
      have := finite_W (K := K) a n
      have h2 := hdim (j * q + 1) (Nat.succ_pos _)
        ((Nat.coprime_mul_right_add_left 1 q j).2 (Nat.coprime_one_left q)) (W K a n)
      have hW : W K a n ^ (j * q + 1) * W K a ((d + 1) * (j * q + 1)) =
          W K a ((n + (d + 1)) * (j * q + 1)) := by
        rw [EmbMetric.W_eq_pow a n, ← pow_mul, ← EmbMetric.W_eq_pow a (n * (j * q + 1)),
          ← EmbMetric.W_add]
        congr 1
        ring
      rw [hW] at h2
      have h3 : ((secRank K a n * (j * q + 1) ^ d : ℕ) : ℝ) ≤
          (secRank K a ((n + (d + 1)) * (j * q + 1)) : ℝ) := by exact_mod_cast h2
      push_cast at h3 ⊢
      nlinarith [h3, (by positivity : (0 : ℝ) ≤ d.factorial)])
    hc'
  filter_upwards [key, eventually_gt_atTop 0] with L hL hL0
  have hL0' : (0 : ℝ) < L := by exact_mod_cast hL0
  rw [le_div_iff₀ (by positivity)]
  have hpos : (0 : ℝ) < ((n + (d + 1) : ℕ) : ℝ) ^ d := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  calc ((n + (d + 1) : ℕ) : ℝ) ^ d * ((Deg K a - δ) * (L : ℝ) ^ d)
      = (Deg K a - δ) * ((n + (d + 1) : ℕ) : ℝ) ^ d * (L : ℝ) ^ d := by ring
    _ ≤ _ := hL

end P0102.Slow
