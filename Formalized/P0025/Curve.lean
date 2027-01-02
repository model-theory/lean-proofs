module

public import Formalized.P0025.BDioph
public import Formalized.P0025.CurvePoints
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases

/-!
# P0025: a bounded Diophantine relation for the square root of the logarithm

`P0025.exists_sqrtLog`: there is a bounded Diophantine relation `R` such that for every large
natural number `x` there is some `m` with `R x m`, and `R x m` implies that `m²` lies between two
constant multiples of `log x`.

A relation of this kind is the only source of numbers of small size in the proof that `∀E₁(ℕ)` has
no nonstandard computable model. It says the following. Let `Q` be a rational point on the elliptic
curve `y² = x³ - x + 1`, and let `U` and `U'` be the heights of `Q` and of `Q + (1, 1)`, up to a
bounded factor. (Their exact meaning is explained in `Formalized.P0025.CurvePoints`.) Suppose that
`U ≤ x < U'`. Let `a` be the integer part of `U' / U`, and let `(s, t)` be a solution of the Pell
equation `s² - (a² - 1) t² = 1` with `s ≤ x < 2 a s`, for example the last one with `s ≤ x`. Then
`m` is the index of this solution.

The reason is that `log U` is a quadratic function of the position `n` of `Q` in the group of
rational points, up to a bounded error. So `log x` is about `c n²`, and `log a`, as a difference of
two successive values, is about `2 c k n`, with the constants `c` and `k` of
`P0025.Curve.exists_steps`. The solutions of the Pell equation grow like the powers of a number
between `a` and `2 a`, so that `m` is about `log x / log a`, which is about `n / (2 k)`.
-/

@[expose] public section

namespace P0025

namespace Curve

/-! ### Estimates for real numbers -/

section

open Filter Real

/-- A linear polynomial in `N` is at most a quadratic one if `N` is large. -/
theorem quad_le {c β γ N : ℝ} (hγ : 0 ≤ γ) (h1 : 1 ≤ N) (h : β + γ ≤ c * N) :
    β * N + γ ≤ c * N ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right h (zero_le_one.trans h1),
    mul_nonneg hγ (sub_nonneg.2 h1)]

/-- The real inequalities behind the relation. Let `u` and `u'` be equal to `c n²` and
`c (n + k)²`, up to an error of at most `K`, let `u ≤ L ≤ u'`, and let `α` be equal to `u' - u`, up
to an error of at most `log 2`. If `L` is large, then `n` is large and positive, and `α` is about
`2 c k n`. A number `l` with `l α ≤ L ≤ (l + 1) (α + log 2)` is at most `n` and at least a constant
multiple of `n`, so that `L` lies between two constant multiples of `l²`. -/
theorem exists_estimates {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) {k : ℕ} (hk : 0 < k) :
    ∃ (C : ℕ) (L₀ : ℝ), ∀ (n : ℤ) (u u' L α : ℝ),
      |u - c * n ^ 2| ≤ K → |u' - c * (n + k) ^ 2| ≤ K → u ≤ L → L ≤ u' → L₀ ≤ L →
      α ≤ u' - u → u' - u ≤ α + log 2 →
      (n : ℝ) + 2 < exp α ∧ u' ≤ 2 * L ∧
      ∀ l : ℕ, l * α ≤ L → (l : ℝ) ≤ n ∧
        (L ≤ (l + 1) * (α + log 2) → l ^ 2 * log 2 ≤ C * L ∧ L ≤ C * (l ^ 2 * log 2)) := by
  have hb0 : 0 < log 2 := log_pos one_lt_two
  have hb1 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  set b := log 2
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hk0 : (0 : ℝ) < k := one_pos.trans_le hk1
  have hck : 0 < c * k := mul_pos hc hk0
  have hck2 : 0 < c * k ^ 2 := by positivity
  -- all inequalities between polynomials in `n` that are used hold for large `n`
  have hlin : ∀ a d : ℝ, 0 < a → ∀ᶠ N : ℝ in atTop, d ≤ a * N := fun a d ha =>
    (tendsto_id.const_mul_atTop ha).eventually_ge_atTop d
  obtain ⟨N₀, hN₀⟩ := ((hlin 1 (12 * k) one_pos).and
    ((hlin c (2 * c * k + (c * k ^ 2 + 3 * K)) hc).and
    ((hlin c (2 * K + b + (c * k ^ 2 + 3 * K + b + 1)) hc).and
    ((hlin (c * k) (c * k ^ 2 + 2 * K + b) hck).and
    (hlin (c ^ 2 * k ^ 2 / 2) (1 + 2) (by positivity)))))).exists_forall_of_atTop
  -- a lower bound for `n`
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℝ, 2 * (c * k) * N₁ = c * k ^ 2 + 2 * K :=
    ⟨(c * k ^ 2 + 2 * K) / (2 * (c * k)), by field_simp⟩
  have hN₁0 : 0 ≤ N₁ := by
    have h : 0 ≤ 2 * (c * k) * N₁ := by rw [hN₁]; positivity
    exact nonneg_of_mul_nonneg_right h (by positivity)
  refine ⟨⌈2 / c⌉₊ + ⌈288 * c * k ^ 2 / b⌉₊, c * (|N₀| + N₁ + k) ^ 2 + K + 1,
    fun n u u' L α hu hu' huL hLu' hL hα hα' => ?_⟩
  obtain ⟨hu₁, hu₂⟩ := abs_le.1 hu
  obtain ⟨hu₁', hu₂'⟩ := abs_le.1 hu'
  have hn : N₀ ≤ n := by
    by_contra! h
    have h₁ : 0 ≤ 2 * (c * k) * (n + N₁) := by
      have h' : 2 * (c * k) * (n + N₁) = c * (n + k) ^ 2 + K - (c * n ^ 2 - K) := by
        rw [mul_add, hN₁]
        ring
      linarith
    have h₂ : 0 ≤ (n : ℝ) + N₁ := nonneg_of_mul_nonneg_right h₁ (by positivity)
    have h₃ : ((n : ℝ) + k) ^ 2 ≤ (|N₀| + N₁ + k) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg N₀]) (by linarith [le_abs_self N₀])
    have h₄ := mul_le_mul_of_nonneg_left h₃ hc.le
    linarith
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hN₀ n hn
  have hnl : ∀ l : ℕ, ¬ (l : ℝ) ≤ n → (n : ℝ) + 1 ≤ l := fun l hl => by
    exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast not_le.1 hl : n < l)
  generalize (n : ℝ) = N at *
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := one_pos.trans_le hN1
  have hq₂ : 2 * c * k * N + (c * k ^ 2 + 3 * K) ≤ c * N ^ 2 :=
    quad_le (by positivity) hN1 h₂
  have hq₃ : (2 * K + b) * N + (c * k ^ 2 + 3 * K + b + 1) ≤ c * N ^ 2 :=
    quad_le (by positivity) hN1 h₃
  have hq₅ : 1 * N + 2 ≤ c ^ 2 * k ^ 2 / 2 * N ^ 2 := quad_le two_pos.le hN1 h₅
  have hexp : c * (N + k) ^ 2 = c * N ^ 2 + 2 * c * k * N + c * k ^ 2 := by ring
  rw [hexp] at hu₁' hu₂'
  have hckN : 0 < c * k * N := mul_pos hck hN0
  have hα₁ : 2 * c * k * N + c * k ^ 2 - 2 * K - b ≤ α := by linarith
  have hα₂ : c * k * N ≤ α := by linarith
  have hα₃ : α + b ≤ 3 * (c * k * N) := by linarith
  have hL₁ : c / 2 * N ^ 2 ≤ L := by linarith
  have hL₂ : L ≤ 2 * c * N ^ 2 := by linarith
  have hL0 : 0 ≤ L := le_trans (by positivity) hL₁
  refine ⟨?_, by linarith, fun l hl₁ => ?_⟩
  · have h := quadratic_le_exp_of_nonneg hckN.le
    have h' : (c * k * N) ^ 2 / 2 = c ^ 2 * k ^ 2 / 2 * N ^ 2 := by ring
    have h'' := exp_le_exp.2 hα₂
    linarith
  · have hlN : (l : ℝ) ≤ N := by
      by_contra hl
      have h₆ := mul_le_mul_of_nonneg_right (hnl l hl) (hckN.le.trans hα₂)
      have h₇ := mul_le_mul_of_nonneg_left hα₁ (by linarith : 0 ≤ N + 1)
      have h₈ : c * N ^ 2 ≤ c * k * N ^ 2 :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hk1) (sq_nonneg N)
      have h₉ : 0 ≤ c * k ^ 2 * N := by positivity
      have h₁₀ : (N + 1) * (2 * c * k * N + c * k ^ 2 - 2 * K - b) =
          2 * (c * k * N ^ 2) + c * k ^ 2 * N - (2 * K + b) * N + 2 * c * k * N + c * k ^ 2 -
            2 * K - b := by ring
      linarith
    have hC₁ : 2 / c ≤ (⌈2 / c⌉₊ + ⌈288 * c * k ^ 2 / b⌉₊ : ℕ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ _)
    have hC₂ : 288 * c * k ^ 2 / b ≤ (⌈2 / c⌉₊ + ⌈288 * c * k ^ 2 / b⌉₊ : ℕ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_left _ _)
    generalize ((⌈2 / c⌉₊ + ⌈288 * c * k ^ 2 / b⌉₊ : ℕ) : ℝ) = C at *
    refine ⟨hlN, fun hl₂ => ⟨?_, ?_⟩⟩
    · calc (l : ℝ) ^ 2 * b ≤ N ^ 2 * 1 :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg l) hlN 2) hb1 hb0.le (sq_nonneg N)
        _ = 2 / c * (c / 2 * N ^ 2) := by field_simp
        _ ≤ C * L := mul_le_mul hC₁ hL₁ (by positivity) (le_trans (by positivity) hC₁)
    · have h₆ : L ≤ (l + 1) * (3 * (c * k * N)) :=
        hl₂.trans (mul_le_mul_of_nonneg_left hα₃ (by positivity))
      have h₇ : N ≤ 6 * k * (l + 1) := by
        refine le_of_mul_le_mul_left ?_ (by positivity : 0 < c / 2 * N)
        calc c / 2 * N * N = c / 2 * N ^ 2 := by ring
          _ ≤ (l + 1) * (3 * (c * k * N)) := hL₁.trans h₆
          _ = c / 2 * N * (6 * k * (l + 1)) := by ring
      have h₈ : (1 : ℝ) ≤ l := by
        by_contra! hl
        have hl' : l = 0 := Nat.lt_one_iff.1 (by exact_mod_cast hl)
        subst hl'
        norm_num at h₇
        linarith
      have h₉ : N ≤ 12 * k * l :=
        calc N ≤ 6 * k * (l + 1) := h₇
          _ ≤ 6 * k * (l + l) := by gcongr
          _ = 12 * k * l := by ring
      calc L ≤ 2 * c * N ^ 2 := hL₂
        _ ≤ 2 * c * (12 * k * l) ^ 2 := by gcongr
        _ = 288 * c * k ^ 2 / b * (l ^ 2 * b) := by field_simp; ring
        _ ≤ C * (l ^ 2 * b) := by gcongr

end

/-! ### Coprime numbers -/

/-- A positive number `a` is coprime to `b` if and only if `g a = h b + 1` for some `g` and `h`, and
in this case there are such numbers with `g ≤ b + 1` and `h ≤ a`. -/
theorem exists_bezout {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) :
    ∃ g h : ℕ, g ≤ b + 1 ∧ h ≤ a ∧ g * a = h * b + 1 := by
  rcases Nat.lt_or_ge 1 b with hb | hb
  · obtain ⟨m, hm, h₁⟩ := Nat.exists_mul_mod_eq_one_of_coprime hab hb
    refine ⟨m, a * m / b, by omega, ?_, ?_⟩
    · rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      nlinarith
    · have := Nat.div_add_mod (a * m) b
      rw [h₁] at this
      rw [mul_comm m, mul_comm _ b, this]
  · interval_cases b
    · obtain rfl : a = 1 := by simpa using hab
      exact ⟨1, 0, by omega, by omega, by omega⟩
    · exact ⟨1, a - 1, by omega, by omega, by omega⟩

/-- The relation "`a` is positive and coprime to `b`" is bounded Diophantine. -/
theorem bdioph_coprime : BDioph {v : Fin 2 → ℕ | 0 < v 0 ∧ (v 0).Coprime (v 1)} := by
  have h : BDioph {v : Fin 2 → ℕ | ∃ w : Fin 2 → ℕ, w 0 * v 0 = w 1 * v 1 + 1} := by
    refine BDioph.exists (R := fun v w => w 0 * v 0 = w 1 * v 1 + 1) (by bdioph) 1 1
      fun v w hw => ?_
    have h₀ : 0 < v 0 := Nat.pos_of_ne_zero fun h => by simp [h] at hw
    have h₁ : (v 0).Coprime (v 1) := by
      refine Nat.isCoprime_iff_coprime.1 ⟨w 0, -w 1, ?_⟩
      have : (w 0 : ℤ) * v 0 = w 1 * v 1 + 1 := by exact_mod_cast hw
      linear_combination this
    obtain ⟨g, h, hg, hh, hgh⟩ := exists_bezout h₀ h₁
    refine ⟨![g, h], fun j => ?_, hgh⟩
    have : polyBound 1 1 v = 1 + (v 0 + v 1) := by simp [polyBound]
    rw [this]
    fin_cases j
    · exact hg.trans (by omega)
    · exact hh.trans (by omega)
  refine h.congr fun v => ⟨fun ⟨w, hw⟩ => ⟨Nat.pos_of_ne_zero fun h => by simp [h] at hw, ?_⟩,
    fun ⟨h₀, h₁⟩ => ?_⟩
  · refine Nat.isCoprime_iff_coprime.1 ⟨w 0, -w 1, ?_⟩
    have : (w 0 : ℤ) * v 0 = w 1 * v 1 + 1 := by exact_mod_cast hw
    linear_combination this
  · obtain ⟨g, h, -, -, hgh⟩ := exists_bezout h₀ h₁
    exact ⟨![g, h], hgh⟩

/-- The relation `P0025.Curve.IsStep` is bounded Diophantine; the integer `C` is written as the
difference of two natural numbers. -/
theorem bdioph_isStep :
    BDioph {v : Fin 6 → ℕ | IsStep (v 0) (v 1) ((v 2 : ℤ) - v 3) (v 4) (v 5)} := by
  have h₁ : BDioph {v : Fin 6 → ℕ | 0 < v 0 ∧ (v 0).Coprime (v 1)} :=
    bdioph_coprime.reindex ![0, 1]
  have h₂ : BDioph {v : Fin 6 → ℕ | 0 < v 4 ∧ (v 4).Coprime (v 5)} :=
    bdioph_coprime.reindex ![4, 5]
  exact h₁.and (h₂.and (by bdioph))

/-! ### Counting with a Pell equation -/

open Pell

/-- From one solution of the Pell equation to the next, `s` grows at most by the factor
`2 a`. -/
theorem xn_succ_le {a : ℕ} (a1 : 1 < a) (l : ℕ) : xn a1 (l + 1) ≤ 2 * a * xn a1 l := by
  cases l with
  | zero =>
    rw [Nat.zero_add, xn_one, xn_zero]
    omega
  | succ l =>
    have h : xn a1 (l + 1 + 1) + xn a1 l = 2 * a * xn a1 (l + 1) := xn_succ_succ a1 l
    omega

/-- The solution of the Pell equation with index `l` has `s ≤ (2 a) ^ l`. -/
theorem xn_le_pow {a : ℕ} (a1 : 1 < a) (l : ℕ) : xn a1 l ≤ (2 * a) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    calc xn a1 (l + 1) ≤ 2 * a * xn a1 l := xn_succ_le a1 l
      _ ≤ 2 * a * (2 * a) ^ l := Nat.mul_le_mul_left _ ih
      _ = (2 * a) ^ (l + 1) := by ring

/-- The relation "`(s, t)` is a solution of the Pell equation `s² - (a² - 1) t² = 1` with
`s ≤ x < 2 a s`, and `m` is the remainder of `t` modulo `a - 1`". Since `t` is congruent to the
index of the solution modulo `a - 1`, the number `m` is this index if the index is less than
`a - 1`. -/
def IsCount (x m a s t j : ℕ) : Prop :=
  s * s + t * t = a * a * (t * t) + 1 ∧ s ≤ x ∧ x < 2 * a * s ∧ t + j = a * j + m ∧ m + 1 < a

/-- The Pell equation, with and without subtraction. -/
theorem pell_iff {a s t : ℕ} (a1 : 1 < a) :
    s * s + t * t = a * a * (t * t) + 1 ↔ s * s - (a * a - 1) * t * t = 1 := by
  obtain ⟨d, hd⟩ : ∃ d, a * a = d + 1 := ⟨a * a - 1,
    (Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))).symm⟩
  rw [hd, Nat.add_sub_cancel, Nat.add_mul, one_mul, ← mul_assoc]
  omega

/-- If every `l` with `a ^ l ≤ x` is less than `a - 1`, then `m` is the index of the solution
`(s, t)`. So `a ^ m ≤ x`, and `x < (2 a) ^ (m + 1)`. -/
theorem IsCount.pow_le {x m a s t j : ℕ} (h : IsCount x m a s t j)
    (hx : ∀ l, a ^ l ≤ x → l + 1 < a) : a ^ m ≤ x ∧ x < (2 * a) ^ (m + 1) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have a1 : 1 < a := by omega
  obtain ⟨l, rfl, rfl⟩ : ∃ l, s = xn a1 l ∧ t = yn a1 l := eq_pell a1 ((pell_iff a1).1 h₁)
  have hl : a ^ l ≤ x := (xn_ge_a_pow a1 l).trans h₂
  have hm : l = m := by
    have hl' := hx l hl
    refine Nat.ModEq.eq_of_lt_of_lt ((yn_modEq_a_sub_one a1 l).symm.trans ?_)
      (by omega : l < a - 1) (by omega)
    obtain ⟨e, he⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
    have h₆ : a * j = e * j + j := by rw [he]; ring
    have h₇ : yn a1 l = m + e * j := by omega
    rw [h₇, show a - 1 = e by omega]
    exact Nat.add_mul_mod_self_left m e j
  subst hm
  refine ⟨hl, h₃.trans_le ?_⟩
  calc 2 * a * xn a1 l ≤ 2 * a * (2 * a) ^ l := Nat.mul_le_mul_left _ (xn_le_pow a1 l)
    _ = (2 * a) ^ (l + 1) := by ring

/-- If every `l` with `a ^ l ≤ x` is less than `a - 1`, then `IsCount x m a s t j` has a
solution. -/
theorem exists_isCount {x a : ℕ} (a1 : 1 < a) (hx₀ : 0 < x) (hx : ∀ l, a ^ l ≤ x → l + 1 < a) :
    ∃ m s t j, IsCount x m a s t j := by
  have hex : ∃ n, x < xn a1 n := ⟨x, n_lt_xn a1 x⟩
  obtain ⟨l, hl⟩ : ∃ l, Nat.find hex = l + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have h' := Nat.find_spec hex
    rw [h, xn_zero] at h'
    omega
  have h₁ : x < xn a1 (l + 1) := hl ▸ Nat.find_spec hex
  have h₂ : xn a1 l ≤ x := not_lt.1 (Nat.find_min hex (by omega))
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' (yn_ge_n a1 l)).1 (yn_modEq_a_sub_one a1 l).symm
  refine ⟨l, xn a1 l, yn a1 l, j, (pell_iff a1).2 (pell_eq a1 l), h₂,
    h₁.trans_le (xn_succ_le a1 l), ?_, hx l ((xn_ge_a_pow a1 l).trans h₂)⟩
  have h₃ := yn_ge_n a1 l
  have h₄ : a * j = (a - 1) * j + j := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel a1.le]
  omega

/-- Bounds for the witnesses `t` and `j` of `IsCount`. -/
theorem IsCount.bounds {x m a s t j : ℕ} (h : IsCount x m a s t j) : t ≤ x ∧ j ≤ x := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have a1 : 2 ≤ a := by omega
  have ht : t ≤ s := by
    by_contra! hst
    have h₆ : s * s ≤ t * t := Nat.mul_le_mul hst.le hst.le
    have h₇ : 2 * (t * t) ≤ a * a * (t * t) := Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have hj : 2 * j ≤ a * j := Nat.mul_le_mul_right j a1
  omega

/-- The relation `IsCount` is bounded Diophantine. -/
theorem bdioph_isCount : BDioph {v : Fin 6 → ℕ | IsCount (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)} := by
  unfold IsCount
  bdioph

/-! ### Bounds for the coordinates of a point -/

/-- A bound for the integer `C` in the coordinates of a point. -/
theorem abs_le_of_isStep {U B U' B' x : ℕ} {C : ℤ} (h : IsStep U B C U' B') (hU : U ≤ x)
    (hB : B ≤ 2 * x) : |C| ≤ 10 * x ^ 2 := by
  obtain ⟨-, -, -, -, -, hC, -⟩ := h
  have hU' : (U : ℤ) ≤ x := Int.ofNat_le.2 hU
  have hB' : (B : ℤ) ≤ 2 * x := by exact_mod_cast hB
  have hU₀ : (0 : ℤ) ≤ U := Int.natCast_nonneg U
  have hB₀ : (0 : ℤ) ≤ B := Int.natCast_nonneg B
  have hx₀ : (0 : ℤ) ≤ x := Int.natCast_nonneg x
  generalize (U : ℤ) = u at *
  generalize (B : ℤ) = b at *
  generalize (x : ℤ) = y at *
  have h₁ : (u - 2 * b) ^ 3 ≤ y ^ 3 := (Odd.pow_le_pow (by decide)).2 (by linarith)
  have h₂ : -(u - 2 * b) * b ^ 2 ≤ 4 * y * (2 * y) ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ hB₀ hB' 2) (sq_nonneg b) (by linarith)
  have h₃ : b ^ 3 ≤ (2 * y) ^ 3 := pow_le_pow_left₀ hB₀ hB' 3
  have h₄ : (u - 2 * b) ^ 3 - (u - 2 * b) * b ^ 2 + b ^ 3 ≤ 25 * y ^ 3 := by nlinarith
  have h₅ : C ^ 2 ≤ (10 * y ^ 2) ^ 2 :=
    calc C ^ 2 = b * ((u - 2 * b) ^ 3 - (u - 2 * b) * b ^ 2 + b ^ 3) := hC
      _ ≤ b * (25 * y ^ 3) := mul_le_mul_of_nonneg_left h₄ hB₀
      _ ≤ 2 * y * (25 * y ^ 3) := mul_le_mul_of_nonneg_right hB' (by positivity)
      _ ≤ (10 * y ^ 2) ^ 2 := by nlinarith [pow_nonneg hx₀ 4]
  exact abs_le_of_sq_le_sq h₅ (by positivity)

/-! ### The relation -/

/-- `Q = (U / B - 2, C / B²)` is a point of the curve, `U'` belongs to `Q + (1, 1)` in the same way,
the number `x` lies between `U` and `U'`, and `a` is the integer part of `U' / U`. -/
def IsWindow (x a U B : ℕ) (C : ℤ) (U' B' : ℕ) : Prop :=
  IsStep U B C U' B' ∧ U ≤ x ∧ x < U' ∧ a * U ≤ U' ∧ U' < (a + 1) * U

/-- Let `x` be large. If `IsWindow x a U B C U' B'` holds, then `B`, `U'` and `B'` are bounded by
polynomials in `x`, and every `l` with `a ^ l ≤ x` is less than `a - 1`. If moreover
`x < (2 a) ^ (l + 1)`, then `log x` lies between two constant multiples of `l²`. Every large `x` has
such a window. -/
theorem exists_window : ∃ D X₀ : ℕ, 0 < X₀ ∧
    (∀ {x a U B : ℕ} {C : ℤ} {U' B' : ℕ}, X₀ ≤ x → IsWindow x a U B C U' B' →
      B ≤ 2 * x ∧ U' ≤ x ^ 2 ∧ B' ≤ 2 * x ^ 2 ∧ (∀ l, a ^ l ≤ x → l + 1 < a) ∧
      ∀ l, a ^ l ≤ x → x < (2 * a) ^ (l + 1) → 2 ^ l ^ 2 ≤ x ^ D ∧ x ≤ 2 ^ (D * l ^ 2)) ∧
    ∀ x, X₀ ≤ x → ∃ (a U B : ℕ) (C : ℤ) (U' B' : ℕ), IsWindow x a U B C U' B' := by
  obtain ⟨c, K, k, hc, hK, hk, hstep, V, B, C, hVBC, hunb⟩ := exists_steps
  obtain ⟨D, L₀, hest⟩ := exists_estimates hc hK hk
  refine ⟨D, max ⌈Real.exp L₀⌉₊ (V 0) + 1, by omega, ?_, fun x hx => ?_⟩
  · rintro x a U B C U' B' hx ⟨hs, hUx, hxU', ha₁, ha₂⟩
    obtain ⟨hB, hB', n, hn, hn'⟩ := hstep hs
    have hx₀ : 0 < x := by omega
    have ha₀ : 0 < a := Nat.pos_of_ne_zero fun h => by
      subst h
      omega
    have hxR : (0 : ℝ) < x := Nat.cast_pos.2 hx₀
    have hUR : (0 : ℝ) < U := Nat.cast_pos.2 hs.1.1
    have hUR' : (0 : ℝ) < U' := Nat.cast_pos.2 hs.2.1.1
    have haR : (0 : ℝ) < a := Nat.cast_pos.2 ha₀
    have hL₀ : L₀ ≤ Real.log x := (Real.le_log_iff_exp_le hxR).2 <|
      (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    have h₁ : Real.log a ≤ Real.log U' - Real.log U := by
      rw [le_sub_iff_add_le, ← Real.log_mul haR.ne' hUR.ne']
      exact Real.log_le_log (by positivity) (by exact_mod_cast ha₁)
    have h₂ : Real.log U' - Real.log U ≤ Real.log a + Real.log 2 := by
      rw [sub_le_iff_le_add, ← Real.log_mul haR.ne' two_ne_zero,
        ← Real.log_mul (by positivity) hUR.ne']
      refine Real.log_le_log hUR' ?_
      have h : U' ≤ a * 2 * U := ha₂.le.trans (Nat.mul_le_mul_right U (by omega))
      exact_mod_cast h
    obtain ⟨h₃, h₄, h₅⟩ := hest n (Real.log U) (Real.log U') (Real.log x) (Real.log a) hn hn'
      (Real.log_le_log hUR (Nat.cast_le.2 hUx)) (Real.log_le_log hxR (Nat.cast_le.2 hxU'.le))
      hL₀ h₁ h₂
    rw [Real.exp_log haR] at h₃
    have h₆ : U' ≤ x ^ 2 := by
      have h : Real.log U' ≤ Real.log ((x : ℝ) ^ 2) := by
        rw [Real.log_pow]
        exact_mod_cast h₄
      exact_mod_cast (Real.log_le_log_iff hUR' (by positivity)).1 h
    have h₇ : ∀ l : ℕ, a ^ l ≤ x → (l : ℝ) * Real.log a ≤ Real.log x := fun l hl => by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hl)
    refine ⟨by omega, h₆, by omega, fun l hl => ?_, fun l hl hl' => ?_⟩
    · have h : (l : ℝ) + 2 < a := by linarith [(h₅ l (h₇ l hl)).1]
      have h' : l + 2 < a := by exact_mod_cast h
      omega
    · have h : Real.log x ≤ (l + 1) * (Real.log a + Real.log 2) := by
        have h' := Real.log_le_log hxR (by exact_mod_cast hl'.le : (x : ℝ) ≤ (2 * a) ^ (l + 1))
        rw [Real.log_pow, Real.log_mul two_ne_zero haR.ne'] at h'
        push_cast at h'
        linarith
      obtain ⟨h₈, h₉⟩ := (h₅ l (h₇ l hl)).2 h
      constructor
      · have h' : Real.log ((2 : ℝ) ^ l ^ 2) ≤ Real.log ((x : ℝ) ^ D) := by
          rw [Real.log_pow, Real.log_pow]
          exact_mod_cast h₈
        exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).1 h'
      · have h' : Real.log x ≤ Real.log ((2 : ℝ) ^ (D * l ^ 2)) := by
          rw [Real.log_pow]
          push_cast
          linarith
        exact_mod_cast (Real.log_le_log_iff hxR (by positivity)).1 h'
  · obtain ⟨i, hi, hi'⟩ : ∃ i, V i ≤ x ∧ x < V (i + 1) := by
      have h := hunb x
      obtain ⟨i, hi⟩ : ∃ i, Nat.find h = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h₀ => by
        have h' := Nat.find_spec h
        rw [h₀] at h'
        omega
      exact ⟨i, not_lt.1 (Nat.find_min h (by omega)), hi ▸ Nat.find_spec h⟩
    refine ⟨V (i + 1) / V i, V i, B i, C i, V (i + 1), B (i + 1), hVBC i, hi, hi',
      Nat.div_mul_le_self _ _, ?_⟩
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ (hVBC i).1.1

/-- The relation between `x` and `m`, with all witnesses. -/
def LogRel (X₀ x m : ℕ) (w : Fin 10 → ℕ) : Prop :=
  X₀ ≤ x ∧ IsWindow x (w 6) (w 0) (w 1) ((w 2 : ℤ) - w 3) (w 4) (w 5) ∧
    IsCount x m (w 6) (w 7) (w 8) (w 9)

/-- The relation `LogRel` is bounded Diophantine. -/
theorem bdioph_logRel (X₀ : ℕ) : BDioph {u : Fin 2 ⊕ Fin 10 → ℕ |
    LogRel X₀ ((u ∘ Sum.inl) 0) ((u ∘ Sum.inl) 1) (u ∘ Sum.inr)} := by
  have h₁ := bdioph_isStep.reindex (γ := Fin 2 ⊕ Fin 10) (Sum.inr ∘ ![0, 1, 2, 3, 4, 5])
  have h₂ := bdioph_isCount.reindex (γ := Fin 2 ⊕ Fin 10)
    ![.inl 0, .inl 1, .inr 6, .inr 7, .inr 8, .inr 9]
  have h₃ : BDioph {u : Fin 2 ⊕ Fin 10 → ℕ | X₀ ≤ u (.inl 0)} := by bdioph
  have h₄ : BDioph {u : Fin 2 ⊕ Fin 10 → ℕ | u (.inr 0) ≤ u (.inl 0) ∧ u (.inl 0) < u (.inr 4) ∧
      u (.inr 6) * u (.inr 0) ≤ u (.inr 4) ∧
      u (.inr 4) < (u (.inr 6) + 1) * u (.inr 0)} := by bdioph
  exact h₃.and ((h₁.and h₄).and h₂)

end Curve

/-- **A bounded Diophantine relation for the square root of the logarithm.** There is a bounded
Diophantine relation `R` such that for every sufficiently large `x` there is some `m` with `R x m`,
and `R x m` implies `2 ^ (m²) ≤ x ^ C` and `x ≤ 2 ^ (C m²)`. -/
theorem exists_sqrtLog : ∃ (R : ℕ → ℕ → Prop) (C X₀ : ℕ),
    BDioph {v : Fin 2 → ℕ | R (v 0) (v 1)} ∧
    (∀ x, X₀ ≤ x → ∃ m, R x m) ∧
    ∀ x m, R x m → 2 ^ m ^ 2 ≤ x ^ C ∧ x ≤ 2 ^ (C * m ^ 2) := by
  obtain ⟨D, X₀, hX₀, h₁, h₂⟩ := Curve.exists_window
  refine ⟨fun x m => ∃ w : Fin 10 → ℕ, Curve.LogRel X₀ x m w, D, X₀, ?_, fun x hx => ?_, ?_⟩
  · refine BDioph.exists (R := fun v w => Curve.LogRel X₀ (v 0) (v 1) w) (Curve.bdioph_logRel X₀)
      10 2 fun v w ⟨hx, hW, hc⟩ => ?_
    obtain ⟨hB, hU', hB', -, -⟩ := h₁ hx hW
    have hC := Curve.abs_le_of_isStep hW.1 hW.2.1 hB
    obtain ⟨ht, hj⟩ := hc.bounds
    have hs : w 7 ≤ v 0 := hc.2.1
    have hU : w 0 ≤ v 0 := hW.2.1
    have ha : w 6 ≤ v 0 ^ 2 :=
      (Nat.le_mul_of_pos_right _ hW.1.1.1).trans (hW.2.2.2.1.trans hU')
    have hx' : v 0 ≤ v 0 ^ 2 := Nat.le_self_pow two_ne_zero _
    have hb : 10 * v 0 ^ 2 ≤ polyBound 10 2 v :=
      Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by simp; omega) 2)
    obtain ⟨c, hc'⟩ : ∃ c : ℤ, (w 2 : ℤ) - w 3 = c := ⟨_, rfl⟩
    rw [hc'] at hC
    have hC' : |c| ≤ ((10 * v 0 ^ 2 : ℕ) : ℤ) := by exact_mod_cast hC
    obtain ⟨hC₁, hC₂⟩ := abs_le.1 hC'
    refine ⟨![w 0, w 1, c.toNat, (-c).toNat, w 4, w 5, w 6, w 7, w 8, w 9], fun j => ?_, hx, ?_,
      hc⟩
    · refine le_trans ?_ hb
      generalize v 0 ^ 2 = y at *
      fin_cases j
      · change w 0 ≤ _; omega
      · change w 1 ≤ _; omega
      · change c.toNat ≤ _; omega
      · change (-c).toNat ≤ _; omega
      · change w 4 ≤ _; omega
      · change w 5 ≤ _; omega
      · change w 6 ≤ _; omega
      · change w 7 ≤ _; omega
      · change w 8 ≤ _; omega
      · change w 9 ≤ _; omega
    · change Curve.IsWindow (v 0) (w 6) (w 0) (w 1) ((c.toNat : ℤ) - ((-c).toNat : ℤ)) (w 4) (w 5)
      rw [show (c.toNat : ℤ) - ((-c).toNat : ℤ) = c by omega, ← hc']
      exact hW
  · obtain ⟨a, U, B, C, U', B', hW⟩ := h₂ x hx
    obtain ⟨-, -, -, ha, -⟩ := h₁ hx hW
    have a1 : 1 < a := by simpa using ha 0 (by simp; omega)
    obtain ⟨m, s, t, j, hc⟩ := Curve.exists_isCount a1 (by omega) ha
    refine ⟨m, ![U, B, C.toNat, (-C).toNat, U', B', a, s, t, j], hx, ?_, hc⟩
    change Curve.IsWindow x a U B ((C.toNat : ℤ) - ((-C).toNat : ℤ)) U' B'
    rwa [show (C.toNat : ℤ) - ((-C).toNat : ℤ) = C by omega]
  · rintro x m ⟨w, hx, hW, hc⟩
    obtain ⟨-, -, -, h₃, h₄⟩ := h₁ hx hW
    obtain ⟨h₅, h₆⟩ := hc.pow_le h₃
    exact h₄ m h₅ h₆

end P0025
