module

public import Formalized.P0025.Curve

/-!
# P0025: the index of a solution of a Pell equation, and the real estimates

* `P0025.Curve.IsIndex x m a s t j`: the numbers `s`, `t` are the solution of the Pell equation
  `s² - (a² - 1) t² = 1` such that `s ≤ x`, but the next solution is larger than `x`, and `m` is the
  index of this solution. In contrast to `P0025.Curve.IsCount`, the index `m` is determined by `x`
  and `a`.
* `P0025.Curve.exists_sqrt_estimate`: the real inequalities from which it follows that the index is
  `γ √(log x)`, up to a bounded error.
-/

@[expose] public section

namespace P0025

namespace Curve

open Pell

/-- The numbers `s`, `t` are the last solution of the Pell equation `s² - (a² - 1) t² = 1` with
`s ≤ x`, and `m` is the remainder of `t` modulo `a - 1`. -/
def IsIndex (x m a s t j : ℕ) : Prop :=
  s * s + t * t = a * a * (t * t) + 1 ∧ s ≤ x ∧ x + t < a * s + a * a * t ∧ t + j = a * j + m ∧
    m + 1 < a

/-- The first component of the next solution. -/
theorem xn_succ_add {a : ℕ} (a1 : 1 < a) (l : ℕ) :
    xn a1 (l + 1) + yn a1 l = a * xn a1 l + a * a * yn a1 l := by
  have h : xn a1 (l + 1) = xn a1 l * a + (a * a - 1) * yn a1 l := xn_succ a1 l
  obtain ⟨d, hd⟩ : ∃ d, a * a = d + 1 := ⟨a * a - 1,
    (Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))).symm⟩
  rw [h, hd, Nat.add_sub_cancel]
  ring

theorem IsIndex.isCount {x m a s t j : ℕ} (h : IsIndex x m a s t j) : IsCount x m a s t j := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have a1 : 1 < a := by omega
  obtain ⟨l, rfl, rfl⟩ : ∃ l, s = xn a1 l ∧ t = yn a1 l := eq_pell a1 ((pell_iff a1).1 h₁)
  refine ⟨h₁, h₂, ?_, h₄, h₅⟩
  have h₆ := xn_succ_add a1 l
  have h₇ := xn_succ_le a1 l
  omega

/-- If every `l` with `a ^ l ≤ x` is less than `a - 1`, then `m` is the index `l` with
`xₗ ≤ x < xₗ₊₁`, where `x₀, x₁, …` are the first components of the solutions. -/
theorem IsIndex.xn_le {x m a s t j : ℕ} (h : IsIndex x m a s t j) (a1 : 1 < a)
    (hx : ∀ l, a ^ l ≤ x → l + 1 < a) : xn a1 m ≤ x ∧ x < xn a1 (m + 1) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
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
  have h₆ := xn_succ_add a1 l
  exact ⟨h₂, by omega⟩

/-- The index is determined by `x` and `a`. -/
theorem IsIndex.unique {x a m s t j m' s' t' j' : ℕ} (h : IsIndex x m a s t j)
    (h' : IsIndex x m' a s' t' j') (hx : ∀ l, a ^ l ≤ x → l + 1 < a) : m = m' := by
  have a1 : 1 < a := by have := h.2.2.2.2; omega
  obtain ⟨h₁, h₂⟩ := h.xn_le a1 hx
  obtain ⟨h₁', h₂'⟩ := h'.xn_le a1 hx
  have h₃ : m < m' + 1 := (strictMono_x a1).lt_iff_lt.1 (h₁.trans_lt h₂')
  have h₄ : m' < m + 1 := (strictMono_x a1).lt_iff_lt.1 (h₁'.trans_lt h₂)
  omega

/-- There is an index. -/
theorem exists_isIndex {x a : ℕ} (a1 : 1 < a) (hx₀ : 0 < x) (hx : ∀ l, a ^ l ≤ x → l + 1 < a) :
    ∃ m s t j, IsIndex x m a s t j := by
  have hex : ∃ n, x < xn a1 n := ⟨x, n_lt_xn a1 x⟩
  obtain ⟨l, hl⟩ : ∃ l, Nat.find hex = l + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have h' := Nat.find_spec hex
    rw [h, xn_zero] at h'
    omega
  have h₁ : x < xn a1 (l + 1) := hl ▸ Nat.find_spec hex
  have h₂ : xn a1 l ≤ x := not_lt.1 (Nat.find_min hex (by omega))
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' (yn_ge_n a1 l)).1 (yn_modEq_a_sub_one a1 l).symm
  have h₅ := xn_succ_add a1 l
  refine ⟨l, xn a1 l, yn a1 l, j, (pell_iff a1).2 (pell_eq a1 l), h₂, by omega, ?_,
    hx l ((xn_ge_a_pow a1 l).trans h₂)⟩
  have h₃ := yn_ge_n a1 l
  have h₄ : a * j = (a - 1) * j + j := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel a1.le]
  omega

/-- The relation `IsIndex` is bounded Diophantine. -/
theorem bdioph_isIndex : BDioph {v : Fin 6 → ℕ | IsIndex (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)} := by
  unfold IsIndex
  bdioph

/-- If `L` is equal to `c N²`, up to an error that is linear in `N`, then `√L` is equal to `√c N`,
up to a bounded error. -/
theorem abs_sqrt_sub_le {c K κ N L : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hκ : 0 < κ) (hN : 0 < N)
    (hL₁ : c * N ^ 2 - K ≤ L) (hL₂ : L ≤ c * (N + κ) ^ 2 + K) :
    |√L - √c * N| ≤ √c * κ + (K + 1) := by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hs2 : √c ^ 2 = c := Real.sq_sqrt hc.le
  set s := √c
  have hsκ : 0 < s * κ := mul_pos hs hκ
  have hsN' : 0 < s * N := mul_pos hs hN
  have hsN : c * N ^ 2 = (s * N) ^ 2 := by rw [mul_pow, hs2]
  have hr₁ : √L ≤ s * N + (s * κ + (K + 1)) := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, hL₂.trans ?_⟩
    have h₁ : (s * N + (s * κ + (K + 1))) ^ 2 = c * (N + κ) ^ 2 +
        (K + 1) ^ 2 + 2 * (s * N + s * κ) * (K + 1) := by
      rw [← hs2]; ring
    have h₂ : 0 ≤ 2 * (s * N + s * κ) * (K + 1) := by positivity
    have h₃ : K ≤ (K + 1) ^ 2 := by nlinarith
    linarith
  have hr₂ : s * N - (K + 1) ≤ √L := by
    rcases le_total (s * N) (K + 1) with h | h
    · exact (by linarith : s * N - (K + 1) ≤ 0).trans (Real.sqrt_nonneg _)
    · refine Real.le_sqrt_of_sq_le (le_trans ?_ hL₁)
      rw [hsN]
      nlinarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- If `l α ≤ L ≤ (l + 1) β`, where `L` is equal to `c N²`, up to an error that is linear in `N`,
and `α` and `β` are equal to `2 c k N`, up to a bounded error, then `l` is equal to `N / (2 k)`, up
to a bounded error. -/
theorem abs_index_sub_le {c K C₂ C₃ C₄ C₅ κ N L α β l : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 2 * c * κ * C₄ = C₂ / (2 * κ) + 2 * c * κ + 1)
    (hC₅ : 2 * c * κ * C₅ = C₃ / (2 * κ) + 1) (hN : c * κ ^ 2 + K + C₂ * C₄ + 1 ≤ N)
    (hN' : C₂ ≤ 2 * c * κ * N) (hl : 0 ≤ l) (hα : 2 * c * κ * N - C₂ ≤ α)
    (hβ : β ≤ 2 * c * κ * N + C₃) (hL₁ : c * N ^ 2 - K ≤ L)
    (hL₂ : L ≤ c * N ^ 2 + 2 * c * κ * N + c * κ ^ 2 + K) (hl₁ : l * α ≤ L)
    (hl₂ : L ≤ (l + 1) * β) : |l - N / (2 * κ)| ≤ C₄ + C₅ + 1 := by
  have hck : 0 < 2 * c * κ := by positivity
  have hC₄0 : 0 < C₄ := by
    refine (mul_pos_iff_of_pos_left hck).1 ?_
    rw [hC₄]
    positivity
  have hC₅0 : 0 < C₅ := by
    refine (mul_pos_iff_of_pos_left hck).1 ?_
    rw [hC₅]
    positivity
  have h₀ : 0 < c * κ ^ 2 := by positivity
  have h₀' : 0 < C₂ * C₄ := by positivity
  have h₀'' : 0 < C₃ * C₅ := by positivity
  have hN0 : 0 < N := by linarith
  have hP : 2 * c * κ * N * (N / (2 * κ)) = c * N ^ 2 := by field_simp
  have hP₂ : C₂ * (N / (2 * κ)) = C₂ / (2 * κ) * N := by ring
  have hP₃ : C₃ * (N / (2 * κ)) = C₃ / (2 * κ) * N := by ring
  have hP0 : 0 < N / (2 * κ) := by positivity
  generalize N / (2 * κ) = P at *
  have h₁ : l ≤ P + C₄ := by
    by_contra! h
    have h₂ : (P + C₄) * (2 * c * κ * N - C₂) ≤ l * α :=
      mul_le_mul h.le hα (by linarith) hl
    have h₃ : (P + C₄) * (2 * c * κ * N - C₂) = 2 * c * κ * N * P + (2 * c * κ * C₄) * N -
        C₂ * P - C₂ * C₄ := by ring
    have h₄ : (C₂ / (2 * κ) + 2 * c * κ + 1) * N = C₂ / (2 * κ) * N + 2 * c * κ * N + N := by
      ring
    rw [hC₄, hP, hP₂, h₄] at h₃
    linarith
  have h₂ : P - C₅ ≤ l + 1 := by
    by_contra! h
    have h₃ : (l + 1) * β ≤ (P - C₅) * (2 * c * κ * N + C₃) :=
      (mul_le_mul_of_nonneg_left hβ (by linarith)).trans
        (mul_le_mul_of_nonneg_right h.le (by linarith))
    have h₄ : (P - C₅) * (2 * c * κ * N + C₃) = 2 * c * κ * N * P + C₃ * P -
        (2 * c * κ * C₅) * N - C₃ * C₅ := by ring
    have h₅ : (C₃ / (2 * κ) + 1) * N = C₃ / (2 * κ) * N + N := by ring
    rw [hC₅, hP, hP₃, h₅] at h₄
    linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The real estimates.** Let `u` and `u'` be equal to `c N²` and `c (N + k)²`, up to an error of
at most `K`, let `u ≤ L ≤ u'`, and let `α` be equal to `u' - u`, up to an error of at most `log 2`.
If `l α ≤ L ≤ (l + 1) (α + log 2)`, then `l` is equal to `√L / (2 k √c)`, up to a bounded error. -/
theorem exists_sqrt_estimate {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) {k : ℕ} (hk : 0 < k) :
    ∃ C N₀ : ℝ, ∀ N u u' L α l : ℝ, N₀ ≤ N → |u - c * N ^ 2| ≤ K → |u' - c * (N + k) ^ 2| ≤ K →
      u ≤ L → L ≤ u' → 0 ≤ l → α ≤ u' - u → u' - u ≤ α + Real.log 2 → l * α ≤ L →
      L ≤ (l + 1) * (α + Real.log 2) → |l - 1 / (2 * k * √c) * √L| ≤ C := by
  have hb0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  generalize Real.log 2 = b at *
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  generalize (k : ℝ) = κ at *
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hck : 0 < 2 * c * κ := by positivity
  have h₀ : 0 < c * κ ^ 2 := by positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 2 * K + b := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = c * κ ^ 2 + 2 * K + b := ⟨_, rfl⟩
  obtain ⟨C₄, hC₄⟩ : ∃ C₄ : ℝ, 2 * c * κ * C₄ = C₂ / (2 * κ) + 2 * c * κ + 1 :=
    ⟨(C₂ / (2 * κ) + 2 * c * κ + 1) / (2 * c * κ), by field_simp⟩
  obtain ⟨C₅, hC₅⟩ : ∃ C₅ : ℝ, 2 * c * κ * C₅ = C₃ / (2 * κ) + 1 :=
    ⟨(C₃ / (2 * κ) + 1) / (2 * c * κ), by field_simp⟩
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  have hC₃0 : 0 < C₃ := by rw [hC₃]; positivity
  refine ⟨C₄ + C₅ + 1 + (√c * κ + (K + 1)) / (2 * κ * √c),
    max (c * κ ^ 2 + K + C₂ * C₄ + 1) (max 1 (C₂ / (2 * c * κ))), ?_⟩
  intro N u u' L α l hN hu hu' huL hLu' hl hα hα' hl₁ hl₂
  obtain ⟨hN₁, hN₂, hN₃⟩ : c * κ ^ 2 + K + C₂ * C₄ + 1 ≤ N ∧ 1 ≤ N ∧ C₂ / (2 * c * κ) ≤ N := by
    simpa only [max_le_iff] using hN
  rw [div_le_iff₀' hck] at hN₃
  obtain ⟨hu₁, hu₂⟩ := abs_le.1 hu
  obtain ⟨hu₁', hu₂'⟩ := abs_le.1 hu'
  have h₁ : c * (N + κ) ^ 2 = c * N ^ 2 + 2 * c * κ * N + c * κ ^ 2 := by ring
  have hL₁ : c * N ^ 2 - K ≤ L := by linarith
  have h₂ := abs_sqrt_sub_le hc hK hk0 (by linarith : 0 < N) hL₁ (by linarith)
  have h₃ := abs_index_sub_le hc hK hk0 hC₂0 hC₃0 hC₄ hC₅ hN₁ hN₃ hl (by linarith : _ ≤ α)
    (by linarith : α + b ≤ _) hL₁ (by linarith) hl₁ hl₂
  have h₄ : |N / (2 * κ) - 1 / (2 * κ * √c) * √L| ≤ (√c * κ + (K + 1)) / (2 * κ * √c) := by
    have h₅ : N / (2 * κ) - 1 / (2 * κ * √c) * √L = (√c * N - √L) / (2 * κ * √c) := by
      field_simp
    rw [h₅, abs_div, abs_of_pos (by positivity : 0 < 2 * κ * √c), abs_sub_comm]
    exact div_le_div_of_nonneg_right h₂ (by positivity)
  exact (abs_sub_le _ (N / (2 * κ)) _).trans (add_le_add h₃ h₄)

end Curve

end P0025
