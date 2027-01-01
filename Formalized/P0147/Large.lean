module

public import Formalized.P0147.Class
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The classes for large `d`

We apply the construction with `k = 2 ^ ν` rounds and count the patterns on `60 ν` tests. For large
`ν`, their number is less than `2 ^ (60 ν) - 1` (`P0147.eventually_added_lt`). So for `d ≥ 60 ν` the
class from `Formalized.P0147.Class` has VC-dimension `d`, and for a large number of letters every
proper scheme has to keep at least `2 ^ ν` points. With `ν = ⌊d / 60⌋`, this number is at least
`2 ^ (d / 100)` for large `d` (`P0147.eventually_exists_stages`).
-/

@[expose] public section

open Filter Topology

universe u v

namespace P0147

/-! ### The numbers -/

/-- A simpler bound for the number `added`. -/
theorem added_le {k ν : ℕ} (hk : 1 ≤ k) :
    added k (5 * ν) (60 * ν) ≤ 4 * (k * (60 * ν + 1) ^ 7) * 2 ^ (55 * ν) + 2 * 3456 ^ (5 * ν) := by
  unfold added
  rw [show 60 * ν - 5 * ν = 55 * ν by omega]
  gcongr
  generalize 60 * ν = n
  have h1 : n ≤ n + 1 := Nat.le_succ n
  have h2 : 1 ≤ n + 1 := Nat.succ_pos n
  calc n * (1 + n * k * (1 + n * (n + 1) ^ 4)) + n * n * (k * (n + 1))
      ≤ (n + 1) * (1 * 1 + (n + 1) * k * (1 + (n + 1) * (n + 1) ^ 4)) +
        (n + 1) * (n + 1) * (k * (n + 1)) := by rw [one_mul]; gcongr
    _ = (n + 1) * 1 + k * (n + 1) ^ 2 + k * (n + 1) ^ 7 + k * (n + 1) ^ 3 := by ring
    _ ≤ (n + 1) ^ 7 * k + k * (n + 1) ^ 7 + k * (n + 1) ^ 7 + k * (n + 1) ^ 7 := by
        have h3 : ∀ j ≤ 7, k * (n + 1) ^ j ≤ k * (n + 1) ^ 7 := fun j hj =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h2 hj)
        have h4 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num : 7 ≠ 0) (n + 1)) hk
        have h5 := h3 2 (by norm_num)
        have h6 := h3 3 (by norm_num)
        omega
    _ = 4 * (k * (n + 1) ^ 7) := by ring

/-- For large `ν`, the concepts after `2 ^ ν` rounds give much fewer than `2 ^ (60 ν)` patterns on
`60 ν` tests. -/
theorem eventually_added_lt : ∀ᶠ ν : ℕ in atTop,
    1 + 2 ^ ν * added (2 ^ ν) (5 * ν) (60 * ν) + 1 < 2 ^ (60 * ν) := by
  have h1 : Tendsto (fun ν : ℕ => (2 : ℝ) * (1 / 2 ^ 60) ^ ν +
      4 * 61 ^ 7 * ((ν : ℝ) ^ 7 * (1 / 8) ^ ν) + 2 * (2 * 3456 ^ 5 / 2 ^ 60) ^ ν) atTop
      (𝓝 (2 * 0 + 4 * 61 ^ 7 * 0 + 2 * 0)) := by
    refine ((Tendsto.const_mul _ ?_).add (Tendsto.const_mul _ ?_)).add (Tendsto.const_mul _ ?_)
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    · exact tendsto_pow_const_mul_const_pow_of_abs_lt_one 7 (by norm_num [abs_of_pos])
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have h2 := h1.eventually_lt_const (show 2 * 0 + 4 * 61 ^ 7 * 0 + 2 * 0 < (1 : ℝ) by norm_num)
  filter_upwards [h2, eventually_ge_atTop 1] with ν hν hν1
  have h3 : 1 + 2 ^ ν * added (2 ^ ν) (5 * ν) (60 * ν) + 1 ≤
      2 + 4 * (61 * ν) ^ 7 * 2 ^ (57 * ν) + 2 * (2 * 3456 ^ 5) ^ ν := by
    have h4 := added_le (ν := ν) (Nat.one_le_two_pow (n := ν))
    have h5 : (60 * ν + 1) ^ 7 ≤ (61 * ν) ^ 7 := Nat.pow_le_pow_left (by omega) 7
    calc 1 + 2 ^ ν * added (2 ^ ν) (5 * ν) (60 * ν) + 1
        ≤ 1 + 2 ^ ν * (4 * (2 ^ ν * (61 * ν) ^ 7) * 2 ^ (55 * ν) + 2 * 3456 ^ (5 * ν)) + 1 := by
          gcongr
          exact h4.trans (by gcongr)
      _ = 2 + 4 * (61 * ν) ^ 7 * 2 ^ (57 * ν) + 2 * (2 * 3456 ^ 5) ^ ν := by
          rw [mul_pow 2, ← pow_mul 3456, show 57 * ν = ν + ν + 55 * ν by ring, pow_add, pow_add]
          ring
  refine h3.trans_lt ?_
  have h6 : ((2 + 4 * (61 * ν) ^ 7 * 2 ^ (57 * ν) + 2 * (2 * 3456 ^ 5) ^ ν : ℕ) : ℝ) =
      2 ^ (60 * ν) * (2 * (1 / 2 ^ 60) ^ ν + 4 * 61 ^ 7 * ((ν : ℝ) ^ 7 * (1 / 8) ^ ν) +
        2 * (2 * 3456 ^ 5 / 2 ^ 60) ^ ν) := by
    have e1 : (2 : ℝ) ^ (60 * ν) * (1 / 2 ^ 60) ^ ν = 1 := by
      rw [pow_mul, ← mul_pow]; norm_num
    have e2 : (2 : ℝ) ^ (60 * ν) * (1 / 8) ^ ν = 2 ^ (57 * ν) := by
      rw [pow_mul, pow_mul, ← mul_pow]; norm_num
    have e3 : (2 : ℝ) ^ (60 * ν) * (2 * 3456 ^ 5 / 2 ^ 60) ^ ν = (2 * 3456 ^ 5) ^ ν := by
      rw [pow_mul, ← mul_pow]; norm_num
    push_cast
    linear_combination (-2) * e1 - 4 * 61 ^ 7 * (ν : ℝ) ^ 7 * e2 - 2 * e3
  have h7 : ((2 + 4 * (61 * ν) ^ 7 * 2 ^ (57 * ν) + 2 * (2 * 3456 ^ 5) ^ ν : ℕ) : ℝ) <
      ((2 ^ (60 * ν) : ℕ) : ℝ) := by
    rw [h6]
    push_cast
    calc _ < (2 : ℝ) ^ (60 * ν) * 1 := by gcongr
      _ = _ := mul_one _
  exact_mod_cast h7

/-! ### The classes for large `d` -/

/-- For every large `d` there is a number `k ≥ 2 ^ (d / 100)` such that the union of the stages
after `k` rounds, for any numbers of letters, with a cube of dimension `d` has VC-dimension `d`. If
one of the numbers of letters is large in comparison with the number of elements of `I`, then every
proper scheme with extra information in `I` has to keep at least `k` points. -/
theorem eventually_exists_stages : ∀ᶠ d : ℕ in atTop, ∃ k L : ℕ, (2 : ℝ) ^ ((1 / 100 : ℝ) * d) ≤ k ∧
    ∀ {ι : Type} (q : ι → ℕ), vcDim (unionClass.{u} (fun i => stage k (q i) k) d) = d ∧
      ∀ (i : ι) (I : Type v) [Finite I], L * Nat.card I < q i → ∀ (K : ℕ)
        (κ : Finset (Dom.{u} (fun i => stage k (q i) k) d × Bool) →
          List (Dom.{u} (fun i => stage k (q i) k) d × Bool) × I)
        (ρ : List (Dom.{u} (fun i => stage k (q i) k) d × Bool) → I →
          Dom.{u} (fun i => stage k (q i) k) d → Bool),
        (∀ B, (∀ p ∈ B, p.2 = false) →
          (∃! c, c ∈ unionClass (fun i => stage k (q i) k) d ∧ Agrees c B) →
            CompressesProperly (unionClass (fun i => stage k (q i) k) d) K κ ρ B) → k ≤ K := by
  obtain ⟨ν₀, hν₀⟩ := eventually_atTop.1 eventually_added_lt
  filter_upwards [eventually_ge_atTop (60 * (ν₀ + 2))] with d hd
  let ν := d / 60
  have hν1 : ν₀ + 2 ≤ ν := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  have hν2 : 60 * ν ≤ d := Nat.mul_div_le d 60
  have hν3 : d < 60 * ν + 60 := by omega
  have hk : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
  refine ⟨2 ^ ν, Nat.card {l : List (Fin (slots (2 ^ ν))) // l.length < 2 ^ ν} * 2 ^ 2 ^ ν, ?_,
    fun {ι} q => ⟨?_, fun i I _ hI K κ ρ h => ?_⟩⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 : (d : ℝ) < 60 * ν + 60 := by exact_mod_cast hν3
    have h2 : (2 : ℝ) ≤ ν := by exact_mod_cast (by omega : 2 ≤ ν)
    linarith
  · refine vcDim_unionClass hν2 hk (hν₀ ν (by omega)) fun i => ?_
    have h1 := fewPatterns_stage (ι := Fin (60 * ν)) (2 ^ ν) (q i) (μ := 5 * ν) (by omega)
      (by rw [Fintype.card_fin]; ring) (2 ^ ν)
    rwa [Fintype.card_fin] at h1
  · have h1 : Nonempty (stage (2 ^ ν) (q i) (2 ^ ν)).T := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ ν ≠ 0)
      have := nonempty_stage_T (2 ^ ν) (q i) j
      rwa [← Nat.succ_eq_add_one, ← hj] at this
    have h2 : Nonempty (stage (2 ^ ν) (q i) (2 ^ ν)).Ω := nonempty_stage_Ω (by omega) _
    refine le_of_compressesProperly (i := i) (exact_stage _ _ _) (guess_stage _ _ _ le_rfl)
      (card_stage_T _ _ _) ?_ h
    rw [Nat.card_prod]
    calc _ = _ := by ring
      _ < _ := hI

end P0147
