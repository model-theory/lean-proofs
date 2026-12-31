module

public import Formalized.Common.Rounded.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Labels: rounded probabilities

The structures of this construction contain rounded values of probabilities. This file defines the
labels that stand for these values, and it fixes the constants.

* `P0091.Label k`, `P0091.val`: the labels of precision `k` stand for the numbers
  `0, rad k, 2 * rad k, …, 1`, where `rad k = 1 / 2 ^ (k + 5)` is the constant from
  `Formalized.Common.Rounded.Basic`.
* `P0091.exists_label`: every number between `0` and `1` can be rounded with an error of at most
  `rad k / 2`.
* `P0091.gap N` and `P0091.fine N`: the amount of room that is left at the stage `N`, and the
  precision that is necessary at this stage. Besides positivity and monotonicity (`P0091.gap_pos`,
  `P0091.gap_antitone`, `P0091.fine_monotone`, `P0091.le_fine`), only `P0091.gap_succ`,
  `P0091.gap_le` and `P0091.pow_mul_rad_fine_le` are used about them.
-/

@[expose] public noncomputable section

namespace P0091

open Rounded

/-- The labels of precision `k`. The label `c` stands for the number `c * rad k`. -/
abbrev Label (k : ℕ) := Fin (2 ^ (k + 5) + 1)

/-- The number between `0` and `1` for which a label stands. -/
def val {k : ℕ} (c : Label k) : ℝ := c * rad k

theorem two_pow_mul_rad (k : ℕ) : 2 ^ (k + 5) * rad k = 1 := by
  rw [rad, ← mul_pow]
  norm_num

@[simp] theorem val_zero (k : ℕ) : val (0 : Label k) = 0 := by
  simp [val]

@[simp] theorem val_last (k : ℕ) : val (Fin.last _ : Label k) = 1 := by
  simp [val, two_pow_mul_rad]

/-- Every number between `0` and `1` can be rounded. -/
theorem exists_label (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c : Label k, |x - val c| ≤ rad k / 2 := by
  have hr := rad_pos k
  have h₀ : 0 ≤ x / rad k := div_nonneg hx.1 hr.le
  have h₁ : x / rad k ≤ 2 ^ (k + 5) := by
    rw [div_le_iff₀ hr, two_pow_mul_rad]
    exact hx.2
  have h₂ := Nat.floor_le (show 0 ≤ x / rad k + 1 / 2 by linarith)
  have h₃ := Nat.lt_floor_add_one (x / rad k + 1 / 2)
  have h₄ : ⌊x / rad k + 1 / 2⌋₊ < 2 ^ (k + 5) + 1 := by
    have : (⌊x / rad k + 1 / 2⌋₊ : ℝ) < (2 ^ (k + 5) + 1 : ℕ) := by
      push_cast
      linarith
    exact_mod_cast this
  refine ⟨⟨⌊x / rad k + 1 / 2⌋₊, h₄⟩, ?_⟩
  have h₅ : x = x / rad k * rad k := by field_simp
  change |x - ⌊x / rad k + 1 / 2⌋₊ * rad k| ≤ _
  rw [abs_le]
  constructor <;> nlinarith

/-! ### The constants -/

/-- The room that is required at the stage `N`: some random order realizes the labels of the stars
with a given source with errors that are smaller than the allowed ones by at least `gap N`, for all
indices and precisions up to `N`. -/
def gap (N : ℕ) : ℝ := (1 / 2) ^ ((N + 1) * (N + 9))

/-- The precision with which labels have to be known at the stage `N`. -/
def fine (N : ℕ) : ℕ := (N + 1) * (2 * N + 10)

theorem gap_pos (N : ℕ) : 0 < gap N := by
  unfold gap; positivity

theorem gap_antitone : Antitone gap := fun m n h =>
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by gcongr)

theorem fine_monotone : Monotone fine := fun m n h => by
  unfold fine; gcongr

theorem le_fine (N : ℕ) : N ≤ fine N := by
  unfold fine; nlinarith

/-- The room at the next stage is smaller by the factor `rad (2 * N + 3) / 8`. -/
theorem gap_succ (N : ℕ) : gap (N + 1) = rad (2 * (N + 1) + 1) * gap N / 8 := by
  unfold gap rad
  rw [show (N + 1 + 1) * (N + 1 + 9) = (2 * (N + 1) + 1 + 5) + (N + 1) * (N + 9) + 3 by ring,
    pow_add, pow_add]
  ring

theorem gap_le (N : ℕ) : gap N ≤ rad (2 * N + 1) / 8 := by
  have h : rad (2 * N + 1) / 8 = (1 / 2) ^ (2 * N + 9) := by
    unfold rad
    rw [show 2 * N + 9 = 2 * N + 1 + 5 + 3 by ring, pow_add _ (2 * N + 1 + 5)]
    norm_num
    ring
  rw [h, gap]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)

/-- Finitely many tuples: the errors at the precision `fine N` stay small, even if they are
multiplied by the number of all relations on a set with `N + 1` elements. -/
theorem pow_mul_rad_fine_le {n N : ℕ} (h : n ≤ N + 1) :
    2 ^ (n * n) * (4 * rad (fine N)) ≤ gap N / 2 := by
  have h₁ : (2 : ℝ) ^ (n * n) ≤ 2 ^ ((N + 1) * (N + 1)) :=
    pow_le_pow_right₀ (by norm_num) (by gcongr)
  have h₂ : (2 : ℝ) ^ ((N + 1) * (N + 1)) * (4 * rad (fine N)) = gap N / 8 := by
    unfold rad fine gap
    rw [show (N + 1) * (2 * N + 10) + 5 = (N + 1) * (N + 1) + ((N + 1) * (N + 9) + 5) by ring,
      pow_add _ ((N + 1) * (N + 1)), pow_add _ _ 5]
    have h : (2 : ℝ) ^ ((N + 1) * (N + 1)) * (1 / 2) ^ ((N + 1) * (N + 1)) = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination (4 * (1 / 2 : ℝ) ^ ((N + 1) * (N + 9)) * (1 / 2) ^ 5) * h
  have h₃ := gap_pos N
  have h₄ := rad_pos (fine N)
  calc _ ≤ (2 : ℝ) ^ ((N + 1) * (N + 1)) * (4 * rad (fine N)) :=
        mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = gap N / 8 := h₂
    _ ≤ _ := by linarith

end P0091
