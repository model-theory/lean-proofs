module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# P0092: thick sequences

All finite combinatorics in the construction of the model depends on a parameter `n : ℕ`. Let `𝒰` be
a nonprincipal ultrafilter on `ℕ`. We say that a statement holds for *almost all* `n` if the set of
these `n` belongs to `𝒰`. A sequence `d` of densities is *thick* if, for every `η > 0`, `d n` is at
least `n ^ (-η)` for almost all `n`.

The ultrafilter is a parameter of the whole construction. In Lean it is given by an instance of the
class `P0092.Index`.
-/

@[expose] public section

open Filter

namespace P0092

/-- A nonprincipal ultrafilter on `ℕ`. It is a parameter of the whole construction. -/
class Index where
  /-- The ultrafilter. -/
  ultrafilter : Ultrafilter ℕ
  le_atTop : (ultrafilter : Filter ℕ) ≤ atTop

set_option linter.concreteInstances false

variable [Index]

/-- The nonprincipal ultrafilter on `ℕ`. -/
abbrev 𝒰 : Ultrafilter ℕ := Index.ultrafilter

/-- The sequence `d` is *thick* if, for every `η > 0`, the number `d n` is at least `n ^ (-η)` for
almost all `n`. -/
def Thick (d : ℕ → ℝ) : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in 𝒰, (n : ℝ) ^ (-η) ≤ d n

variable {d d' : ℕ → ℝ}

/-- What holds for all large `n` holds for almost all `n`. -/
theorem eventually_of_atTop {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) : ∀ᶠ n in 𝒰, p n :=
  Index.le_atTop h

/-- Almost all `n` are at least `k`. -/
theorem eventually_ge (k : ℕ) : ∀ᶠ n in 𝒰, k ≤ n :=
  eventually_of_atTop (eventually_ge_atTop k)

theorem Thick.mono (hd : Thick d) (h : ∀ᶠ n in 𝒰, d n ≤ d' n) : Thick d' := fun η hη => by
  filter_upwards [hd η hη, h] with n h₁ h₂ using h₁.trans h₂

/-- If `a < b`, then `n ^ b` is larger than every constant multiple of `n ^ a`, for almost all
`n`. -/
theorem rpow_dominates {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in 𝒰, C * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have h : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ (b - a) :=
    ((tendsto_rpow_atTop (sub_pos.2 hab)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  filter_upwards [eventually_of_atTop h, eventually_ge 1] with n hn h1
  have hpos : (0 : ℝ) < n := by exact_mod_cast h1
  calc C * (n : ℝ) ^ a ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hpos.le a)
    _ = (n : ℝ) ^ b := by rw [← Real.rpow_add hpos, sub_add_cancel]

/-- Every constant is smaller than `n ^ η` for almost all `n`, if `η > 0`. -/
theorem const_le_rpow {η : ℝ} (hη : 0 < η) (C : ℝ) : ∀ᶠ n : ℕ in 𝒰, C ≤ (n : ℝ) ^ η := by
  simpa using rpow_dominates hη C

theorem Thick.mul (hd : Thick d) (hd' : Thick d') : Thick fun n => d n * d' n := fun η hη => by
  filter_upwards [hd (η / 2) (half_pos hη), hd' (η / 2) (half_pos hη), eventually_ge 1]
    with n h₁ h₂ h1
  have hpos : (0 : ℝ) < n := by exact_mod_cast h1
  calc (n : ℝ) ^ (-η) = (n : ℝ) ^ (-(η / 2)) * (n : ℝ) ^ (-(η / 2)) := by
        rw [← Real.rpow_add hpos]; ring_nf
    _ ≤ d n * d' n := mul_le_mul h₁ h₂ (Real.rpow_nonneg hpos.le _)
        ((Real.rpow_nonneg hpos.le _).trans h₁)

theorem thick_const {c : ℝ} (hc : 0 < c) : Thick fun _ => c := fun η hη => by
  filter_upwards [const_le_rpow hη c⁻¹, eventually_ge 1] with n hn h1
  have hpos : (0 : ℝ) < n := by exact_mod_cast h1
  rw [Real.rpow_neg hpos.le]
  exact inv_le_of_inv_le₀ hc hn

theorem Thick.const_mul (hd : Thick d) {c : ℝ} (hc : 0 < c) : Thick fun n => c * d n :=
  (thick_const hc).mul hd

theorem Thick.div_const (hd : Thick d) {c : ℝ} (hc : 0 < c) : Thick fun n => d n / c := by
  simpa only [div_eq_inv_mul] using hd.const_mul (inv_pos.2 hc)

theorem Thick.pow (hd : Thick d) (k : ℕ) : Thick fun n => d n ^ k := by
  induction k with
  | zero => simpa using thick_const one_pos
  | succ k ih => simpa only [pow_succ] using ih.mul hd

/-- A thick sequence is larger than every constant multiple of `n ^ (-η)`, for almost all `n`. -/
theorem Thick.eventually_gt (hd : Thick d) {η : ℝ} (hη : 0 < η) (C : ℝ) :
    ∀ᶠ n : ℕ in 𝒰, C * (n : ℝ) ^ (-η) < d n := by
  filter_upwards [hd (η / 2) (half_pos hη),
    rpow_dominates (show -η < -(η / 2) by linarith) (C + 1), eventually_ge 1] with n h₁ h₂ h1
  have hpos : (0 : ℝ) < n := by exact_mod_cast h1
  have := Real.rpow_pos_of_pos hpos (-η)
  linarith

/-- A thick sequence is positive for almost all `n`. -/
theorem Thick.eventually_pos (hd : Thick d) : ∀ᶠ n in 𝒰, 0 < d n := by
  simpa using hd.eventually_gt one_pos 0

theorem not_thick_iff : ¬ Thick d ↔ ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in 𝒰, d n < (n : ℝ) ^ (-η) := by
  simp only [Thick, not_forall, exists_prop, ← Ultrafilter.eventually_not, not_le]

/-- `log₂ n + 2` is smaller than `n ^ η` for almost all `n`, if `η > 0`. -/
theorem log_le {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in 𝒰, (Nat.log 2 n + 2 : ℝ) ≤ (n : ℝ) ^ η := by
  have h : ∀ᶠ n : ℕ in atTop, ‖Real.log n‖ ≤ (Real.log 2 / 2) * ‖(n : ℝ) ^ η‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop hη).def (half_pos (Real.log_pos one_lt_two)))
  filter_upwards [eventually_of_atTop h, const_le_rpow hη 4, eventually_ge 1] with n hn h4 h1
  have hpos : (0 : ℝ) < n := by exact_mod_cast h1
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have h₁ : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by exact_mod_cast Real.natLog_le_logb n 2
  have h₂ : Real.logb 2 n ≤ (n : ℝ) ^ η / 2 := by
    rw [Real.logb, div_le_iff₀ hlog]
    calc Real.log n ≤ ‖Real.log n‖ := Real.le_norm_self _
      _ ≤ _ := hn
      _ = (n : ℝ) ^ η / 2 * Real.log 2 := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]; ring
  linarith

theorem thick_log : Thick fun n => 1 / (Nat.log 2 n + 2 : ℝ) := fun η hη => by
  filter_upwards [log_le hη, eventually_ge 1] with n hn h1
  have hpos : (0 : ℝ) < n := by exact_mod_cast h1
  rw [Real.rpow_neg hpos.le, one_div]
  exact inv_anti₀ (by positivity) hn

/-- Finite choice: if, for almost all `n`, one of finitely many statements holds, then one of them
holds for almost all `n`. -/
theorem exists_of_eventually {ι : Type*} (s : Finset ι) {p : ι → ℕ → Prop}
    (h : ∀ᶠ n in 𝒰, ∃ i ∈ s, p i n) : ∃ i ∈ s, ∀ᶠ n in 𝒰, p i n :=
  (Ultrafilter.eventually_exists_mem_iff s.finite_toSet).1 h

end P0092
