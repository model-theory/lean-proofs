module

public import Formalized.P0149.Collisions

/-!
# High rank implies few bad increments

Call an increment bad if the polar map in that direction is not onto. Then some
nonzero functional annihilates its image. We use rank to count these increments,
including when we are restricted to a subspace.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Type*} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup Y] [Module (ZMod p) Y]

/-- A scalar component of a vector-valued bilinear map. -/
def component (M : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (a : Y →ₗ[ZMod p] ZMod p) :
    X →ₗ[ZMod p] X →ₗ[ZMod p] ZMod p where
  toFun x := a.comp (M x)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

/-- Restrict both arguments. -/
def cut (M : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (H : Submodule (ZMod p) X) :
    H →ₗ[ZMod p] H →ₗ[ZMod p] Y where
  toFun x := (M x).comp H.subtype
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

/-- All nonzero scalar components have rank at least r. -/
def HighRank (M : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (r : ℕ) : Prop :=
  ∀ a : Y →ₗ[ZMod p] ZMod p, a ≠ 0 → r ≤ finrank (ZMod p) (component M a).range

variable [Finite X] [Finite Y] {M : X →ₗ[ZMod p] X →ₗ[ZMod p] Y} {r : ℕ}

omit [Finite Y] in
theorem HighRank.cut (hr : HighRank M r) (H : Submodule (ZMod p) X) {s : ℕ}
    (hs : s + 2 * finrank (ZMod p) (X ⧸ H) ≤ r) : HighRank (P0149.cut M H) s := by
  intro a ha
  have h := rank_bilinear_restrict (component M a) H
  exact Nat.add_le_add_iff_right.mp ((hs.trans (hr a ha)).trans h)

omit [Finite X] [Finite Y] in
theorem witness_failure {F : X →ₗ[ZMod p] Y} (h : ¬ Surjective F) :
    ∃ a : Y →ₗ[ZMod p] ZMod p, a ≠ 0 ∧ a.comp F = 0 := by
  obtain ⟨a, ha, hker⟩ := F.range.exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr (mt range_eq_top.mp h))
  exact ⟨a, ha, LinearMap.ext fun x => hker (mem_range_self F x)⟩

theorem HighRank.bad (hr : HighRank M r) :
    freq (fun k => ¬ Surjective (M k)) ≤ (Nat.card Y : ℝ) * ((p : ℝ) ^ r)⁻¹ := by
  let P (k : X) (a : Y →ₗ[ZMod p] ZMod p) := a ≠ 0 ∧ component M a k = 0
  have h (a : Y →ₗ[ZMod p] ZMod p) :
      freq (fun k => P k a) ≤ ((p : ℝ) ^ r)⁻¹ := by
    by_cases ha : a = 0
    · rw [freq_zero (fun _ hk => hk.1 ha)]
      positivity
    exact (freq_mono fun _ hk => hk.2).trans (freq_linear_le (component M a) 0 (hr a ha))
  have h' := freq_exists_le P h
  rw [cardDual] at h'
  exact (freq_mono fun _ hk => witness_failure hk).trans h'

theorem small_error {m r : ℕ} (h : 3 * m + 6 ≤ r) (p : ℕ) [Fact p.Prime] :
    (p : ℝ) ^ m * ((p : ℝ) ^ r)⁻¹ ≤ (((p : ℝ) ^ m)⁻¹ / 8) ^ 2 := by
  have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpos : 0 < (p : ℝ) := by linarith
  have hn : (64 : ℝ) ≤ (p : ℝ) ^ 6 := by
    calc
      (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ _ := by gcongr
  have he : 64 * ((p : ℝ) ^ m) ^ 3 ≤ (p : ℝ) ^ r := by
    rw [← pow_mul, Nat.mul_comm, mul_comm]
    have hv := pow_le_pow_right₀ (show 1 ≤ (p : ℝ) by linarith) h
    rw [pow_add] at hv
    exact le_trans (by gcongr) hv
  field_simp
  linarith

theorem HighRank.small_bad (hr : HighRank M r) (h : 3 * finrank (ZMod p) Y + 6 ≤ r) :
    freq (fun k => ¬ Surjective (M k)) ≤ ((Nat.card Y : ℝ)⁻¹ / 8) ^ 2 := by
  refine hr.bad.trans ?_
  rw [cardVec_real p]
  exact small_error h p

end

end P0149
