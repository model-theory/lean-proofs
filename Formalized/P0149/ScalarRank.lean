module

public import Formalized.P0149.Constraints
public import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Finding bilinear maps whose scalar components all have high rank

Test injectivity on a fixed r-dimensional subspace. The subspace and the output are
fixed before the dimension of the ambient space tends to infinity.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Type*} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup Y] [Module (ZMod p) Y] [Finite X] [Finite Y]

theorem freq_radical {x : X} (hx : x ≠ 0) {a : Y →ₗ[ZMod p] ZMod p} (ha : a ≠ 0) :
    freq (fun B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y => component (polar B) a x = 0) ≤
      ((p : ℝ) ^ (finrank (ZMod p) X - 1))⁻¹ := by
  let v : Fin 1 → X := fun _ => x
  let L : (Fin 1 → Y) →ₗ[ZMod p] ZMod p := a.comp (LinearMap.proj 0)
  have hv : LinearIndependent (ZMod p) v := LinearIndependent.of_subsingleton 0 hx
  have hL : Surjective L := by
    intro y
    obtain ⟨u, hu⟩ := LinearMap.surjective_iff_ne_zero.mpr ha y
    exact ⟨fun _ => u, hu⟩
  have h := freq_constraints hv hL
  rw [finrank_self, Nat.mul_one] at h
  refine (freq_mono ?_).trans h
  intro B hB
  apply LinearMap.ext
  intro z
  change a (polar B z x) = 0
  rw [polar_comm]
  exact DFunLike.congr_fun hB z

omit [Finite Y] in
theorem radical_of_low_rank {r : ℕ} (j : V p r →ₗ[ZMod p] X)
    (M : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (h : ¬ HighRank M r) :
    ∃ a : Y →ₗ[ZMod p] ZMod p, ∃ u : V p r,
      a ≠ 0 ∧ u ≠ 0 ∧ component M a (j u) = 0 := by
  unfold HighRank at h
  push Not at h
  obtain ⟨a, ha, hr⟩ := h
  let T := (component M a).comp j
  have hn : ¬ Injective T := by
    intro hi
    have hle := Submodule.finrank_mono (range_comp_le_range j (component M a))
    rw [finrank_range_of_inj hi, dim_V] at hle
    exact hr.not_ge hle
  by_contra! hf
  apply hn
  rw [← ker_eq_bot, eq_bot_iff]
  intro u hu
  exact show u = 0 from by_contra fun hn => hf a u ha hn hu

theorem freq_low_rank (p : ℕ) [Fact p.Prime] (X Y : Type*) [AddCommGroup X] [Module (ZMod p) X]
    [AddCommGroup Y] [Module (ZMod p) Y] [Finite X] [Finite Y] {r : ℕ}
    (hr : r ≤ finrank (ZMod p) X) :
    freq (fun B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y => ¬ HighRank (polar B) r) ≤
      (p : ℝ) ^ finrank (ZMod p) Y * ((p : ℝ) ^ r *
        ((p : ℝ) ^ (finrank (ZMod p) X - 1))⁻¹) := by
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp ((dim_V p r).le.trans hr)
  let P (B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (a : Y →ₗ[ZMod p] ZMod p) (u : V p r) :=
    a ≠ 0 ∧ u ≠ 0 ∧ component (polar B) a (j u) = 0
  have h (a : Y →ₗ[ZMod p] ZMod p) (u : V p r) :
      freq (fun B => P B a u) ≤ ((p : ℝ) ^ (finrank (ZMod p) X - 1))⁻¹ := by
    by_cases h : a ≠ 0 ∧ u ≠ 0
    · have hju : j u ≠ 0 := fun he => h.2 (hj (he.trans (map_zero j).symm))
      exact (freq_mono fun _ hB => hB.2.2).trans (freq_radical hju h.1)
    rw [freq_zero (fun _ hB => h ⟨hB.1, hB.2.1⟩)]
    positivity
  have hall := freq_exists_le (fun B a => ∃ u, P B a u) fun a =>
    freq_exists_le (fun B u => P B a u) (h a)
  rw [cardDual, cardVec_real p Y, card_V, Nat.cast_pow] at hall
  exact (freq_mono fun B hB => radical_of_low_rank j (polar B) hB).trans hall

end

end P0149
