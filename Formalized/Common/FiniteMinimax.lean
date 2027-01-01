module

public import Mathlib.Topology.Sion
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Tactic

/-!
# The minimax theorem for finite games

Let `c s t` be the cost for the first player if the first player chooses `s` and the second player
chooses `t`, where `s` and `t` range over finite sets. Suppose that against every mixed strategy
`β` of the second player some choice `s` has expected cost at most `v`. Then the first player has
a mixed strategy `π` whose expected cost is at most `v` against every choice `t`
(`FiniteMinimax.exists_mixed_strategy`). This is the minimax theorem of von Neumann. It is derived
from the minimax theorem of Sion in Mathlib.

* `FiniteMinimax.simplex S`: the set of the probability distributions on `S`.
-/

@[expose] public section

open Finset

namespace FiniteMinimax

variable {S T : Type*} [Fintype S] [Fintype T]

/-- The set of the probability distributions on the finite set `S`. -/
def simplex (S : Type*) [Fintype S] : Set (S → ℝ) := {π | (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1}

theorem convex_simplex : Convex ℝ (simplex S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun s => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 s)) (mul_nonneg hb (hy.1 s))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2, hy.2,
      mul_one, hab]

theorem isCompact_simplex : IsCompact (simplex S) := by
  have h : simplex S = (Set.pi Set.univ fun _ => Set.Icc 0 1) ∩ {π | ∑ s, π s = 1} := by
    ext π
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨fun s _ => ⟨h0 s, h1 ▸ single_le_sum (fun s _ => h0 s) (mem_univ s)⟩, h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨fun s => (h0 s (Set.mem_univ s)).1, h1⟩
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun s _ => continuous_apply s) continuous_const)

theorem single_mem_simplex [DecidableEq S] (s : S) : Pi.single s (1 : ℝ) ∈ simplex S :=
  ⟨fun s' => by by_cases h : s' = s <;> simp [h], by simp⟩

/-- **The minimax theorem for finite games.** -/
theorem exists_mixed_strategy [Nonempty S] [Nonempty T] (c : S → T → ℝ) (v : ℝ)
    (h : ∀ β ∈ simplex T, ∃ s, ∑ t, β t * c s t ≤ v) :
    ∃ π ∈ simplex S, ∀ t, ∑ s, π s * c s t ≤ v := by
  classical
  let f : (S → ℝ) → (T → ℝ) → ℝ := fun x y => ∑ s, ∑ t, x s * (y t * c s t)
  have hcont1 : ∀ y, Continuous fun x => f x y := fun y =>
    continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
      (continuous_apply s).mul continuous_const
  have hcont2 : ∀ x, Continuous fun y => f x y := fun x =>
    continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
      continuous_const.mul ((continuous_apply t).mul continuous_const)
  have hlin1 : ∀ y (x x' : S → ℝ) (a b : ℝ), f (a • x + b • x') y = a * f x y + b * f x' y := by
    intro y x x' a b
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  have hlin2 : ∀ x (y y' : T → ℝ) (a b : ℝ), f x (a • y + b • y') = a * f x y + b * f x y' := by
    intro x y y' a b
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨a, ha, b, hb, hsaddle⟩ := Sion.exists_isSaddlePointOn (X := simplex S) (Y := simplex T)
    (f := f) ⟨_, single_mem_simplex s₀⟩ convex_simplex isCompact_simplex
    (fun y _ => (hcont1 y).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ => (ConvexOn.quasiconvexOn ⟨convex_simplex, fun x _ x' _ a b _ _ _ =>
      le_of_eq (hlin1 y x x' a b)⟩))
    convex_simplex ⟨_, single_mem_simplex t₀⟩ isCompact_simplex
    (fun x _ => (hcont2 x).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ => (ConcaveOn.quasiconcaveOn ⟨convex_simplex, fun y _ y' _ a b _ _ _ =>
      le_of_eq (hlin2 x y y' a b).symm⟩))
  refine ⟨a, ha, fun t => ?_⟩
  obtain ⟨s, hs⟩ := h b hb
  have h1 := hsaddle (Pi.single s 1) (single_mem_simplex s) (Pi.single t 1) (single_mem_simplex t)
  have h2 : f a (Pi.single t 1) = ∑ s, a s * c s t := by
    simp only [f]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single t (fun t' _ ht' => by simp [ht']) (by simp)]
    simp
  have h3 : f (Pi.single s 1) b = ∑ t, b t * c s t := by
    simp only [f]
    rw [sum_eq_single s (fun s' _ hs' => by simp [hs']) (by simp)]
    simp
  rw [h2, h3] at h1
  exact h1.trans hs

end FiniteMinimax
