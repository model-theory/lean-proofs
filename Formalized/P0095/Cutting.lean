module

public import Formalized.P0095.Countable
public import Formalized.P0095.Ergodic
public import Formalized.P0095.Neighbours
public import Formalized.P0095.Pattern

import Mathlib.Algebra.CharZero.Infinite

/-!
# P0095: the cutting theorem

This file contains the proof of the cutting theorem in characteristic zero. The theorem is stated in
`Formalized.P0095.Defs` as `P0095.CutStatement`. Let `𝒟` be a family of finite subsets of a field
`K` of characteristic zero such that every finite subset of `K` is contained in a member of `𝒟`.
Then for all finite sets `A ⊆ B` there are a set `D` in `𝒟` and a fractional linear transformation
`g` without pole in `B` such that `A` is the set of all `x` in `B` with `g x ∈ D`
(`P0095.cutStatement`).

We may assume that `K` is countable (`P0095.cutStatement_of_countable`). Then `K` can be embedded
into the complex numbers, and so many pairs `(x, x + 1)` can be distinguished at the same time
(`P0095.exists_separating`). This gives an ergodic action of the additive group of `K` on a
probability space with a set `E`, such that every pattern that occurs with positive probability on
the points `w +ᵥ x`, for finitely many `w`, comes from a member of `𝒟` and a fractional linear
transformation `g'` (`P0095.exists_system`). The pattern that is given by `A ⊆ B` occurs on the
points `(l / (u - b)) +ᵥ x`, for `b` in `B` and suitable `u` and `l` (`P0095.exists_pattern`). So we
can take `g x = g' (l / (u - x))`.
-/

@[expose] public section

open Finset MeasureTheory

universe u

namespace P0095

/-- The composition of a fractional linear transformation with the map `x ↦ l / (u - x)`. -/
theorem div_comp_eq {K : Type*} [Field K] {a b c d l u x : K} (hx : u - x ≠ 0) :
    (a * (l / (u - x)) + b) / (c * (l / (u - x)) + d) =
      (-b * x + (a * l + b * u)) / (-d * x + (c * l + d * u)) := by
  have h₁ : a * (l / (u - x)) + b = (-b * x + (a * l + b * u)) / (u - x) := by
    rw [eq_div_iff hx, add_mul, mul_assoc, div_mul_cancel₀ l hx]
    ring
  have h₂ : c * (l / (u - x)) + d = (-d * x + (c * l + d * u)) / (u - x) := by
    rw [eq_div_iff hx, add_mul, mul_assoc, div_mul_cancel₀ l hx]
    ring
  rw [h₁, h₂, div_div_div_cancel_right₀ hx]

/-- The cutting theorem for countable fields. -/
theorem cutStatement_of_isCountable (K : Type u) [Field K] [CharZero K] [Countable K] :
    CutStatement K := by
  classical
  intro 𝒟 h𝒟 A B hAB
  obtain ⟨φ⟩ := exists_ringHom_complex K
  obtain ⟨X, _, _, _, μ, _, _, E, hE, h₁, h₀, hcuts⟩ := exists_system 𝒟 fun Z s hs =>
    exists_separating φ 𝒟 h𝒟 Z s hs (fun e => e) (fun e => e + 1) fun e _ => by simp
  -- the pattern that belongs to `A`
  obtain ⟨u, hu, l, hl, hpos⟩ := exists_pattern hE h₁ h₀ B fun b => decide (b ∈ A)
  have hub : ∀ b ∈ B, u - b ≠ 0 := fun b hb h => hu (sub_eq_zero.1 h ▸ hb)
  -- the point `b` can be recovered from `l / (u - b)`
  have hinv : ∀ b ∈ B, u - l / (l / (u - b)) = b := fun b hb => by
    rw [div_div_cancel₀ hl, sub_sub_cancel]
  obtain ⟨D, hD, a, b, c, d, hdet, hpole, hcut⟩ := hcuts (B.image fun b => l / (u - b))
    (fun w => decide (u - l / w ∈ A)) (by
      convert hpos using 4 with x
      simp only [forall_mem_image]
      exact forall₂_congr fun b hb => by rw [hinv b hb])
  have hden : ∀ x ∈ B, -d * x + (c * l + d * u) ≠ 0 := fun x hx h => by
    refine hpole _ (mem_image_of_mem _ hx) ?_
    have h₂ : (c * (l / (u - x)) + d) * (u - x) = -d * x + (c * l + d * u) := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ l (hub x hx)]
      ring
    exact (mul_eq_zero.1 (h₂.trans h)).resolve_right (hub x hx)
  refine ⟨D, hD, -b, a * l + b * u, -d, c * l + d * u, ?_, hden, fun x hx => ?_⟩
  · have h₂ : -b * (c * l + d * u) - (a * l + b * u) * -d = l * (a * d - b * c) := by ring
    rw [h₂]
    exact mul_ne_zero hl hdet
  · have h₂ := hcut _ (mem_image_of_mem _ hx)
    beta_reduce at h₂
    rwa [hinv x hx, div_comp_eq (hub x hx), decide_eq_true_iff] at h₂

/-- **The cutting theorem.** Let `𝒟` be a family of finite subsets of a field `K` of characteristic
zero such that every finite subset of `K` is contained in a member of `𝒟`. Then for all finite sets
`A ⊆ B` there are a set `D` in `𝒟` and a fractional linear transformation `g` without pole in `B`
such that `A` is the set of all `x` in `B` with `g x ∈ D`. -/
theorem cutStatement (K : Type u) [Field K] [CharZero K] : CutStatement K :=
  cutStatement_of_countable (fun k _ _ _ => cutStatement_of_isCountable k) K

end P0095
