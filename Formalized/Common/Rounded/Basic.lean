module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rounded positions: the constants and the groups of colours

Several constructions in this project start from sets whose elements have *positions* in a group `P`
with a norm, for example on the line `ℝ` or on the circle `ℝ/ℤ`. The positions are not visible in
the language. For every `k` the language only contains a *colour* of precision `k` for two elements
`x` and `y`, that is, the difference of their positions, rounded with a small error. This file fixes
the constants and says what is needed of the group of positions and of the groups of colours.

* `Rounded.rad k = 1 / 2 ^ (k + 5)`: the error that is allowed for the colours of precision `k`.
* `Rounded.tol n k = (1 + 1 / 2 ^ (n + 1)) * rad k`: the slightly larger error that is allowed for
  two elements that are joined by an arrow of index `n`.
* `Rounded.mesh n k m l`: the precision with which one has to know the difference of the positions
  of `y` and `z`, if there are arrows of index `n` and `m` from `x` to `y` and to `z`, and the
  colours of precision `k` and `l` of these pairs are given. The inequality behind this is
  `Rounded.norm_star_le`.
* `Rounded.Rounding P G`: a group `P` of positions, and a group `G k` of colours for every precision
  `k`. The two instances are `Rounded.line` and `Rounded.circle`, in the files `Line` and `Circle`.
* `Rounded.Rounding.exists_round_sub`: the differences of given positions can be rounded in such a
  way that the colour of `(y, x)` is minus the colour of `(x, y)`.

All indices start at `0`. On paper they usually start at `1`. If `r_k = 1 / 2 ^ (k + 4)` and
`q_{n,k} = (1 + 1 / 2 ^ n) * r_k` for all `n, k ≥ 1`, then `rad k` is `r_{k+1}` and `tol n k` is
`q_{n+1,k+1}`.
-/

@[expose] public noncomputable section

namespace Rounded

open Filter Topology

/-! ### The constants -/

/-- The radius of precision `k`: positions are rounded with an error of at most `rad k`. -/
def rad (k : ℕ) : ℝ := (1 / 2) ^ (k + 5)

/-- The error that is allowed at precision `k` between the two ends of an arrow of index `n`. -/
def tol (n k : ℕ) : ℝ := rad k + rad (n + k + 1)

/-- The precision of the third colour in the condition on two arrows with the same source. -/
def mesh (n k m l : ℕ) : ℕ := max (n + k) (m + l) + 3

theorem rad_pos (k : ℕ) : 0 < rad k := by
  unfold rad; positivity

theorem rad_zero : rad 0 = 1 / 32 := by
  norm_num [rad]

theorem rad_succ (k : ℕ) : rad (k + 1) = rad k / 2 := by
  unfold rad; ring

theorem rad_antitone : Antitone rad :=
  antitone_nat_of_succ_le fun k => by linarith [rad_succ k, rad_pos k]

theorem rad_le_tol (n k : ℕ) : rad k ≤ tol n k := by
  unfold tol; linarith [rad_pos (n + k + 1)]

theorem tol_pos (n k : ℕ) : 0 < tol n k :=
  (rad_pos k).trans_le (rad_le_tol n k)

theorem tol_le (n k : ℕ) : tol n k ≤ 3 / 2 * rad k := by
  have h : rad (n + k + 1) ≤ rad (k + 1) := rad_antitone (by omega)
  unfold tol; linarith [rad_succ k]

theorem tol_antitone (k : ℕ) : Antitone fun n => tol n k := fun n m h => by
  have : rad (m + k + 1) ≤ rad (n + k + 1) := rad_antitone (by omega)
  simpa only [tol, add_le_add_iff_left] using this

theorem tendsto_rad : Tendsto rad atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat (f := fun k => (1 / 2 : ℝ) ^ k) 5).2
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem tendsto_tol (k : ℕ) : Tendsto (fun n => tol n k) atTop (𝓝 (rad k)) := by
  have h : Tendsto (fun n => rad (n + (k + 1))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (k + 1)).2 tendsto_rad
  simpa only [tol, add_assoc, add_zero] using h.const_add (rad k)

theorem four_mul_rad_mesh_left (n k m l : ℕ) : 4 * rad (mesh n k m l) ≤ rad (n + k + 1) := by
  have h : rad (mesh n k m l) ≤ rad (n + k + 1 + 1 + 1) := rad_antitone (by unfold mesh; omega)
  linarith [rad_succ (n + k + 1), rad_succ (n + k + 1 + 1)]

theorem four_mul_rad_mesh_right (n k m l : ℕ) : 4 * rad (mesh n k m l) ≤ rad (m + l + 1) := by
  have h : rad (mesh n k m l) ≤ rad (m + l + 1 + 1 + 1) := rad_antitone (by unfold mesh; omega)
  linarith [rad_succ (m + l + 1), rad_succ (m + l + 1 + 1)]

/-- The inequality behind the completion of a frame and behind the extension by a new point. Here
`d` and `d'` are the differences of the positions of `y` and `x` and of `z` and `x`, and `c`, `c'`
and `c''` are the positions of the colours of `(x, y)`, `(x, z)` and `(y, z)`. If the errors of `c`
and `c'` are as large as for arrows of index `n` and `m`, but one of them is as small as for a pair
without an arrow, then the three colours fit together. -/
theorem norm_star_le {P : Type*} [SeminormedAddCommGroup P] {n k m l : ℕ} {d d' c c' c'' : P}
    (h₁ : ‖d - c‖ ≤ tol n k) (h₂ : ‖d' - c'‖ ≤ tol m l)
    (h₃ : ‖d' - d - c''‖ ≤ 3 / 2 * rad (mesh n k m l))
    (h : ‖d - c‖ ≤ rad k ∨ ‖d' - c'‖ ≤ rad l) :
    ‖c + c'' - c'‖ ≤ tol n k + tol m l - 2 * rad (mesh n k m l) := by
  have h₀ : ‖c + c'' - c'‖ ≤ ‖d' - c'‖ + ‖d - c‖ + ‖d' - d - c''‖ := by
    rw [show c + c'' - c' = d' - c' - (d - c) - (d' - d - c'') by abel]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have hl := four_mul_rad_mesh_left n k m l
  have hr := four_mul_rad_mesh_right n k m l
  have hp := rad_pos (mesh n k m l)
  unfold tol at *
  rcases h with h | h <;> linarith

/-! ### Roundings -/

/-- A group `P` of positions, and for every precision `k` a group `G k` of colours. The colour `g`
of precision `k` stands for the position `val k g`. -/
structure Rounding (P : Type) [NormedAddCommGroup P] (G : ℕ → Type)
    [∀ k, AddCommGroup (G k)] where
  /-- The position that belongs to a colour. -/
  val : ∀ k, G k →+ P
  /-- Every position can be rounded with an error of at most `rad k`. -/
  exists_round : ∀ k (s : P), ∃ g : G k, ‖s - val k g‖ ≤ rad k
  /-- Different colours of precision `k` are at least `2 * rad k` apart. -/
  two_rad_le : ∀ k (g : G k), g ≠ 0 → 2 * rad k ≤ ‖val k g‖
  /-- Only finitely many colours of one precision are near `0`. -/
  finite_ball : ∀ k (r : ℝ), {g : G k | ‖val k g‖ ≤ r}.Finite
  /-- Helly's theorem in dimension one, for finitely many small balls: if any two of them meet, then
  all of them have a common point. -/
  helly : ∀ {ι : Type} (s : Finset ι) (c : ι → P) (ρ : ι → ℝ), (∀ i ∈ s, ρ i ≤ 2 * rad 0) →
    (∀ i ∈ s, ∀ j ∈ s, ‖c i - c j‖ ≤ ρ i + ρ j) → ∃ p, ∀ i ∈ s, ‖p - c i‖ ≤ ρ i
  /-- If this holds, then all points of a structure are in one component. -/
  conn : Prop
  /-- If all points are in one component, then there are only finitely many colours of every
  precision. (Otherwise the distances in a component would not be bounded, and an ultraproduct of
  structures with one component could have several components.) -/
  finite_of_conn : conn → ∀ k, Finite (G k)

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]

/-- Two colours of precision `k` whose positions are less than `2 * rad k` apart are equal. -/
theorem Rounding.eq_of_norm_sub_lt (R : Rounding P G) {k : ℕ} {g g' : G k}
    (h : ‖R.val k g - R.val k g'‖ < 2 * rad k) : g = g' := by
  by_contra hne
  refine h.not_ge ?_
  rw [← map_sub]
  exact R.two_rad_le k _ (sub_ne_zero.2 hne)

/-- Two positions with the same approximations are equal. -/
theorem eq_of_forall_norm_sub_le {x y : P} {a : ℕ → P} {C : ℝ}
    (hx : ∀ k, ‖x - a k‖ ≤ C * rad k) (hy : ∀ k, ‖y - a k‖ ≤ C * rad k) : x = y := by
  have h : ∀ k, ‖x - y‖ ≤ 2 * C * rad k := fun k => by
    rw [show x - y = x - a k - (y - a k) by abel]
    linarith [norm_sub_le (x - a k) (y - a k), hx k, hy k]
  have h₀ : ‖x - y‖ ≤ 0 := by
    simpa using ge_of_tendsto' (tendsto_rad.const_mul (2 * C)) h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h₀)

/-- All differences of positions can be rounded in an antisymmetric way: the colour of `(y, x)` is
minus the colour of `(x, y)`. -/
theorem Rounding.exists_round_sub (R : Rounding P G) {X : Type*} (pos : X → P) :
    ∃ c : ∀ k, X → X → G k, (∀ k x y, c k y x = -c k x y) ∧
      ∀ k x y, ‖pos y - pos x - R.val k (c k x y)‖ ≤ rad k := by
  classical
  obtain ⟨_, -⟩ := exists_wellFoundedLT X
  choose f hf using R.exists_round
  refine ⟨fun k x y => if x = y then 0 else if x < y then f k (pos y - pos x)
    else -f k (pos x - pos y), fun k x y => ?_, fun k x y => ?_⟩
  · rcases lt_trichotomy x y with h | rfl | h
    · simp [h, h.ne, h.ne', h.not_gt]
    · simp
    · simp [h, h.ne, h.ne', h.not_gt]
  · rcases lt_trichotomy x y with h | rfl | h
    · simpa [h, h.ne] using hf k _
    · simpa using (rad_pos k).le
    · have := hf k (pos x - pos y)
      rw [← norm_neg] at this
      simpa [h.ne', h.not_gt, neg_sub, sub_eq_add_neg, add_comm, add_left_comm] using this

end Rounded
