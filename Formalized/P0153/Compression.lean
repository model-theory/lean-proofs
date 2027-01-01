module

public import Formalized.P0153.Approx
public import Formalized.P0153.Teaching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coding the sets of a family of bounded VC-dimension

Let `R` be a relation between a set `X` and a set `Y` such that the sets `{y | R x y}` for `x : X`
have VC-dimension at most `d`, and let `Y₀` be a nonempty finite subset of `Y`. The main result
`P0153.exists_decode` says that the trace of any of these sets on `Y₀` has a code, which consists of
a bounded number of points of `Y₀` and a bounded number of bits. The bounds depend only on `d`. The
code is read by `P0153.decode`: it consists of `k` sequences of `K` points with a bit for every
point, and a point `y` belongs to the coded set if more than half of the `k` sequences have the
following property: there is an `x : X` such that `R x y` holds, and `R x z` is true or false for
every point `z` of the sequence as the bit of `z` says. The important points are that this condition
on `y` can be written as one formula in `R`, the points and the bits, and that this formula depends
only on `d`.

If `R` is defined by a formula, then this is the theorem on the uniform definability of types over
finite sets of S. Eshel and I. Kaplan (*On uniform definability of types over finite sets for NIP
formulas*, J. Math. Log. 21 (2021), no. 3, 2150015, Theorem 14). As in their paper, the proof
combines the sample compression schemes of S. Moran and A. Yehudayoff (*Sample compression schemes
for VC classes*, J. ACM 63 (2016), no. 3, Art. 21) with teaching sequences. Moran and Yehudayoff use
the minimax theorem of von Neumann; here it is replaced by a boosting argument, in which weights are
multiplied by 3 or 4. This file and the files `VC`, `Approx` and `Teaching`, on which it depends,
contain no logic.

## The proof

Let `F` be the family of the traces on `Y₀` of all sets `{y | R x y}`, and let `S` be a member of
`F`. The members are regarded as functions from `Y₀` to `Bool`. A member `c` of `F` is *wrong* at
`y` if `c y ≠ S y`.

* `P0153.exists_weak`: for all weights on `Y₀` there is a member `c` of `F` that is wrong on at most
  a quarter of the weight and that has a teaching sequence of bounded length. For this, take a
  sample of bounded size as in `P0153.exists_sample`, so that a member of `F` that is right on the
  sample is wrong on at most a quarter of the weight. Then take a member with a teaching sequence
  from the family of all members that are right on the sample (`P0153.exists_teaching`).
* `P0153.exists_boost`: choose such members one after another. After every step, multiply the weight
  of a point by 4 if the new member is wrong there, and by 3 if it is right. After sufficiently many
  steps, less than a third of the chosen members are wrong at any given point. Here the number of
  steps depends on `Y₀`.
* `P0153.exists_vote`: a bounded number of the chosen members is enough if we only want that at any
  given point less than half of them are wrong. This is `P0153.exists_sample` for the dual family,
  whose VC-dimension is bounded by `P0153.VCDimLE.flip`.
* The code of `S` consists of the teaching sequences of these members and of their values there.
-/

@[expose] public section

universe u v

namespace P0153

/-- The set that is coded by the points `z i j` and the bits `b i j`: `y` belongs to it if `R x y`
for some `x` with the pattern `b i` on `z i`, for more than half of the `i`. -/
def decode {X Y : Type*} (R : X → Y → Prop) {k K : ℕ} (b : Fin k → Fin K → Bool)
    (z : Fin k → Fin K → Y) (y : Y) : Prop :=
  k < 2 * {i | ∃ x, (∀ j, R x (z i j) ↔ b i j = true) ∧ R x y}.ncard

/-- If no `d + 1` points are shattered by `F`, then the sets of the points where the members of `F`
are wrong have VC-dimension at most `d`. -/
theorem vcDimLE_ne {Y I : Type*} {d : ℕ} {F : Finset (Y → Bool)}
    (hF : ∀ a : Fin (d + 1) → Y, ¬ AllPatterns F a) (S : Y → Bool) (g : I → Y → Bool)
    (hg : ∀ i, g i ∈ F) : VCDimLE (fun i y => g i y ≠ S y) d := fun y hy => hF y fun p => by
  obtain ⟨i, hi⟩ := hy {j | p j ≠ S (y j)}
  refine ⟨g i, hg i, funext fun j => ?_⟩
  have hj : g i (y j) ≠ S (y j) ↔ p j ≠ S (y j) := hi j
  rw [Function.comp_apply]
  revert hj
  generalize g i (y j) = a, p j = b, S (y j) = c
  revert a b c
  decide

open Finset in
/-- **Few errors and a short teaching sequence.** Let `F` be a family of subsets of a finite set `Y`
that shatters no `d + 1` points, and let `S` be a member of `F`. For all weights on the points of
`Y` there is a member `c` of `F` that is different from `S` on at most a quarter of the weight and
that has a teaching sequence of bounded length: `c` is the only member of `F` that agrees with `c`
on `t`. -/
theorem exists_weak (d : ℕ) : ∃ K : ℕ, ∀ {Y : Type u} [Fintype Y] [Nonempty Y]
    (F : Finset (Y → Bool)), (∀ a : Fin (d + 1) → Y, ¬ AllPatterns F a) → ∀ S ∈ F, ∀ w : Y → ℕ,
      ∃ c ∈ F, ∃ t : Fin K → Y, (∀ c' ∈ F, c' ∘ t = c ∘ t → c' = c) ∧
        4 * ∑ y with c y ≠ S y, w y ≤ ∑ y, w y := by
  classical
  obtain ⟨K, hK⟩ := exists_teaching.{u} (d + 1) d.succ_pos
  obtain ⟨s, hs, hsample⟩ := exists_sample.{u, u} d (ε := 1 / 4) (by norm_num)
  refine ⟨K + s, fun {Y} _ _ F hF S hS w => ?_⟩
  -- if all weights are `0`, then we use the weight `1` for every point instead
  wlog hw : 0 < ∑ y, w y generalizing w
  · obtain ⟨c, hc, t, ht, -⟩ := this (fun _ => 1) (by simp [Fintype.card_pos])
    have hw₀ : ∀ y, w y = 0 := by simpa using hw
    exact ⟨c, hc, t, ht, by simp [hw₀]⟩
  -- the sample is taken from a set in which every point `y` occurs `w y` times
  let R (c : F) (o : Σ y, Fin (w y)) : Prop := c.1 o.1 ≠ S o.1
  have hR : VCDimLE R d := (vcDimLE_ne hF S (fun c : F => c.1) fun c => c.2).comp id Sigma.fst
  have : Nonempty (Σ y, Fin (w y)) := by
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw.ne'
    exact ⟨y, ⟨0, Nat.pos_of_ne_zero hy⟩⟩
  obtain ⟨ω, hω⟩ := hsample R hR
  obtain ⟨c, hc, t, ht⟩ := hK (F.filter fun c => ∀ i, c (ω i).1 = S (ω i).1)
    ⟨S, by simp [hS]⟩ fun a ha => hF a fun p => by
      obtain ⟨c, hc, hca⟩ := ha p
      exact ⟨c, (mem_filter.1 hc).1, hca⟩
  obtain ⟨hcF, hcS⟩ := mem_filter.1 hc
  refine ⟨c, hcF, Fin.append t fun i => (ω i).1, fun c' hc' h => ht c' ?_ ?_, ?_⟩
  · refine mem_filter.2 ⟨hc', fun i => ?_⟩
    rw [← hcS i]
    simpa using congrFun h (Fin.natAdd _ i)
  · exact funext fun i => by simpa using congrFun h (Fin.castAdd _ i)
  · have h₁ := hω ⟨c, hcF⟩
    have h₂ : freq (fun i => R ⟨c, hcF⟩ (ω i)) = 0 := by simp [freq, R, hcS]
    have h₃ : freq (R ⟨c, hcF⟩) = (∑ y with c y ≠ S y, w y : ℕ) / (∑ y, w y : ℕ) := by
      unfold freq
      rw [Fintype.card_sigma, Fintype.sum_sigma, Finset.sum_filter]
      push_cast
      simp only [Fintype.card_fin, R]
      congr 1
      exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    rw [h₂, h₃, zero_sub, abs_neg, abs_of_nonneg (by positivity),
      div_le_iff₀ (by exact_mod_cast hw)] at h₁
    have h₄ : (4 : ℝ) * (∑ y with c y ≠ S y, w y : ℕ) ≤ (∑ y, w y : ℕ) := by linarith
    exact_mod_cast h₄

open Finset in
/-- **Boosting.** Let `S` be a subset of a nonempty finite set `Y`, and suppose that for all weights
`w` on the points of `Y` the set `c w` is different from `S` on at most a quarter of the weight.
Then there is a finite sequence of these sets such that, at every point, less than a third of its
members are different from `S`.

The weights begin with `1`. If the set for the last weights is wrong at a point, then the weight of
the point is multiplied by 4, otherwise by 3. The sum of the weights grows at most by the factor
`13 / 4` in every step. After `3 * h` steps, a point with at least `h` errors has at least the
weight `4 ^ h * 3 ^ (2 * h) = 36 ^ h`. This is more than the sum of all weights if `h` is large,
because `36` is more than `(13 / 4) ^ 3`. -/
theorem exists_boost {Y : Type*} [Fintype Y] [Nonempty Y] (S : Y → Bool)
    (c : (Y → ℕ) → Y → Bool) (hc : ∀ w, 4 * ∑ y with c w y ≠ S y, w y ≤ ∑ y, w y) :
    ∃ (h : ℕ) (W : Fin (3 * h) → Y → ℕ), ∀ y, #{i | c (W i) y ≠ S y} < h := by
  let W : ℕ → Y → ℕ := fun n => n.rec (fun _ => 1) fun _ w y => w y * if c w y ≠ S y then 4 else 3
  let e : ℕ → Y → ℕ := fun n y => ∑ i ∈ range n, if c (W i) y ≠ S y then 1 else 0
  have hW (n : ℕ) (y : Y) : W (n + 1) y = W n y * if c (W n) y ≠ S y then 4 else 3 := rfl
  have he (n : ℕ) (y : Y) : e (n + 1) y = e n y + if c (W n) y ≠ S y then 1 else 0 :=
    sum_range_succ _ _
  -- the sum of the weights
  have h₁ (n : ℕ) : 4 ^ n * ∑ y, W n y ≤ 13 ^ n * Fintype.card Y := by
    induction n with
    | zero => simp [W]
    | succ n ih =>
      have h : ∑ y, W (n + 1) y = 3 * ∑ y, W n y + ∑ y with c (W n) y ≠ S y, W n y := by
        rw [sum_filter, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        rw [hW]
        split_ifs <;> ring
      have := hc (W n)
      calc 4 ^ (n + 1) * ∑ y, W (n + 1) y = 4 ^ n * (4 * ∑ y, W (n + 1) y) := by ring
        _ ≤ 4 ^ n * (13 * ∑ y, W n y) := Nat.mul_le_mul_left _ (by omega)
        _ = 13 * (4 ^ n * ∑ y, W n y) := by ring
        _ ≤ 13 * (13 ^ n * Fintype.card Y) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
  -- the weight of a point after `n` steps with `e n y` errors is `4 ^ e n y * 3 ^ (n - e n y)`
  have h₂ (n : ℕ) (y : Y) : 3 ^ e n y * W n y = 4 ^ e n y * 3 ^ n := by
    induction n with
    | zero => simp [W, e]
    | succ n ih =>
      rw [he, hW]
      split_ifs
      · calc _ = 3 * 4 * (3 ^ e n y * W n y) := by ring
          _ = _ := by rw [ih]; ring
      · calc _ = 3 * (3 ^ e n y * W n y) := by ring
          _ = _ := by rw [ih]; ring
  obtain ⟨h, hh⟩ : ∃ h : ℕ, Fintype.card Y * 2197 ^ h < 2304 ^ h := by
    obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt (Fintype.card Y : ℝ)
      (by norm_num : (1 : ℝ) < 2304 / 2197)
    refine ⟨h, ?_⟩
    rw [div_pow, lt_div_iff₀ (by positivity)] at hh
    exact_mod_cast hh
  refine ⟨h, fun i => W i, fun y => ?_⟩
  rw [card_filter, ← sum_range fun i => if c (W i) y ≠ S y then 1 else 0]
  change e (3 * h) y < h
  by_contra! hle
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hle
  have h₃ : 36 ^ h ≤ W (3 * h) y := by
    have h₄ : 3 ^ f * (3 ^ h * 36 ^ h) ≤ 3 ^ f * (3 ^ h * W (3 * h) y) := by
      calc 3 ^ f * (3 ^ h * 36 ^ h) = 3 ^ f * (4 ^ h * 27 ^ h) := by
            rw [← mul_pow, ← mul_pow]
            norm_num
        _ ≤ 4 ^ f * (4 ^ h * 27 ^ h) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
        _ = 4 ^ e (3 * h) y * 3 ^ (3 * h) := by
            rw [hf, pow_mul]
            norm_num
            ring
        _ = 3 ^ e (3 * h) y * W (3 * h) y := (h₂ _ y).symm
        _ = _ := by rw [hf]; ring
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h₄ (by positivity)) (by positivity)
  refine hh.not_ge ?_
  calc 2304 ^ h = 4 ^ (3 * h) * 36 ^ h := by
        rw [pow_mul, ← mul_pow]
        norm_num
    _ ≤ 4 ^ (3 * h) * ∑ y, W (3 * h) y := Nat.mul_le_mul_left _
        (h₃.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)))
    _ ≤ 13 ^ (3 * h) * Fintype.card Y := h₁ _
    _ = Fintype.card Y * 2197 ^ h := by
        rw [pow_mul, mul_comm]
        norm_num

open Finset in
/-- **A majority vote of boundedly many members.** Let `F` be a family of subsets of a finite set
`Y` that shatters no `d + 1` points. For every member `S` of `F` there are `k` members `g i` of `F`
with teaching sequences `t i` of length `K` such that, at every point of `Y`, less than half of the
`g i` are different from `S`. The numbers `k` and `K` depend only on `d`. -/
theorem exists_vote (d : ℕ) : ∃ k K : ℕ, ∀ {Y : Type u} [Fintype Y] [Nonempty Y]
    (F : Finset (Y → Bool)), (∀ a : Fin (d + 1) → Y, ¬ AllPatterns F a) → ∀ S ∈ F,
      ∃ (g : Fin k → Y → Bool) (t : Fin k → Fin K → Y),
        (∀ i, g i ∈ F ∧ ∀ c' ∈ F, c' ∘ t i = g i ∘ t i → c' = g i) ∧
        ∀ y, 2 * #{i | g i y ≠ S y} < k := by
  classical
  obtain ⟨K, hK⟩ := exists_weak.{u} d
  obtain ⟨k, hk, hsample⟩ := exists_sample.{u, 0} (2 ^ (d + 1) - 1) (ε := 1 / 7) (by norm_num)
  refine ⟨k, K, fun {Y} _ _ F hF S hS => ?_⟩
  choose c hcF t ht herr using hK F hF S hS
  obtain ⟨h, W, hW⟩ := exists_boost S c herr
  have hh : 0 < h := (Nat.zero_le _).trans_lt (hW (Classical.arbitrary Y))
  have : Nonempty (Fin (3 * h)) := ⟨⟨0, by omega⟩⟩
  -- a sample of the members, for the sets of the members that are wrong at a given point
  obtain ⟨ω, hω⟩ := hsample _
    (vcDimLE_ne hF S (fun i : Fin (3 * h) => c (W i)) fun i => hcF _).flip
  refine ⟨fun i => c (W (ω i)), fun i => t (W (ω i)), fun i => ⟨hcF _, ht _⟩, fun y => ?_⟩
  have h₁ := (abs_le.1 (hω y)).2
  rw [freq_eq, freq_eq, Fintype.card_fin, Fintype.card_fin] at h₁
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h₂ : (#{i | c (W i) y ≠ S y} : ℝ) / (3 * h : ℕ) < 1 / 3 := by
    have : (#{i | c (W i) y ≠ S y} : ℝ) < h := by exact_mod_cast hW y
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    linarith
  have h₃ : (#{i | c (W (ω i)) y ≠ S y} : ℝ) / k < 1 / 2 := by linarith
  rw [div_lt_iff₀ hk'] at h₃
  have h₄ : (2 : ℝ) * #{i | c (W (ω i)) y ≠ S y} < k := by linarith
  exact_mod_cast h₄

/-- **Coding the sets of a family of bounded VC-dimension.** For every `d` there are numbers `k` and
`K` such that the following holds for every relation `R` between `X` and `Y` such that the sets
`{y | R x y}` have VC-dimension at most `d`, and for every nonempty finite subset `Y₀` of `Y`: for
every `x` there are points `z i j` of `Y₀` and bits `b i j`, where `i < k` and `j < K`, that code
the set `{y | R x y}` on `Y₀`. -/
theorem exists_decode (d : ℕ) : ∃ k K : ℕ, ∀ {X : Type u} {Y : Type v} (R : X → Y → Prop),
    VCDimLE R d → ∀ Y₀ : Set Y, Y₀.Finite → Y₀.Nonempty → ∀ x,
      ∃ (b : Fin k → Fin K → Bool) (z : Fin k → Fin K → Y),
        (∀ i j, z i j ∈ Y₀) ∧ ∀ y ∈ Y₀, (R x y ↔ decode R b z y) := by
  classical
  obtain ⟨k, K, hvote⟩ := exists_vote.{v} d
  refine ⟨k, K, fun {X Y} R hR Y₀ hY₀ hne x => ?_⟩
  have := hY₀.fintype
  have := hne.to_subtype
  -- the traces of the sets on `Y₀`
  let F : Finset (Y₀ → Bool) := Finset.univ.filter fun c => ∃ x, ∀ y, c y = true ↔ R x y
  have hF (a : Fin (d + 1) → Y₀) : ¬ AllPatterns F a := fun ha => hR (fun i => a i) fun s => by
    obtain ⟨c, hc, hca⟩ := ha fun i => decide (i ∈ s)
    obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hc).2
    exact ⟨x, fun i => by rw [← hx, show c (a i) = _ from congrFun hca i, decide_eq_true_iff]⟩
  obtain ⟨g, t, hg, herr⟩ := hvote F hF (fun y => decide (R x y))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, fun y => decide_eq_true_iff⟩)
  refine ⟨fun i j => g i (t i j), fun i j => t i j, fun i j => (t i j).2, fun y hy => ?_⟩
  -- the teaching sequence `t i` and the values of `g i` there determine `g i`
  have hdec (i : Fin k) : (∃ x', (∀ j, R x' (t i j) ↔ g i (t i j) = true) ∧ R x' y) ↔
      g i ⟨y, hy⟩ = true := by
    constructor
    · rintro ⟨x', hx', hy'⟩
      rw [← (hg i).2 (fun y => decide (R x' y))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, x', fun y => decide_eq_true_iff⟩)
        (funext fun j => by rw [Bool.eq_iff_iff]; simpa using hx' j)]
      exact decide_eq_true hy'
    · intro hi
      obtain ⟨x', hx'⟩ := (Finset.mem_filter.1 (hg i).1).2
      exact ⟨x', fun j => (hx' _).symm, (hx' ⟨y, hy⟩).1 hi⟩
  unfold decode
  simp_rw [hdec]
  have h₁ : {i | g i ⟨y, hy⟩ = true}.ncard =
      (Finset.univ.filter fun i => g i ⟨y, hy⟩ = true).card := by
    rw [← Set.ncard_coe_finset]
    simp
  have h₂ := herr ⟨y, hy⟩
  have h₃ := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    fun i => g i ⟨y, hy⟩ = true
  rw [Finset.card_univ, Fintype.card_fin] at h₃
  rw [h₁]
  by_cases hxy : R x y
  · simp only [hxy, decide_true, ne_eq] at h₂
    simp only [hxy, true_iff]
    omega
  · simp only [hxy, decide_false, ne_eq, Bool.not_eq_false] at h₂
    simp only [hxy, false_iff]
    omega

end P0153
