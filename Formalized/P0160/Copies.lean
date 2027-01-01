module

public import Formalized.P0160.Exclusion
public import Formalized.P0160.Functionals
public import Formalized.P0160.Intervals
public import Formalized.P0160.PlaceIntegrals
public import Formalized.P0160.TrivialPlaces
public import Formalized.P0160.TypedColumns

/-!
# Copies of elements in many positions

Let `0` and `s` be two positions in an interval `(a, b)`. An element with the position `0` has a
copy in every position `c` of the interval (`P0160.System.copy`), and the same holds for elements
with the position `s`. If the position `c` is related to the position `j` as `0` is related to `s`,
then there is one shift that moves `0` to `c` and `s` to `j` (`P0160.System.exists_shift_copy`).

Here are the facts that are needed for the determinants in `Formalized.P0160.Codimension`:

* `P0160.System.isTrivial_iff_copy`: a place is trivial on the field of the position `c` if and only
  if it is trivial on the copies of all elements with the position `p`.
* `P0160.System.tame_comp`: the bound for sums in `P0160.Tame`, for the absolute values of copies.
* `P0160.System.abv_boxMon_le`: a bound for the values of monomials.
-/

@[expose] public section

open P0102 MeasureTheory Function MvPolynomial

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

/-- A shift that fixes the positions outside of the interval `(a, b)` and moves `p` to `c`, if both
positions lie in the interval. -/
theorem exists_moveShift (a b p c : ℚ) : ∃ σ : ℚ ↪o ℚ, (a < p ∧ p < b) → (a < c ∧ c < b) →
    (∀ q, q < a ∨ b < q → σ q = q) ∧ σ p = c := by
  by_cases h : (a < p ∧ p < b) ∧ (a < c ∧ c < b)
  · obtain ⟨σ, h1, h2⟩ := exists_shift_interval h.1 h.2
    exact ⟨σ, fun _ _ => ⟨fun q hq => h1 q (hq.imp le_of_lt le_of_lt), h2⟩⟩
  · exact ⟨RelEmbedding.refl _, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

/-- A shift that fixes the positions outside of the interval and moves `p` to `c`. -/
noncomputable def moveShift (a b p c : ℚ) : ℚ ↪o ℚ := (exists_moveShift a b p c).choose

theorem moveShift_outer {p c : ℚ} (hp : a < p ∧ p < b) (hc : a < c ∧ c < b) {q : ℚ}
    (hq : q < a ∨ b < q) : moveShift a b p c q = q :=
  ((exists_moveShift a b p c).choose_spec hp hc).1 q hq

theorem moveShift_apply {p c : ℚ} (hp : a < p ∧ p < b) (hc : a < c ∧ c < b) :
    moveShift a b p c p = c :=
  ((exists_moveShift a b p c).choose_spec hp hc).2

variable (S a b) in
/-- The copy in the position `c` of an element with the position `p`. -/
noncomputable def copy (p c : ℚ) : S.L →+* S.L := S.shift (moveShift a b p c)

/-- Shifts that agree on the positions of an element agree on the element. -/
theorem shift_eq_of_mem_sector {σ τ : ℚ ↪o ℚ} {J : Finset ℚ} (h : ∀ q ∈ J, σ q = τ q)
    (hσ : ∀ q, q < a ∨ b < q → σ q = q) (hτ : ∀ q, q < a ∨ b < q → τ q = q) {u : S.L}
    (hu : u ∈ S.sector a b J) : S.shift σ u = S.shift τ u := by
  obtain ⟨F, hF, hu⟩ := hu
  refine S.shift_congr hu fun f hf => ?_
  rcases Finset.mem_union.1 hf with hf | hf
  · exact h f hf
  · rw [hσ f (hF f hf), hτ f (hF f hf)]

theorem shift_mem_sector_map {σ : ℚ ↪o ℚ} (hσ : ∀ q, q < a ∨ b < q → σ q = q) {J : Finset ℚ}
    {u : S.L} (hu : u ∈ S.sector a b J) : S.shift σ u ∈ S.sector a b (J.map σ.toEmbedding) := by
  obtain ⟨F, hF, hu⟩ := hu
  refine ⟨F, hF, mem_supp_of_subset (fun f hf => ?_) (S.shift_mem_supp σ hu)⟩
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hf
  rcases Finset.mem_union.1 hg with hg | hg
  · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ hg)
  · refine Finset.mem_union_right _ ?_
    rwa [show σ.toEmbedding g = g from hσ g (hF g hg)]

theorem shift_eq_copy {σ : ℚ ↪o ℚ} (hσ : ∀ q, q < a ∨ b < q → σ q = q) {p c : ℚ}
    (hp : a < p ∧ p < b) (hc : a < c ∧ c < b) (hσp : σ p = c) {u : S.L}
    (hu : u ∈ S.sector a b {p}) : S.shift σ u = S.copy a b p c u := by
  refine shift_eq_of_mem_sector (J := {p}) (fun q hq => ?_) hσ
    (fun q hq => moveShift_outer hp hc hq) hu
  rw [Finset.mem_singleton.1 hq, hσp, moveShift_apply hp hc]

theorem copy_mem {p c : ℚ} (hp : a < p ∧ p < b) (hc : a < c ∧ c < b) {u : S.L}
    (hu : u ∈ S.sector a b {p}) : S.copy a b p c u ∈ S.sector a b {c} := by
  have h1 := shift_mem_sector_map (fun q hq => moveShift_outer hp hc hq) hu
  rw [Finset.map_singleton] at h1
  rwa [show (moveShift a b p c).toEmbedding p = c from moveShift_apply hp hc] at h1

/-- Every element with the position `c` is a copy of an element with the position `p`. -/
theorem exists_copy_eq {p c : ℚ} (hp : a < p ∧ p < b) (hc : a < c ∧ c < b) {u : S.L}
    (hu : u ∈ S.sector a b {c}) : ∃ u' ∈ S.sector a b {p}, S.copy a b p c u' = u := by
  refine ⟨_, copy_mem hc hp hu, ?_⟩
  rw [copy, copy, S.shift_shift]
  refine (shift_eq_of_mem_sector (J := {c}) (τ := RelEmbedding.refl _) (fun q hq => ?_)
    (fun q hq => ?_) (fun q _ => rfl) hu).trans (shift_eq_self (F := ?_) ?_ fun _ _ => rfl)
  · rw [Finset.mem_singleton.1 hq]
    change moveShift a b p c (moveShift a b c p c) = c
    rw [moveShift_apply hc hp, moveShift_apply hp hc]
  · change moveShift a b p c (moveShift a b c p q) = q
    rw [moveShift_outer hc hp hq, moveShift_outer hp hc hq]
  · exact {c} ∪ hu.choose
  · exact hu.choose_spec.2

theorem isTrivial_iff_copy {R : S.H.Repr} {p c : ℚ} (hp : a < p ∧ p < b) (hc : a < c ∧ c < b)
    {w : R.Ω} : IsTrivial R a b {c} w ↔ ∀ u ∈ S.sector a b {p}, lg R w (S.copy a b p c u) = 0 := by
  refine ⟨fun h u hu => h _ (copy_mem hp hc hu), fun h u hu => ?_⟩
  obtain ⟨u', hu', rfl⟩ := exists_copy_eq hp hc hu
  exact h u' hu'

/-- If the pairs `p, q` and `c, j` of positions have the same order, then there is one shift for the
copies in both positions. -/
theorem exists_shift_copy {p q c j : ℚ} (hp : a < p ∧ p < b) (hq : a < q ∧ q < b)
    (hc : a < c ∧ c < b) (hj : a < j ∧ j < b) (h : p < q ∧ c < j ∨ q < p ∧ j < c) :
    ∃ σ : ℚ ↪o ℚ, (∀ q, q < a ∨ b < q → σ q = q) ∧ σ p = c ∧ σ q = j := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨σ, h3, h4, h5⟩ := exists_shift_interval_two hp.1 h1 hq.2 hc.1 h2 hj.2
    exact ⟨σ, fun q hq => h3 q (hq.imp le_of_lt le_of_lt), h4, h5⟩
  · obtain ⟨σ, h3, h4, h5⟩ := exists_shift_interval_two hq.1 h1 hp.2 hj.1 h2 hc.2
    exact ⟨σ, fun q hq => h3 q (hq.imp le_of_lt le_of_lt), h5, h4⟩

/-- The absolute values of copies satisfy the bound for sums. -/
theorem tame_comp (R : S.H.Repr) (w : R.Ω) (φ : S.L →+* S.L) :
    Tame ((R.abv w).comp φ.injective) (two R w) := by
  refine ⟨two_nonneg R w, fun {α} s {x M} h => ?_⟩
  have h1 := abv_sum_le R w s (x := fun i => φ (x i)) (M := M) fun i hi => h i hi
  rwa [← map_sum] at h1

/-- A bound for the values of monomials. -/
theorem abv_boxMon_le (R : S.H.Repr) (w : R.Ω) {d D : ℕ} (z : Fin d → S.L) (y₁ y₂ : S.L)
    (ν : (Fin d → Fin (D + 1)) × Fin (D + 1) × Fin (D + 1)) :
    R.abv w (boxMon z y₁ y₂ ν) ≤ Real.exp (D * (∑ k, max 0 (lg R w (z k)) +
      (max 0 (lg R w y₁) + max 0 (lg R w y₂)))) := by
  have hpow (u : S.L) {n : ℕ} (hn : n ≤ D) :
      R.abv w u ^ n ≤ Real.exp (D * max 0 (lg R w u)) := by
    calc R.abv w u ^ n ≤ Real.exp (max 0 (lg R w u)) ^ n :=
          pow_le_pow_left₀ ((R.abv w).nonneg _) (abv_le_exp_max R w u) n
      _ ≤ Real.exp (max 0 (lg R w u)) ^ D :=
          pow_le_pow_right₀ (Real.one_le_exp (le_max_left _ _)) hn
      _ = _ := by rw [← Real.exp_natCast_mul]
  rw [boxMon, map_mul, map_mul, map_prod, mul_add, mul_add, Real.exp_add, Real.exp_add,
    Finset.mul_sum, Real.exp_sum]
  simp only [map_pow]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg ((R.abv w).nonneg _) _)
    fun k _ => hpow _ (Nat.lt_succ_iff.1 (ν.1 k).2)) (mul_le_mul (hpow _
      (Nat.lt_succ_iff.1 ν.2.1.2)) (hpow _ (Nat.lt_succ_iff.1 ν.2.2.2))
        (pow_nonneg ((R.abv w).nonneg _) _) (Real.exp_pos _).le) (mul_nonneg
          (pow_nonneg ((R.abv w).nonneg _) _) (pow_nonneg ((R.abv w).nonneg _) _))
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

end P0160.System
