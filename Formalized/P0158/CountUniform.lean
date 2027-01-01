module

public import Formalized.P0158.Count

/-!
# Few pairs give few traces, with a constant that does not depend on the relation

`P0158.exists_card_le_rpow_uniform` is `P0158.exists_card_le_rpow` with a constant `C'` that
depends only on the numbers `ξ`, `C` and `d`, and not on the relation. So it can be used for a
family of relations, for example for the instances of one formula.
-/

@[expose] public section

universe u₁ u₂

open Finset

namespace P0158

/-- The number of the members with `k` elements, with constants that depend only on `ξ`, `C`
and `k`. -/
theorem exists_cnt_le_uniform {ξ C : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hC : 0 ≤ C) (k : ℕ)
    (hk : 1 ≤ k) : ∃ K e : ℝ, 0 ≤ K ∧ 1 ≤ e ∧ e < 1 / ξ ∧
      ∀ (X : Type u₁) (Y : Type u₂) [LinearOrder X] (R : X → Y → Prop),
        (∀ S T, DistinctOn R S T → (cnt R 2 S T : ℝ) ≤ C * (S.card : ℝ) ^ (2 - ξ)) →
        ∀ S T, DistinctOn R S T → (cnt R k S T : ℝ) ≤ K * (S.card : ℝ) ^ e := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1, 1, zero_le_one, le_rfl, by rw [lt_div_iff₀ hξ0]; linarith,
      fun X Y _ R hpairs S T hST => ?_⟩
    rw [one_mul, Real.rpow_one]
    have : cnt R 1 S T ≤ S.card := by
      rw [cnt]
      refine (card_le_card fun B hB => ?_).trans (card_image_le (s := S) (f := fun a => {a}))
      obtain ⟨hB1, hB2⟩ := mem_filter.1 hB
      obtain ⟨a, rfl⟩ := card_eq_one.1 hB2
      exact mem_image.2 ⟨a, subset_of_mem_members hB1 (mem_singleton_self a), rfl⟩
    exact_mod_cast this
  | succ k _ ih =>
    obtain ⟨K, e, hK, he1, he, h⟩ := ih
    refine ⟨K * (2 * C) ^ e, 1 + (1 - ξ) * e, mul_nonneg hK (Real.rpow_nonneg (by linarith) _),
      ?_, ?_, fun X Y _ R hpairs =>
        cnt_succ_le hξ1 hC hK (by linarith) hpairs (h X Y R hpairs)⟩
    · have : 0 ≤ (1 - ξ) * e := mul_nonneg (by linarith) (by linarith)
      linarith
    · have h1 : (1 - ξ) * e < (1 - ξ) * (1 / ξ) := mul_lt_mul_of_pos_left he (by linarith)
      have h2 : 1 + (1 - ξ) * (1 / ξ) = 1 / ξ := by
        field_simp
        ring
      linarith

/-- **Few pairs give few traces, uniformly.** Let `0 < ξ < 1`, `0 ≤ C` and `d` be given. There is
a constant `C'` such that for every relation `R` that shatters no set with more than `d` elements
and has at most `C * |S| ^ (2 - ξ)` pairs among the members, `|T| ≤ C' * |S| ^ (1 / ξ)` for all
finite sets `S ≠ ∅` and `T` such that the elements of `T` have different traces on `S`. -/
theorem exists_card_le_rpow_uniform {ξ C : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hC : 0 ≤ C) (d : ℕ) :
    ∃ C' : ℝ, ∀ (X : Type u₁) (Y : Type u₂) [LinearOrder X] (R : X → Y → Prop),
      (∀ B : Finset X, (∀ D ⊆ B, ∃ w, ∀ a ∈ B, R a w ↔ a ∈ D) → B.card ≤ d) →
      (∀ S T, DistinctOn R S T → (cnt R 2 S T : ℝ) ≤ C * (S.card : ℝ) ^ (2 - ξ)) →
      ∀ (S : Finset X) (T : Finset Y), S.Nonempty → DistinctOn R S T →
        (T.card : ℝ) ≤ C' * (S.card : ℝ) ^ (1 / ξ) := by
  classical
  choose K e hK he1 he hKe using exists_cnt_le_uniform.{u₁, u₂} hξ0 hξ1 hC
  refine ⟨∑ k ∈ range (d + 1), if h : 1 ≤ k then K k h else 1,
    fun X Y _ R hd hpairs S T hS hdist => ?_⟩
  have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hcard : T.card = ∑ k ∈ range (d + 1), cnt R k S T := by
    rw [← card_members hdist]
    refine card_eq_sum_card_fiberwise fun B hB => mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le ?_))
    refine hd B fun D hD => ?_
    obtain ⟨w, -, hw⟩ := exists_trace_eq_of_mem_members hB hD
    exact ⟨w, hw⟩
  rw [hcard, sum_mul]
  push_cast
  refine sum_le_sum fun k _ => ?_
  by_cases hk : 1 ≤ k
  · rw [dite_eq_left hk]
    refine (hKe k hk X Y R hpairs S T hdist).trans (mul_le_mul_of_nonneg_left ?_ (hK k hk))
    exact Real.rpow_le_rpow_of_exponent_le hS1 (he k hk).le
  · rw [dite_eq_right hk, one_mul]
    have hk0 : k = 0 := by omega
    subst hk0
    have h1 : cnt R 0 S T ≤ 1 := by
      rw [cnt]
      refine (card_le_card fun B hB => ?_).trans (card_singleton (∅ : Finset X)).le
      exact mem_singleton.2 (card_eq_zero.1 (mem_filter.1 hB).2)
    exact (Nat.cast_le.2 h1).trans (by
      simpa using Real.one_le_rpow hS1 (one_div_pos.2 hξ0).le)

end P0158
