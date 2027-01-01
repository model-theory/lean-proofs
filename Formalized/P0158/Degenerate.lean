module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic

/-!
# Removing elements that belong to few pairs

Let `bad` be a set of pairs of elements of a finite set `S` such that every subset `A` of `S`
contains at most `c * |A|` of them. Then the elements of `S` can be removed one after the other
such that every element belongs to at most `2 * c` pairs at the moment when it is removed. We
state this with a function `r` that gives the time of the removal
(`P0158.exists_rank`): every `a ∈ S` belongs to at most `2 * c` pairs in `S` whose members are
all removed at the time `r a` or later.
-/

@[expose] public section

open Finset

namespace P0158

variable {V : Type*} [DecidableEq V]

/-- Some element of a nonempty set belongs to at most `2 * c` pairs inside this set. -/
theorem exists_card_filter_mem_le {c : ℕ} {S : Finset V} (hS : S.Nonempty)
    {bad : Finset (Finset V)} (h2 : ∀ B ∈ bad, B.card = 2)
    (hc : (bad.filter fun B => B ⊆ S).card ≤ c * S.card) :
    ∃ a ∈ S, (bad.filter fun B => B ⊆ S ∧ a ∈ B).card ≤ 2 * c := by
  obtain ⟨a, ha, hmin⟩ := exists_min_image S
    (fun a => (bad.filter fun B => B ⊆ S ∧ a ∈ B).card) hS
  refine ⟨a, ha, ?_⟩
  let pairs := bad.filter fun B => B ⊆ S
  have h1 : ∀ x ∈ S, (bad.filter fun B => B ⊆ S ∧ x ∈ B).card =
      (pairs.bipartiteAbove (fun x B => x ∈ B) x).card := by
    intro x _
    simp only [bipartiteAbove, pairs, filter_filter]
  have h3 : ∀ B ∈ pairs, (S.bipartiteBelow (fun x B => x ∈ B) B).card = 2 := by
    intro B hB
    obtain ⟨hB1, hB2⟩ := mem_filter.1 hB
    have : S.bipartiteBelow (fun x B => x ∈ B) B = B := by
      ext x
      simp only [bipartiteBelow, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hB2 h, h⟩⟩
    rw [this, h2 B hB1]
  have key : S.card * (bad.filter fun B => B ⊆ S ∧ a ∈ B).card ≤ S.card * (2 * c) :=
    calc S.card * (bad.filter fun B => B ⊆ S ∧ a ∈ B).card
        = S.card • (bad.filter fun B => B ⊆ S ∧ a ∈ B).card := by rw [smul_eq_mul]
      _ ≤ ∑ x ∈ S, (bad.filter fun B => B ⊆ S ∧ x ∈ B).card := card_nsmul_le_sum _ _ _ hmin
      _ = ∑ x ∈ S, (pairs.bipartiteAbove (fun x B => x ∈ B) x).card := sum_congr rfl h1
      _ = ∑ B ∈ pairs, (S.bipartiteBelow (fun x B => x ∈ B) B).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ = ∑ B ∈ pairs, 2 := sum_congr rfl h3
      _ = 2 * pairs.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (c * S.card) := Nat.mul_le_mul_left 2 hc
      _ = S.card * (2 * c) := by ring
  exact Nat.le_of_mul_le_mul_left key hS.card_pos

/-- **The order of the removal.** -/
theorem exists_rank (c : ℕ) (bad : Finset (Finset V)) (h2 : ∀ B ∈ bad, B.card = 2) :
    ∀ S : Finset V, (∀ A ⊆ S, (bad.filter fun B => B ⊆ A).card ≤ c * A.card) →
      ∃ r : V → ℕ, Set.InjOn r S ∧ ∀ a ∈ S,
        (bad.filter fun B => B ⊆ S ∧ a ∈ B ∧ ∀ b ∈ B, r a ≤ r b).card ≤ 2 * c := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨a, ha, hdeg⟩ := exists_card_filter_mem_le hne h2 (hS S subset_rfl)
    obtain ⟨r', hinj, hr'⟩ := ih (S.erase a) (erase_ssubset ha)
      fun A hA => hS A (hA.trans (erase_subset a S))
    refine ⟨fun b => if b = a then 0 else r' b + 1, ?_, fun b hb => ?_⟩
    · intro b hb b' hb' h
      by_cases h1 : b = a <;> by_cases h2 : b' = a
      · rw [h1, h2]
      · simp [h1, h2] at h
      · simp [h1, h2] at h
      · simp only [h1, h2, ↓reduceIte, Nat.add_right_cancel_iff] at h
        exact hinj (mem_coe.2 (mem_erase.2 ⟨h1, hb⟩)) (mem_coe.2 (mem_erase.2 ⟨h2, hb'⟩)) h
    · by_cases hba : b = a
      · subst hba
        exact (card_le_card fun B hB => by
          rw [mem_filter] at hB ⊢
          exact ⟨hB.1, hB.2.1, hB.2.2.1⟩).trans hdeg
      · refine (card_le_card fun B hB => ?_).trans (hr' b (mem_erase.2 ⟨hba, hb⟩))
        rw [mem_filter] at hB ⊢
        obtain ⟨hB0, hB1, hB2, hB3⟩ := hB
        have haB : a ∉ B := fun haB => by
          have := hB3 a haB
          simp [hba] at this
        refine ⟨hB0, fun x hx => mem_erase.2 ⟨fun h => haB (h ▸ hx), hB1 hx⟩, hB2,
          fun b' hb' => ?_⟩
        have hb'a : b' ≠ a := fun h => haB (h ▸ hb')
        have := hB3 b' hb'
        simpa [hba, hb'a] using this

end P0158
