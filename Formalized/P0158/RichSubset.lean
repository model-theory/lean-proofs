module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# A set all of whose four-element subsets have many common neighbours

Let `adj` be a symmetric relation on a finite set `S` with `m` elements. If the sum `D` of the
degrees satisfies `16 * c ^ 4 * m ^ 7 ≤ D ^ 4` (so there are at least `c * m ^ (7 / 4)` edges),
then `S` has a subset with at least `15 * c ^ 4` elements such that any four of its elements have
at least `c` common neighbours (`P0158.exists_rich_subset`).

The proof chooses four elements at random and takes their common neighbours.
-/

@[expose] public section

open Finset

namespace P0158

variable {V : Type*} [DecidableEq V]

/-- **Many edges give a set in which any four elements have many common neighbours.** -/
theorem exists_rich_subset (S : Finset V) (hS : S.Nonempty) (adj : V → V → Prop)
    [DecidableRel adj] (hsymm : ∀ a b, adj a b → adj b a) (c : ℕ)
    (hD : 16 * c ^ 4 * S.card ^ 7 ≤ (∑ v ∈ S, (S.filter fun a => adj a v).card) ^ 4) :
    ∃ U ⊆ S, 15 * c ^ 4 ≤ U.card ∧
      ∀ Q ⊆ U, Q.card = 4 → c ≤ (S.filter fun v => ∀ a ∈ Q, adj a v).card := by
  classical
  have hm0 : 0 < S.card := hS.card_pos
  let P : Finset (Fin 4 → V) := Fintype.piFinset fun _ => S
  have hPcard : P.card = S.card ^ 4 := by simp [P, Fintype.card_piFinset]
  let N : (Fin 4 → V) → Finset V := fun t => S.filter fun v => ∀ i, adj (t i) v
  let deg : V → ℕ := fun v => (S.filter fun a => adj a v).card
  -- the mean number of common neighbours of four elements
  have h1 : ∑ t ∈ P, (N t).card = ∑ v ∈ S, deg v ^ 4 := by
    simp only [N, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.card_filter]
    have : P.filter (fun t => ∀ i, adj (t i) v) =
        Fintype.piFinset fun _ : Fin 4 => S.filter fun a => adj a v := by
      ext t
      simp [P, Fintype.mem_piFinset, forall_and]
    rw [this, Fintype.card_piFinset]
    simp [deg]
  have h2 : (∑ v ∈ S, deg v) ^ 4 ≤ S.card ^ 3 * ∑ v ∈ S, deg v ^ 4 := by
    have a1 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun v => deg v)
    have a2 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun v => deg v ^ 2)
    calc (∑ v ∈ S, deg v) ^ 4 = ((∑ v ∈ S, deg v) ^ 2) ^ 2 := by ring
      _ ≤ (S.card * ∑ v ∈ S, deg v ^ 2) ^ 2 := Nat.pow_le_pow_left a1 2
      _ = S.card ^ 2 * (∑ v ∈ S, deg v ^ 2) ^ 2 := by ring
      _ ≤ S.card ^ 2 * (S.card * ∑ v ∈ S, (deg v ^ 2) ^ 2) := Nat.mul_le_mul_left _ a2
      _ = S.card ^ 3 * ∑ v ∈ S, deg v ^ 4 := by
        simp only [← pow_mul]
        ring
  have h3 : 16 * c ^ 4 * S.card ^ 4 ≤ ∑ t ∈ P, (N t).card := by
    rw [h1]
    have : S.card ^ 3 * (16 * c ^ 4 * S.card ^ 4) ≤ S.card ^ 3 * ∑ v ∈ S, deg v ^ 4 :=
      calc S.card ^ 3 * (16 * c ^ 4 * S.card ^ 4) = 16 * c ^ 4 * S.card ^ 7 := by ring
        _ ≤ _ := hD.trans h2
    exact Nat.le_of_mul_le_mul_left this (pow_pos hm0 3)
  -- the four-element sets with few common neighbours
  let CN : Finset V → Finset V := fun Q => S.filter fun v => ∀ a ∈ Q, adj a v
  let Bad : Finset (Finset V) := (S.powersetCard 4).filter fun Q => (CN Q).card < c
  have h4 : ∑ t ∈ P, (Bad.filter fun Q => Q ⊆ N t).card ≤ c ^ 4 * S.card ^ 4 := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ Q ∈ Bad, ∑ t ∈ P, (if Q ⊆ N t then 1 else 0) ≤ ∑ Q ∈ Bad, c ^ 4 := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          rw [← Finset.card_filter]
          have hsub : P.filter (fun t => Q ⊆ N t) ⊆
              Fintype.piFinset fun _ : Fin 4 => CN Q := by
            intro t ht
            obtain ⟨htP, htQ⟩ := Finset.mem_filter.1 ht
            refine Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2
              ⟨Fintype.mem_piFinset.1 htP i, fun a ha => ?_⟩
            exact hsymm _ _ ((Finset.mem_filter.1 (htQ ha)).2 i)
          refine (Finset.card_le_card hsub).trans ?_
          rw [Fintype.card_piFinset]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact Nat.pow_le_pow_left (Finset.mem_filter.1 hQ).2.le 4
      _ = Bad.card * c ^ 4 := by simp
      _ ≤ S.card ^ 4 * c ^ 4 := Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by
          rw [Finset.card_powersetCard]
          exact Nat.choose_le_pow _ _))
      _ = c ^ 4 * S.card ^ 4 := by ring
  obtain ⟨t, htP, ht⟩ : ∃ t ∈ P,
      (Bad.filter fun Q => Q ⊆ N t).card + 15 * c ^ 4 ≤ (N t).card := by
    by_contra hcon
    push Not at hcon
    have hne : P.Nonempty := Finset.card_pos.1 (by rw [hPcard]; positivity)
    have := Finset.sum_lt_sum_of_nonempty hne hcon
    rw [Finset.sum_add_distrib, Finset.sum_const, hPcard, smul_eq_mul] at this
    nlinarith [h3, h4]
  have hBadne : ∀ Q ∈ Bad, Q.Nonempty := fun Q hQ => Finset.card_pos.1 (by
    rw [(Finset.mem_powersetCard.1 (Finset.mem_filter.1 hQ).1).2]
    norm_num)
  have : Nonempty V := ⟨hS.choose⟩
  choose! x hx using hBadne
  refine ⟨N t \ (Bad.filter fun Q => Q ⊆ N t).image x,
    Finset.sdiff_subset.trans (Finset.filter_subset _ _), ?_, fun Q hQ hQ4 => ?_⟩
  · have h5 := Finset.le_card_sdiff ((Bad.filter fun Q => Q ⊆ N t).image x) (N t)
    have h6 := Finset.card_image_le (s := Bad.filter fun Q => Q ⊆ N t) (f := x)
    omega
  · by_contra hlt
    push Not at hlt
    have hQN : Q ⊆ N t := hQ.trans Finset.sdiff_subset
    have hQBad : Q ∈ Bad := Finset.mem_filter.2
      ⟨Finset.mem_powersetCard.2 ⟨hQN.trans (Finset.filter_subset _ _), hQ4⟩, hlt⟩
    exact (Finset.mem_sdiff.1 (hQ (hx Q hQBad))).2
      (Finset.mem_image_of_mem x (Finset.mem_filter.2 ⟨hQBad, hQN⟩))

end P0158
