module

public import Formalized.P0107.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Pairing

/-! # Eventual equality as the orbit relation of finite flips -/

@[expose] public section

set_option maxHeartbeats 2000000

namespace P0107

open scoped symmDiff
open Filter

/-- A group element, represented by the finite set of coordinates it flips. -/
abbrev Flip := Finset ℕ

/-- A fixed numbering of the finite subsets of ℕ without repetitions. -/
noncomputable def idx : ℕ ≃ Flip := Classical.choice nonempty_equiv_of_countable

/-- Complement exactly the bits indexed by `a`. -/
def toggle (a : Flip) (x : Bits) : Bits := fun i => if i ∈ a then !x i else x i

theorem toggle_empty (x : Bits) : toggle ∅ x = x := by
  funext i
  simp [toggle]

theorem toggle_add (a b : Flip) (x : Bits) : toggle (a ∆ b) x = toggle a (toggle b x) := by
  funext i
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    simp [toggle, Finset.mem_symmDiff, ha, hb]

/-- Eventual equality is the orbit relation of finite flips. -/
theorem agree_iff_toggle (x y : Bits) : Agree x y ↔ ∃ a, y = toggle a x := by
  rw [Agree, ← Nat.cofinite_eq_atTop, eventually_cofinite]
  constructor
  · intro hf
    refine ⟨hf.toFinset, ?_⟩
    funext i
    simp only [toggle, hf.mem_toFinset, Set.mem_ofPred_eq]
    cases x i <;> cases y i <;> rfl
  · rintro ⟨a, rfl⟩
    apply a.finite_toSet.subset
    intro i hi
    by_contra hn
    exact hi (by simp [toggle, show i ∉ a from hn])

/-- Every E₀ class is countable. -/
theorem agree_countable (x : Bits) : {y : Bits | Agree x y}.Countable := by
  apply (Set.countable_range (fun a => toggle a x)).mono
  intro y hy
  obtain ⟨a, ha⟩ := (agree_iff_toggle x y).mp hy
  exact ⟨a, ha.symm⟩

theorem measurable_toggle (a : Flip) : Measurable (toggle a) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact (measurable_of_countable (fun b : Bool => if i ∈ a then !b else b)).comp
    (measurable_pi_apply i)

/-- Row zero holds the payload once. The other rows repeat the bits of a
one-hot code for the tag, so distinct tags disagree infinitely often. -/
theorem code_pair : ∃ f : ℕ × Bits → Bits, Measurable f ∧
    ∀ p q, Agree (f p) (f q) ↔ p.1 = q.1 ∧ Agree p.2 q.2 := by
  let f : ℕ × Bits → Bits := fun p i =>
    if (Nat.unpair i).1 = 0 then p.2 (Nat.unpair i).2
    else decide ((Nat.unpair i).1 = p.1 + 1)
  refine ⟨f, measurable_pi_iff.mpr ?_, ?_⟩
  · intro i
    by_cases hi : (Nat.unpair i).1 = 0
    · simp only [f, hi, ↓reduceIte]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [f, hi, ↓reduceIte]
      exact (measurable_of_countable
        (fun n : ℕ => decide ((Nat.unpair i).1 = n + 1))).comp measurable_fst
  intro p q
  simp only [Agree, eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    constructor
    · have h := hN _ (Nat.right_le_pair (p.1 + 1) N)
      simpa [f, Nat.unpair_pair] using h
    · refine ⟨N, fun i hi => ?_⟩
      simpa [f, Nat.unpair_pair] using hN _ (hi.trans (Nat.right_le_pair 0 i))
  · rintro ⟨hpq, N, hN⟩
    refine ⟨Nat.pair 0 N, fun i hi => ?_⟩
    unfold f
    split
    next h =>
      apply hN
      by_contra! hlt
      have hlt' := Nat.pair_lt_pair_right 0 hlt
      rw [← h, Nat.pair_unpair, h] at hlt'
      exact hi.not_gt hlt'
    · rw [hpq]

end P0107
