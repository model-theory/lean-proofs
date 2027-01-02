module

public import Formalized.P0010.General.Discrete.Separated

/-!
# Shifts of the last indices of a separated tuple

Let `e 0, e 1, …` be a sequence of consecutive elements of an o-minimal structure `U`. For a tuple
of numbers `x` and a position `i` we consider the tuple `P0010.shiftFrom i x`, in which all numbers
from position `i` on are increased by one. We show:

* The corresponding map between tuples of members of the sequence is the restriction of a definable
  map (`P0010.IsConsecutive.exists_definableOver_shiftFrom`).
* There is a definable curve that runs through separated tuples and whose steps are such shifts
  (`P0010.IsConsecutive.exists_path`). With this curve, statements on definable functions of one
  variable can be applied to functions of several variables.
* Every separated tuple is obtained from the smallest one by a finite number of shifts. So a
  function that is invariant under shifts is constant for separated tuples
  (`P0010.Separated.eq_of_forall_shiftFrom`).
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u v w

namespace P0010

/-- All numbers from position `i` on are increased by one. -/
def shiftFrom (i : ℕ) {m : ℕ} (x : Fin m → ℕ) : Fin m → ℕ :=
  fun l => if i ≤ l then x l + 1 else x l

theorem Separated.shiftFrom {D m : ℕ} {x : Fin m → ℕ} (hx : Separated D x) (i : ℕ) :
    Separated D (shiftFrom i x) := by
  refine ⟨fun l => ?_, fun l l' hl => ?_⟩
  · have := hx.1 l
    unfold P0010.shiftFrom
    split_ifs <;> omega
  · have := hx.2 l l' hl
    have := Fin.lt_def.1 hl
    unfold P0010.shiftFrom
    split_ifs <;> omega

theorem shiftFrom_eq {m : ℕ} (i : Fin m) (x : Fin m → ℕ) :
    shiftFrom i x = shiftFrom (i + 1) (Function.update x i (x i + 1)) := by
  funext l
  rcases eq_or_ne l i with rfl | hl
  · simp [shiftFrom]
  · have h : (l : ℕ) ≠ i := fun h => hl (Fin.ext h)
    simp only [shiftFrom, Function.update_of_ne hl]
    split_ifs <;> omega

/-- A separated tuple of numbers is obtained from the tuple `(D, 2 D, 3 D, …)` by a finite number of
shifts. So a function that does not change under shifts has the same value for both tuples. -/
theorem Separated.eq_of_forall_shiftFrom {α : Type*} {D m : ℕ} {F : (Fin m → ℕ) → α}
    (h : ∀ i x, Separated D x → F (P0010.shiftFrom i x) = F x) {x : Fin m → ℕ}
    (hx : Separated D x) : F x = F fun l => (l + 1) * D := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ l, x l := ⟨_, rfl⟩
  induction s using Nat.strong_induction_on generalizing x with
  | _ s ih =>
    by_cases hall : ∀ l : Fin m, x l = (l + 1) * D
    · exact congrArg F (funext hall)
    -- the first position where the number is not the smallest possible one
    push Not at hall
    obtain ⟨i, hi, hmin⟩ : ∃ i : Fin m, x i ≠ (i + 1) * D ∧ ∀ l < i, x l = (l + 1) * D := by
      obtain ⟨l₀, hl₀⟩ := hall
      obtain ⟨i, hi, hmin⟩ := (Set.toFinite {l : Fin m | x l ≠ (l + 1) * D}).exists_minimal
        ⟨l₀, hl₀⟩
      exact ⟨i, hi, fun l hl => not_not.1 fun h' => absurd (hmin h' hl.le) (not_le.2 hl)⟩
    have hxi : (i + 1) * D < x i := by
      refine lt_of_le_of_ne ?_ (Ne.symm hi)
      rcases Nat.eq_zero_or_pos i with h₀ | h₀
      · have := hx.1 i
        rw [h₀]
        omega
      · have hi' : (i : ℕ) - 1 < m := by omega
        have h₁ : (⟨i - 1, hi'⟩ : Fin m) < i := Fin.lt_def.2 (by simp only; omega)
        have h₂ := hx.2 _ _ h₁
        have h₃ := hmin _ h₁
        simp only [Nat.sub_add_cancel h₀] at h₃
        have h₄ : ((i : ℕ) + 1) * D = i * D + D := by ring
        omega
    have hle (l : Fin m) (hl : (i : ℕ) ≤ l) : x i ≤ x l := by
      rcases (Fin.le_def.2 hl).eq_or_lt with h' | h'
      · exact h' ▸ le_rfl
      · have := hx.2 i l h'
        omega
    have hDi : D ≤ (i + 1) * D := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    let x' : Fin m → ℕ := fun l => if (i : ℕ) ≤ l then x l - 1 else x l
    have hx' : Separated D x' := by
      refine ⟨fun l => ?_, fun l l' hl => ?_⟩
      · have := hx.1 l
        have := hle l
        simp only [x']
        split_ifs with h₁
        · have := hle l h₁
          omega
        · omega
      · have h₁ := hx.2 l l' hl
        have h₂ := Fin.lt_def.1 hl
        simp only [x']
        split_ifs with h₃ h₄ h₄
        · have := hle l h₃
          omega
        · omega
        · have h₅ := hmin l (Fin.lt_def.2 (by omega))
          have h₆ : ((l : ℕ) + 1) * D + D ≤ (i + 1) * D := by
            have h₇ : ((l : ℕ) + 1) * D + D = (l + 1 + 1) * D := by ring
            rw [h₇]
            exact Nat.mul_le_mul_right _ (by omega)
          have := hle l' h₄
          omega
        · omega
    have hxx' : P0010.shiftFrom i x' = x := by
      funext l
      simp only [P0010.shiftFrom, x']
      split_ifs with h₁
      · have := hle l h₁
        omega
      · rfl
    have hsum : ∑ l, x' l < s := by
      rw [hs]
      refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · simp only [x']
        split_ifs <;> omega
      · simp only [x', le_refl, ite_true]
        omega
    have h₁ := ih _ hsum hx' rfl
    have h₂ := h i x' hx'
    rw [hxx'] at h₂
    exact h₂.trans h₁

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] [LinearOrder U] [L.IsOrdered]
  [L.OrderedStructure U] {R : U → U → Prop} {e : ℕ → U}

/-- The shift of the indices from position `i` on is the restriction of a definable map. -/
theorem IsConsecutive.exists_definableOver_shiftFrom (he : IsConsecutive R e) {m : ℕ} (i : ℕ) :
    ∃ σ : (Fin m → U) → Fin m → U, L.DefinableOver (univ : Set U) σ ∧
      ∀ x : Fin m → ℕ, σ (fun l => e (x l)) = fun l => e (shiftFrom i x l) := by
  have hnext := he.isDirection.definableOver_next (L := L)
  refine ⟨fun y l => if i ≤ l then next R (y l) else y l, .pi fun l => ?_,
    fun x => funext fun l => ?_⟩
  · by_cases hl : i ≤ l
    · simp only [hl, ite_true]
      exact hnext.comp (.apply l)
    · simp only [hl, ite_false]
      exact .apply l
  · by_cases hl : i ≤ l
    · simp only [shiftFrom, hl, ite_true, he.next_apply]
    · simp only [shiftFrom, hl, ite_false]

/-- There is a definable curve that runs through separated tuples such that each step is the shift
of the indices from position `i` on. -/
theorem IsConsecutive.exists_path (he : IsConsecutive R e) (m i D : ℕ) :
    ∃ (x : ℕ → Fin m → ℕ) (τ : U → Fin m → U), L.DefinableOver (univ : Set U) τ ∧
      (∀ n, τ (e n) = fun l => e (x n l)) ∧ (∀ n, shiftFrom i (x n) = x (n + 1)) ∧
        ∀ᶠ n in atTop, Separated D (x n) := by
  refine ⟨fun n l => if i ≤ l then n + (l - i) * D else (l + 1) * D,
    fun u l => if i ≤ l then (next R)^[(l - i) * D] u else e ((l + 1) * D), .pi fun l => ?_,
    fun n => funext fun l => ?_, fun n => funext fun l => ?_, eventually_atTop.2
      ⟨(i + 1) * D, fun n hn => ⟨fun l => ?_, fun l l' hl => ?_⟩⟩⟩
  · by_cases hl : i ≤ l
    · simp only [hl, ite_true]
      exact definableOver_iterate he.isDirection.definableOver_next _
    · simp only [hl, ite_false]
      exact .const_sort _
  · by_cases hl : i ≤ l
    · simp only [hl, ite_true, he.next_iterate]
    · simp only [hl, ite_false]
  · simp only [shiftFrom]
    split_ifs <;> omega
  · have h₃ : ((i : ℕ) + 1) * D = i * D + D := by ring
    have h₄ : ((l : ℕ) + 1) * D = l * D + D := by ring
    dsimp only
    split_ifs
    · exact (by omega : D ≤ n).trans (Nat.le_add_right _ _)
    · omega
  · have hl' := Fin.lt_def.1 hl
    dsimp only
    split_ifs with h₃ h₄ h₄
    · have h₅ : ((l : ℕ) - i) * D + D ≤ (l' - i) * D := by
        have h₆ : ((l : ℕ) - i) * D + D = (l - i + 1) * D := by ring
        rw [h₆]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    · omega
    · have h₅ : ((l : ℕ) + 1) * D + D ≤ (i + 1) * D := by
        have h₆ : ((l : ℕ) + 1) * D + D = (l + 1 + 1) * D := by ring
        rw [h₆]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    · have h₆ : ((l : ℕ) + 1) * D + D = (l + 1 + 1) * D := by ring
      rw [h₆]
      exact Nat.mul_le_mul_right _ (by omega)

end P0010
