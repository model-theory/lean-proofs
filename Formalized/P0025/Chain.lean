module

public import Formalized.P0025.BDioph
import Formalized.P0025.Curve

/-!
# P0025: bounded Diophantine relations for iterated logarithms

By iterating the relation of `P0025.exists_sqrtLog` we obtain for every `r` a bounded Diophantine
relation `R` such that every large `x` has some `m` with `R x m`, and `R x m` implies that `x` is at
least `2 ^ 2 ^ … ^ m`, with `r` twos, and at most a tower of a fixed height above `m`
(`P0025.exists_iterLog`). So `m` tends to infinity with `x`, but as slowly as we like. This is how
one speaks about small numbers by bounded existential formulas.
-/

@[expose] public section

namespace P0025

/-- **Iterated logarithms.** For every `r` there is a bounded Diophantine relation `R` such that for
every sufficiently large `x` there is some `m` with `R x m`, and `R x m` implies that `x` lies
between `tower r m` and `tower s (m + s)` for a fixed number `s`. -/
theorem exists_iterLog (r : ℕ) : ∃ (R : ℕ → ℕ → Prop) (X₀ s : ℕ),
    BDioph {v : Fin 2 → ℕ | R (v 0) (v 1)} ∧
    (∀ x, X₀ ≤ x → ∃ m, R x m) ∧
    ∀ x m, R x m → tower r m ≤ x ∧ x ≤ tower s (m + s) := by
  induction r with
  | zero =>
    exact ⟨fun x m => m = x, 0, 0, by bdioph, fun x _ => ⟨x, rfl⟩,
      fun x m h => ⟨h.le, h.ge⟩⟩
  | succ r ih =>
    obtain ⟨Rᵣ, Xᵣ, s, hRᵣ, htᵣ, hbᵣ⟩ := ih
    obtain ⟨R, C, X₀, hR, ht, hb⟩ := exists_sqrtLog
    have hC : C ≠ 0 := by
      rintro rfl
      obtain ⟨m, hm⟩ := ht (max X₀ 2) (le_max_left _ _)
      have h := (hb _ _ hm).2
      rw [Nat.zero_mul, pow_zero] at h
      omega
    -- the iterated relation; the condition `C ≤ y` gives `2 ^ y ≤ x`
    have hy : ∀ {x y : ℕ}, R x y → C ≤ y → 2 ^ y ≤ x := fun {x y} h hCy => by
      refine (Nat.pow_le_pow_iff_left hC).1 (le_trans ?_ (hb x y h).1)
      rw [← pow_mul, sq]
      exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left y hCy)
    -- the upper bound is a tower of fixed height
    obtain ⟨s', hs'⟩ : TowerBdd fun k => 2 ^ (C * tower s (k + s) ^ 2) :=
      (TowerBdd.const 2).pow ((TowerBdd.const C).mul
        ((TowerBdd.id.tower s s).pow (TowerBdd.const 2)))
    refine ⟨fun x m => ∃ w : Fin 1 → ℕ, R x (w 0) ∧ C ≤ w 0 ∧ Rᵣ (w 0) m,
      max X₀ (2 ^ (C * max C Xᵣ ^ 2) + 1), s', ?_, fun x hx => ?_, ?_⟩
    · refine BDioph.exists (R := fun v w => R (v 0) (w 0) ∧ C ≤ w 0 ∧ Rᵣ (w 0) (v 1)) ?_ 1 1
        fun v w hw => ⟨w, fun j => ?_, hw⟩
      · have h₁ := hR.reindex (γ := Fin 2 ⊕ Fin 1) ![.inl 0, .inr 0]
        have h₂ := hRᵣ.reindex (γ := Fin 2 ⊕ Fin 1) ![.inr 0, .inl 1]
        have h₃ : BDioph {u : Fin 2 ⊕ Fin 1 → ℕ | C ≤ u (.inr 0)} := by bdioph
        exact h₁.and (h₃.and h₂)
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        exact Nat.lt_two_pow_self.le.trans ((hy hw.1 hw.2.1).trans (le_polyBound v 0))
    · obtain ⟨y, hxy⟩ := ht x ((le_max_left _ _).trans hx)
      have h : max C Xᵣ ≤ y := by
        by_contra! h
        have h₁ : 2 ^ (C * y ^ 2) ≤ 2 ^ (C * max C Xᵣ ^ 2) :=
          Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h.le 2))
        have h₂ := (hb x y hxy).2
        have h₃ := (le_max_right _ _).trans hx
        omega
      obtain ⟨m, hm⟩ := htᵣ y ((le_max_right _ _).trans h)
      exact ⟨m, fun _ => y, hxy, (le_max_left _ _).trans h, hm⟩
    · rintro x m ⟨w, hxy, hCy, hm⟩
      obtain ⟨h₁, h₂⟩ := hbᵣ _ _ hm
      refine ⟨(Nat.pow_le_pow_right two_pos h₁).trans (hy hxy hCy),
        ((hb _ _ hxy).2.trans ?_).trans (hs' m)⟩
      exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h₂ 2))

end P0025
