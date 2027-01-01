module

public import Formalized.P0144
public import Formalized.P0144.Lower

/-!
# Real-valued functions with a tree of height `O(2 ^ k)` have a ladder of length `k`

The theorems of `P0144.Challenge` with their proofs. The definitions come from
`Formalized.P0144.Defs`, and the proofs from `Formalized.P0144` and `Formalized.P0144.Lower`.
-/

@[expose] public section

universe u v

namespace P0144

theorem exists_treeGivesLadder :
    ∃ C : ℕ, ∀ k t : ℕ, C * 2 ^ k ≤ t → TreeGivesLadder.{u, v} t k := by
  obtain ⟨C, hC⟩ := question_3_3.{u, v}
  exact ⟨C, fun k => (hC k).2⟩

theorem T_isLeast (k : ℕ) : IsLeast {t | TreeGivesLadder.{u, v} t k} (T.{u, v} k) :=
  isLeast_T k

theorem exists_T_le_two_pow_add :
    ∃ C : ℝ, ∀ k : ℕ, (T.{u, v} k : ℝ) ≤ 2 ^ k + C * k ^ 3 * 2 ^ ((k : ℝ) / 2) :=
  T_le_two_pow_add

theorem T_ge_two_rpow (k : ℕ) (hk : 1 ≤ k) : (2 : ℝ) ^ (((k : ℝ) - 6) / 8) ≤ T.{u, v} k :=
  two_rpow_le_T hk

end P0144
