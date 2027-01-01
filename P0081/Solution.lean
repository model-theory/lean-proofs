module

public import Formalized.P0081

/-!
# The `K_k`-free EPPA numbers of graphs are superexponential but not doubly exponential

The theorems of `P0081.Challenge` with their proofs. The definitions come from
`Formalized.P0081.Defs`, and the proofs from `Formalized.P0081`. The bound `2 ^ (C * n ^ (k - 1))`
is derived here from the first upper bound.
-/

@[expose] public section

open Filter

namespace P0081

theorem eppaNumber_isLeast {k n : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree k) :
    IsLeast {m | HasWitness k G m} (eppaNumber k G) :=
  ⟨hasWitness_eppaNumber_of_cliqueFree hk G hG, fun _ h => eppaNumber_le h⟩

theorem E_isGreatest {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    IsGreatest {m | ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ eppaNumber k G = m} (E k n) :=
  isGreatest_E (by omega) n

theorem E_le_two_pow_mul_pow {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    E k n ≤ n * 2 ^ (n - 1) * (k - 1) ^ (2 ^ (k - 1).choose 2 * (n - 1).choose (k - 1)) :=
  E_le_colour hk n

theorem E_le_choose_pow {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    E k n ≤ n * ((k * (k - 1) - 1).choose (k - 1)) ^ (n - 1).choose (k - 1) :=
  E_le_sets hk hn

theorem exists_E_le_two_pow {k : ℕ} (hk : 3 ≤ k) :
    ∃ C : ℕ, ∀ n, E k n ≤ 2 ^ (C * n ^ (k - 1)) := by
  refine ⟨2 + (k - 1) * 2 ^ (k - 1).choose 2, fun n => (E_le_colour hk n).trans ?_⟩
  have h₁ : n ≤ n ^ (k - 1) := Nat.le_self_pow (by omega) n
  have h₂ : (n - 1).choose (k - 1) ≤ n ^ (k - 1) :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) _)
  calc n * 2 ^ (n - 1) * (k - 1) ^ (2 ^ (k - 1).choose 2 * (n - 1).choose (k - 1))
      ≤ 2 ^ n * 2 ^ n * (2 ^ (k - 1)) ^ (2 ^ (k - 1).choose 2 * n ^ (k - 1)) := by
        gcongr
        · exact Nat.lt_two_pow_self.le
        · norm_num
        · exact Nat.one_le_two_pow
        · exact Nat.lt_two_pow_self.le
    _ = 2 ^ (2 * n + (k - 1) * 2 ^ (k - 1).choose 2 * n ^ (k - 1)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        ring_nf
    _ ≤ 2 ^ ((2 + (k - 1) * 2 ^ (k - 1).choose 2) * n ^ (k - 1)) := by
        rw [add_mul]
        gcongr

theorem one_div_exp_le_liminf {k : ℕ} (hk : 3 ≤ k) :
    ((1 / Real.exp 1 : ℝ) : EReal) ≤ liminf (fun n : ℕ =>
      ((Real.log (Real.log n) * (E k n : ℝ) ^ (1 / (n : ℝ)) / n : ℝ) : EReal)) atTop :=
  le_liminf hk

theorem eventually_pow_le_E {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc₀ : 0 < c) (hc : c < 1 / Real.exp 1) :
    ∀ᶠ n : ℕ in atTop, (c * n / Real.log (Real.log n)) ^ n ≤ (E k n : ℝ) :=
  eventually_le_E hk hc₀ hc

theorem tendsto_E_div_pow_atTop {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (E k n : ℝ) / c ^ n) atTop atTop :=
  tendsto_E_div_pow hk hc

end P0081
