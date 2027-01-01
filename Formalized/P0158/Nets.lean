module

public import Formalized.Common.FiniteMinimax
public import PaperLib.Combinatorics.SetFamily.EpsilonNet

/-!
# Boundedly many tests that nearly determine all answers

Let `ans τ w` be the answer of `w` to the test `τ`, where the tests form a finite set. For two
elements `w` and `w'` consider the set of the tests to which they give different answers. If the
family of these sets has VC-dimension at most `d`, then for every probability distribution `β` on
the tests and every `ε` there is a set `N` of tests, whose size is bounded in terms of `d` and `ε`
only, such that any two elements with the same answers to the tests in `N` give different answers
only on a set of tests of `β`-measure at most `ε` (`P0158.exists_net`).

This is the theorem on `ε`-nets of Haussler and Welzl, which is taken from PaperLib
(`Finset.exists_finset_isEpsNet_le`).
-/

@[expose] public section

open Finset

namespace P0158

variable {W Tst : Type*} [Fintype W] [Fintype Tst] [DecidableEq Tst]

open Classical in
/-- The set of the tests to which `w` and `w'` give different answers. -/
noncomputable def diffSet (ans : Tst → W → Prop) (p : W × W) : Finset Tst :=
  univ.filter fun τ => ¬ (ans τ p.1 ↔ ans τ p.2)

open Classical in
/-- **Nets.** -/
theorem exists_net (ans : Tst → W → Prop) {d : ℕ} (hd : 1 ≤ d)
    (hvc : (univ.image (diffSet ans)).vcDim ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ β ∈ FiniteMinimax.simplex Tst, ∃ N : Finset Tst,
      N.card ≤ Nat.floor ((2 * (d : ℝ) / ε) * Real.log (11 / ε)) ∧
      ∀ w w', (∀ τ ∈ N, ans τ w ↔ ans τ w') →
        ∑ τ, (if (ans τ w ↔ ans τ w') then 0 else β τ) ≤ ε := by
  intro β hβ
  obtain ⟨N, hN, hnet⟩ := Finset.exists_finset_isEpsNet_le hβ.1 hβ.2 hd hvc hε0 hε1
  refine ⟨N, hN, fun w w' hagree => ?_⟩
  by_contra hcon
  push Not at hcon
  have hsum : ∑ τ ∈ diffSet ans (w, w'), β τ = ∑ τ, (if (ans τ w ↔ ans τ w') then 0 else β τ) := by
    rw [diffSet, sum_filter]
    exact sum_congr rfl fun τ _ => by by_cases h : (ans τ w ↔ ans τ w') <;> simp [h]
  obtain ⟨τ, hτ⟩ := Finset.isEpsNet_iff.1 hnet (diffSet ans (w, w'))
    (mem_image_of_mem _ (mem_univ _))
    (by rw [hsum]; exact hcon.le)
  obtain ⟨hτN, hτD⟩ := mem_inter.1 hτ
  exact (mem_filter.1 hτD).2 (hagree τ hτN)

end P0158
