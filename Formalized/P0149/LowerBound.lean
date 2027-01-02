module

public import Formalized.P0149.Coverage
public import Formalized.P0149.Expansion
public import Formalized.P0149.Parameters

/-!
# A lower bound uniform in the number of representatives

After fixing the logarithmic constant, we choose one error tolerance. For each
bound on the number of representatives, all sufficiently large dimensions then
admit a counterexample, with the dimension threshold allowed to depend on the bound.
-/

@[expose] public section

open Module

namespace P0149

theorem lower_bound (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ A : Set (V p n),
      ¬ Shatters A k ∧ ¬ HasPacking p A ε R ((Real.logb p (C / ε)) ^ 2) := by
  obtain ⟨c, K, m, hK, hm, hε, hlt, hlog⟩ := choose_parameters p hC
  let ε := ((p : ℝ) ^ m)⁻¹ / 4
  refine ⟨ε, hε, hlt, fun R => ?_⟩
  obtain ⟨s, hs⟩ := exists_nat_gt R
  let b := m + c + 1
  let r := 3 * m + 6 + 2 * ((m - 1) * b)
  let u := m + r + (b + 2) + 1
  let w := (m + 1) * b * (b + 1) + (b + 2)
  refine ⟨s + u + w, fun n hn => ?_⟩
  have hy := dim_V p m
  have hn' := dim_V p n
  obtain ⟨B, hr, hb⟩ := choose_polar p (V p n) (V p m) (b := b) (r := r)
    (by rw [hy, hn']; exact le_trans (by omega : u ≤ s + u + w) hn)
    (by rw [hy, hn']; exact le_trans (by omega : w ≤ s + u + w) hn)
  refine ⟨_, not_shatters_quad B 0 hk, ?_⟩
  rintro ⟨t, g, ht, hpack⟩
  have ht' : t < s := by exact_mod_cast ht.trans_lt hs
  obtain ⟨x, ℓ, hx, hg⟩ := exists_separator (p := p) g (by rw [hn']; omega)
  obtain ⟨H, hd, hc⟩ := hpack x
  have hd' : finrank (ZMod p) (V p n ⧸ H) < (m - 1) * b := by
    exact_mod_cast hd.trans_lt hlog
  refine hc.not_gt ?_
  have h := deficit B 0 (c := c) hr (by rw [hy]; exact hb)
    (by rw [hy]; exact hm) hK g x ℓ hx hg H (by rw [hy]; exact hd')
    (by rw [hy]; unfold r; omega)
  rw [hy] at h
  exact h

end P0149
