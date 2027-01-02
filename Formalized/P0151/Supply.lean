module

public import Formalized.P0151.Uniform
public import Formalized.P0151.LocalModel
public import Formalized.P0151.Overlap

/-!
# Prime shifts on reduced residue classes

For a fixed `q`, enlarge it to `q * R` for the approximation of the von Mangoldt sum.
The extra factor is coprime to `q`, so the estimates on progressions apply. The resulting
cyclic group can be arbitrarily large, and works for every reduced class modulo `q`.
-/

@[expose] public section

namespace P0151
open Filter

/-- Add only those small primes still missing in the fixed modulus. -/
lemma extend_modulus (W q : ℕ) :
    ∃ R : ℕ, 0 < R ∧ Nat.Coprime q R ∧ ContainsSmallPrimes W (q * R) := by
  let S := (Finset.range (W + 1)).filter (fun p => p.Prime ∧ ¬p ∣ q)
  refine ⟨∏ p ∈ S, p, ?_, ?_, ?_⟩
  · exact Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.1.pos)
  · refine Nat.Coprime.prod_right (fun p hp => ?_)
    obtain ⟨_, h, hd⟩ := Finset.mem_filter.mp hp
    exact (h.coprime_iff_not_dvd.mpr hd).symm
  · intro p hp hle
    by_cases h : p ∣ q
    · exact dvd_mul_of_dvd_left h _
    have hm : p ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hp, h⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t => t) hm) _

/-- The overlap estimate holds in all reduced residue classes simultaneously.
The modulus q may already be fixed by the arithmetic exclusions. -/
theorem supply {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1)
    {w q : ℕ} (hq : 0 < q) (hw : 8 ≤ ε * w) (hs : ContainsSmallPrimes w q) (B : ℕ) :
    ∃ (M : ℕ) (_hn : NeZero M), B < q * M ∧
      ∀ r : ℕ, Nat.Coprime r q → Overlap (M := M) q r ε := by
  obtain ⟨W, hW⟩ := uniform_primes q (show 0 < ε / (8 * (q : ℝ)) by positivity)
  obtain ⟨R, hR, hc, hsm⟩ := extend_modulus W q
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hW (q * R) (Nat.mul_pos hq hR) hsm)
  let M := R * (B + T + 1)
  have hM : 0 < M := by unfold M; positivity
  have hlo : B + T + 1 ≤ q * M :=
    (Nat.le_mul_of_pos_left _ hR).trans (Nat.le_mul_of_pos_left M hq)
  have hd : R ∣ M := dvd_mul_right _ _
  let : NeZero M := ⟨hM.ne'⟩
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨a, ha, hp, hf⟩ := hT (q * M) (by omega) (Nat.mul_dvd_mul_left q hd)
  refine ⟨M, inferInstance, by omega, fun r hr => ?_⟩
  exact overlap_of_local_model hε a ha hp (local_model hε he hw hs hr hc hd a hf)

end P0151
