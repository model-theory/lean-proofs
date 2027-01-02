module

public import Formalized.P0151.Supply
public import Formalized.P0151.Runs
public import Formalized.P0151.Labels

/-!
# Defining finite sets of pronic numbers

The number of blocks and the density bound are fixed before the modulus. This allows
a single error tolerance for every subsequent choice of congruences. We first enforce
the arithmetic exclusions, then choose a sufficiently large common cyclic group and
obtain the two runs. The ten parameters encode exactly the required labels.
-/

@[expose] public section

namespace P0151

/-- For every k obtain all pronic labels through k using the same ten-parameter formula. -/
theorem has_labels : HasLabels := by
  intro k _
  obtain ⟨K, D, hK, hD, C⟩ := clusters k
  obtain ⟨ε, hε, he, chooseRuns⟩ := exists_two_runs k K hK
  obtain ⟨w, hw'⟩ := exists_nat_gt (8 / ε)
  have hw : 8 ≤ ε * w := by rw [mul_comm]; exact (div_le_iff₀ hε).mp hw'.le
  obtain ⟨q, c, hq, hd, hr, exclude⟩ :=
    prepare k (D * w.factorial) (Nat.mul_pos hD (Nat.factorial_pos _))
  have hDq : D ∣ q := (dvd_mul_right _ _).trans hd
  have hs : ContainsSmallPrimes w q := fun _ hp hle =>
    (Nat.dvd_factorial hp.pos hle).trans ((dvd_mul_left _ _).trans hd)
  obtain ⟨M, hm, hN, hov⟩ := supply hε he hq hw hs (c + k * (k + 1))
  let r (i : Fin (k + 1)) := c + i.val * (i.val + 1)
  obtain ⟨a, b, A, B, f, x, y, ha, hb, _, hx, hy, hg⟩ :=
    chooseRuns (M := M) hq (C.of_dvd hDq) r (fun i => hov _ (hr i.val (Nat.lt_succ_iff.mp i.isLt)))
  exact collect_labels hq hN exclude ha hb hx hy hg

end P0151
