module

public import Formalized.P0149

/-!
# Single-subspace localized packing at VC₂ dimension one

The definitions occur in `Formalized.P0149.Defs` and `Formalized.P0149.Original`.
The equivalence proved in the latter converts the answer to the formulation
with a family of cosets.
-/

@[expose] public section

namespace P0149

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G]

namespace Statement

/-- In the formulation with a family of cosets, the conjecture holds exactly for
a grid of side one. This includes the elementary positive case. -/
theorem answer (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    CosetConjecture p k ↔ k = 1 :=
  (_root_.P0149.packingConjecture_iff_cosetConjecture p k).symm.trans (_root_.P0149.answer p k hk)

/-- The negative answer for every grid side at least two, using all good cosets. -/
theorem not_packing (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) :
    ¬ PackingConjecture p k :=
  _root_.P0149.not_packing p hk

/-- For each constant in the logarithm there is one error tolerance that defeats
every finite bound on the number of representatives. The dimension threshold may
depend on that bound. -/
theorem lower_bound (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ A : Set (V p n),
      ¬ Shatters A k ∧ ¬ HasPacking p A ε R ((Real.logb p (C / ε)) ^ 2) :=
  _root_.P0149.lower_bound p hk hC

/-- Translating a point within its coset preserves coverage. -/
theorem mem_covered_add (A : Set G) (H : Submodule (ZMod p) G) {r : ℕ} (g : Fin r → G)
    (x z : G) (ε : ℝ) (u : H) :
    z + (u : G) ∈ covered A ε g x H ↔ z ∈ covered A ε g x H :=
  _root_.P0149.mem_covered_add A H g x z ε u

/-- On finite vector spaces, counting covered points and choosing good cosets are
equivalent at the same bounds. Positive coverage forces at least one representative. -/
theorem hasPacking_iff_cosetPacking [Finite G] (A : Set G) {ε R D : ℝ} (hε : ε < 1) :
    HasPacking p A ε R D ↔ CosetPacking p A ε R D :=
  _root_.P0149.hasPacking_iff_cosetPacking A hε

end Statement

end P0149
