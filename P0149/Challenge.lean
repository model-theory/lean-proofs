module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Single-subspace localized packing at VC₂ dimension one

C. Terry and J. Wolf, arXiv:2611.01101v1, Conjecture 1.5, ask for the conclusion of
Theorem 1.4 with polynomially many representatives and a constant inside the squared
logarithm in the codimension bound. G. Jagiella, *Single-subspace localized packing at
VC₂ dimension one*, Theorem 1.2, gives a negative answer for every `k ≥ 2`.

Both sources take `p` to be an odd prime. The statements here also hold for `p = 2`.
We prove the consequence of Theorem 1.2 that refutes the conjecture. Its asymptotic
estimate for all sufficiently small errors is outside the scope of this file.
-/

@[expose] public section

open scoped Pointwise symmDiff

namespace P0149

/-- The ambient vector space in dimension `n` over the field with `p` elements. -/
abbrev V (p n : ℕ) := Fin n → ZMod p

/-- VC₂-dimension at least `k` in Terry and Wolf, Definition 2.5. The translates of
`A` realize every subset of a square grid of sums of side `k`. -/
def Shatters {G : Type*} [AddCommGroup G] (A : Set G) (k : ℕ) : Prop :=
  ∃ a b : Fin k → G, ∀ I : Set (Fin k × Fin k), ∃ c : G,
    ∀ i j, a i + b j + c ∈ A ↔ (i, j) ∈ I

/-! ### Families of cosets as in Terry and Wolf, Theorem 1.4

`z +ᵥ (H : Set G)` is the coset of `H` through `z`. We use the corresponding subspace to
compute the codimension of the additive subgroup. The family `Ω` can depend on `x`,
and the matching representative can depend on the individual coset `K`.
-/

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G]

/-- The translate `A - x`. -/
def translate (A : Set G) (x : G) : Set G := (fun a => a - x) '' A

/-- A positive number of representatives, one subgroup per translate, and a family of
cosets of that subgroup satisfying the coverage and local disagreement inequalities. -/
def CosetPacking (p : ℕ) [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G]
    (A : Set G) (ε R D : ℝ) : Prop :=
  ∃ (r : ℕ) (g : Fin r → G), 1 ≤ r ∧ (r : ℝ) ≤ R ∧
    ∀ x : G, ∃ (H : AddSubgroup G) (Ω : Set (Set G)),
      (Module.finrank (ZMod p) (G ⧸ AddSubgroup.toZModSubmodule p H) : ℝ) ≤ D ∧
      (1 - ε) * (Nat.card G : ℝ) ≤ Nat.card (⋃₀ Ω) ∧
      ∀ K ∈ Ω, (∃ z : G, K = z +ᵥ (H : Set G)) ∧
        ∃ i, (Nat.card ↥((translate A x ∆ translate A (g i)) ∩ K) : ℝ) < ε * Nat.card K

/-- Conjecture 1.5 in terms of an actual collection of cosets of a subgroup. -/
def CosetConjecture (p k : ℕ) [Fact p.Prime] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ, ∀ n ≥ N,
    ∀ A : Set (V p n), ¬ Shatters A k →
      CosetPacking p A ε (C * ε ^ (-C)) ((Real.logb p (C / ε)) ^ 2)

/-! ### Counting points in all good cosets

The proof works with the union of all the cosets passing the local test. We prove
the equivalence with the preceding formulation for every finite ambient space.
-/

/-- The number of disagreements on the coset `z + H` of the translates `A - x` and `A - g`. -/
noncomputable def errors (A : Set G) (H : Submodule (ZMod p) G) (x g z : G) : ℕ :=
  Nat.card {h : H // ¬ (z + (h : G) + x ∈ A ↔ z + (h : G) + g ∈ A)}

/-- The union of all cosets where at least one of the representatives works. -/
def covered {r : ℕ} (A : Set G) (ε : ℝ) (g : Fin r → G) (x : G) (H : Submodule (ZMod p) G) :
    Set G := {z | ∃ i, (errors A H x (g i) z : ℝ) < ε * Nat.card H}

/-- The representatives are fixed before the translate `x`. The subspace can depend on `x`. -/
def HasPacking (p : ℕ) [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G]
    (A : Set G) (ε R D : ℝ) : Prop :=
  ∃ (r : ℕ) (g : Fin r → G), (r : ℝ) ≤ R ∧ ∀ x : G, ∃ H : Submodule (ZMod p) G,
    (Module.finrank (ZMod p) (G ⧸ H) : ℝ) ≤ D ∧
      (1 - ε) * (Nat.card G : ℝ) ≤ Nat.card (covered A ε g x H)

/-- Terry and Wolf's Conjecture 1.5, with the codimension bound read as the square of a
logarithm. The threshold dimension may depend on `ε`. -/
def PackingConjecture (p k : ℕ) [Fact p.Prime] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ, ∀ n ≥ N,
    ∀ A : Set (V p n), ¬ Shatters A k →
      HasPacking p A ε (C * ε ^ (-C)) ((Real.logb p (C / ε)) ^ 2)

/-! ### The answer and the comparison of the two formulations -/

namespace Statement

/-- In the formulation with a family of cosets, the conjecture holds exactly for
a grid of side one. This includes the elementary positive case. -/
theorem answer (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    CosetConjecture p k ↔ k = 1 := by
  sorry

/-- The negative answer for every grid side at least two, using all good cosets. -/
theorem not_packing (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) :
    ¬ PackingConjecture p k := by
  sorry

/-- For each constant in the logarithm there is one error tolerance that defeats
every finite bound on the number of representatives. The dimension threshold may
depend on that bound. -/
theorem lower_bound (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ A : Set (V p n),
      ¬ Shatters A k ∧ ¬ HasPacking p A ε R ((Real.logb p (C / ε)) ^ 2) := by
  sorry

/-- Translating a point within its coset preserves coverage. -/
theorem mem_covered_add (A : Set G) (H : Submodule (ZMod p) G) {r : ℕ} (g : Fin r → G)
    (x z : G) (ε : ℝ) (u : H) :
    z + (u : G) ∈ covered A ε g x H ↔ z ∈ covered A ε g x H := by
  sorry

/-- On finite vector spaces, counting covered points and choosing good cosets are
equivalent at the same bounds. Positive coverage forces at least one representative. -/
theorem hasPacking_iff_cosetPacking [Finite G] (A : Set G) {ε R D : ℝ} (hε : ε < 1) :
    HasPacking p A ε R D ↔ CosetPacking p A ε R D := by
  sorry

end Statement

end P0149
