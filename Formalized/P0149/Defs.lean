module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Grids of sums and single-subspace localized packing

The statement of Terry and Wolf uses one subgroup for a given translate. We describe a
collection of cosets by its union, counting the points whose coset passes the test.
-/

@[expose] public section

namespace P0149

/-- The ambient vector space in dimension `n`. -/
abbrev V (p n : ℕ) := Fin n → ZMod p

section Grid

variable {G : Type*} [AddCommGroup G] {A : Set G} {k : ℕ}

/-- The translates of `A` realize every subset of a square grid of sums of side `k`. -/
def Shatters (A : Set G) (k : ℕ) : Prop :=
  ∃ a b : Fin k → G, ∀ I : Set (Fin k × Fin k), ∃ c : G,
    ∀ i j, a i + b j + c ∈ A ↔ (i, j) ∈ I

/-- The nonconstant sets are exactly those shattering a one-point grid. -/
theorem shatters_one_iff : Shatters A 1 ↔ A.Nonempty ∧ Aᶜ.Nonempty := by
  constructor
  · rintro ⟨a, b, h⟩
    obtain ⟨c, hc⟩ := h Set.univ
    obtain ⟨d, hd⟩ := h ∅
    exact ⟨⟨_, (hc 0 0).2 trivial⟩, ⟨_, fun h => (hd 0 0).1 h⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨0, 0, fun I => ?_⟩
    by_cases h : ((0, 0) : Fin 1 × Fin 1) ∈ I
    · exact ⟨x, fun i j => by simp [Subsingleton.elim i 0, Subsingleton.elim j 0, hx, h]⟩
    · have hy' : y ∉ A := hy
      exact ⟨y, fun i j => by simp [Subsingleton.elim i 0, Subsingleton.elim j 0, hy', h]⟩

end Grid

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G]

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

end P0149
