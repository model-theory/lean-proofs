module

public import Formalized.P0092.Basic
public import Formalized.P0092.Stage

/-!
# P0092: the sequence of stages

The construction gives an infinite sequence of good stages, each of which extends the previous one,
and a countable set of terms that is closed under everything that is needed later. The structure
`P0092.Tower` lists the properties of such a sequence. It is constructed in
`Formalized.P0092.Main.Tower`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0092

set_option linter.concreteInstances false

variable [Index]

/-- A sequence of stages `S 0, S 1, …` with maps `π k` from the leaves of `S (k + 1)` to the leaves
of `S k`, a countable set `𝕋` of terms, and two sequences `σ`, `τ` of terms, such that the passage
from `S k` to `S (k + 1)` is a step (`P0092.Step`) for the pair `(σ k, τ k)`, and every pair of
terms in `𝕋` is treated infinitely often. The set `𝕋` contains the parameter `n`, the variable
`v 0`, and the endpoints of all intervals. It is closed under renaming of variables (`rename`). -/
structure Tower where
  /-- The set of all terms that are considered. -/
  𝕋 : Set Term
  /-- The sequence of stages. -/
  S : ℕ → Stage
  /-- The map `π k` takes every leaf of `S (k + 1)` to the leaf of `S k` above it. -/
  π : ℕ → ℕ → ℕ
  /-- The first term of the pair that is treated in the step from `S k` to `S (k + 1)`. -/
  σ : ℕ → Term
  /-- The second term of the pair that is treated in the step from `S k` to `S (k + 1)`. -/
  τ : ℕ → Term
  countable : 𝕋.Countable
  zero : S 0 = Stage.root
  good : ∀ k, (S k).Good
  step : ∀ k, Step 𝕋 (S k) (π k) (S (k + 1)) (σ k) (τ k)
  often : ∀ s ∈ 𝕋, ∀ t ∈ 𝕋, ∀ k₀, ∃ k ≥ k₀, σ k = s ∧ τ k = t
  id_mem : (⟨0, fun n _ => n⟩ : Term) ∈ 𝕋
  var_mem : (⟨1, fun _ v => v 0⟩ : Term) ∈ 𝕋
  lo_mem : ∀ k, ∀ e ∈ (S k).E, (⟨0, fun n _ => (S k).lo e n⟩ : Term) ∈ 𝕋
  hi_mem : ∀ k, ∀ e ∈ (S k).E, (⟨0, fun n _ => (S k).hi e n⟩ : Term) ∈ 𝕋
  rename : ∀ t ∈ 𝕋, ∀ (m : ℕ) (ρ : Fin t.1 → Fin m),
    (⟨m, fun n v => t.2 n (v ∘ ρ)⟩ : Term) ∈ 𝕋

end P0092
