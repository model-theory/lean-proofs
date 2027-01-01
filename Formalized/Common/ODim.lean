module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The dimension of a definable subset of `ℝ ^ n`

The *o-minimal dimension* `oDim S` of a set `S ⊆ ℝ ^ n` is the largest number `d` such that some
projection of `S` to `d` coordinates has nonempty interior. This is the usual definition for sets
that are definable in an o-minimal structure on `ℝ`. The empty set has the dimension `0` here.
-/

@[expose] public section

open Set

/-- The largest number of coordinates such that the projection of `S` to these coordinates has
nonempty interior. For definable sets in o-minimal structures this is the dimension of `S`. -/
noncomputable def oDim {n : ℕ} (S : Set (Fin n → ℝ)) : ℕ :=
  sSup {d | ∃ σ : Fin d → Fin n, Function.Injective σ ∧
    (interior ((fun x : Fin n → ℝ ↦ x ∘ σ) '' S)).Nonempty}

variable {n : ℕ} {S T : Set (Fin n → ℝ)}

theorem bddAbove_oDim (S : Set (Fin n → ℝ)) :
    BddAbove {d | ∃ σ : Fin d → Fin n, Function.Injective σ ∧
      (interior ((fun x : Fin n → ℝ ↦ x ∘ σ) '' S)).Nonempty} :=
  ⟨n, by rintro d ⟨σ, hσ, -⟩; simpa using Fintype.card_le_of_injective σ hσ⟩

theorem le_oDim {d : ℕ} (σ : Fin d → Fin n) (hσ : Function.Injective σ)
    (h : (interior ((fun x : Fin n → ℝ ↦ x ∘ σ) '' S)).Nonempty) : d ≤ oDim S :=
  le_csSup (bddAbove_oDim S) ⟨σ, hσ, h⟩

theorem oDim_le_of_forall {k : ℕ} (h : ∀ (d : ℕ) (σ : Fin d → Fin n), Function.Injective σ →
    (interior ((fun x : Fin n → ℝ ↦ x ∘ σ) '' S)).Nonempty → d ≤ k) : oDim S ≤ k := by
  refine csSup_le' ?_
  rintro d ⟨σ, hσ, hi⟩
  exact h d σ hσ hi

theorem oDim_le (S : Set (Fin n → ℝ)) : oDim S ≤ n :=
  oDim_le_of_forall fun d σ hσ _ ↦ by simpa using Fintype.card_le_of_injective σ hσ

theorem oDim_mono (h : S ⊆ T) : oDim S ≤ oDim T :=
  oDim_le_of_forall fun _ σ hσ hi ↦ le_oDim σ hσ (hi.mono (interior_mono (image_mono h)))

/-- A set with nonempty interior has the dimension of the whole space. -/
theorem oDim_eq_of_interior_nonempty (h : (interior S).Nonempty) : oDim S = n :=
  (oDim_le S).antisymm (le_oDim id Function.injective_id (by simpa using h))

@[simp]
theorem oDim_univ : oDim (univ : Set (Fin n → ℝ)) = n :=
  oDim_eq_of_interior_nonempty (by simp)

/-- Finite sets have dimension `0`. -/
theorem oDim_eq_zero_of_finite (h : S.Finite) : oDim S = 0 := by
  refine Nat.le_zero.1 (oDim_le_of_forall fun d σ _ hi ↦ ?_)
  rcases d with _ | d
  · exact le_rfl
  · have := Module.punctured_nhds_neBot ℝ (Fin (d + 1) → ℝ) hi.some
    exact absurd ((h.image _).subset interior_subset)
      (infinite_of_mem_nhds hi.some (isOpen_interior.mem_nhds hi.some_mem))
