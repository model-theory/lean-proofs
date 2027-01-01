module

public import Formalized.P0069.Full.Pfaffian
import Formalized.Common.OMinimalCells

/-!
# Integrals in structures that are closed under the addition of Rolle leaves

In `Formalized.P0069.Full.Pfaffian` an o-minimal structure is a family of sets. This file states the
first part of Theorem 1.4 for structures in the sense of model theory, which are given by a language
(`P0069.definable_fracIntegral_of_isPfaffianClosed`).
-/

@[expose] public section

open FirstOrder Set

universe u v

/-- A structure on the real numbers is **Pfaffian closed** if it is closed under the addition of
Rolle leaves. This means the following. Let `U ⊆ ℝ ^ n` be an open set, and let `a : U → ℝ ^ n` be a
continuously differentiable function without zeros whose graph is definable with parameters. Then
all Rolle leaves of the differential form `a 0 * dx 0 + ⋯ + a (n - 1) * dx (n - 1)` on `U` are
definable with parameters. -/
def FirstOrder.Language.IsPfaffianClosed (L : Language) [L.Structure ℝ] : Prop :=
  ∀ (n : ℕ) (U : Set (Fin n → ℝ)) (a : (Fin n → ℝ) → Fin n → ℝ) (S : Set (Fin n → ℝ)),
    IsOpen U → ContDiffOn ℝ 1 a U → (∀ x ∈ U, a x ≠ 0) →
    (univ : Set ℝ).Definable L {v : Fin n ⊕ Fin n → ℝ |
      (fun i => v (.inl i)) ∈ U ∧ (fun i => v (.inr i)) = a fun i => v (.inl i)} →
    Real.IsRolleLeaf U a S → (univ : Set ℝ).Definable L S

namespace P0069

/-- **Theorem 1.4, first part, for languages.** Let `L` be an o-minimal expansion of the field of
real numbers that is Pfaffian closed, and let `f` be a continuous function on `[0, 1]` that is
definable with parameters. Then for every integer `k ≥ 1` the fractional integral of order `k` of
`f` is definable with parameters. -/
theorem definable_fracIntegral_of_isPfaffianClosed {L : Language.{u, v}} [L.IsOrdered]
    [L.Structure ℝ] [L.OrderedStructure ℝ] (hO : L.IsOMinimal ℝ)
    (hadd : (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 + v 1 = v 2})
    (hmul : (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 * v 1 = v 2}) (hP : L.IsPfaffianClosed)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfd : (univ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = f (v 0)})
    {k : ℕ} (hk : 1 ≤ k) : (univ : Set ℝ).Definable L
      {v : Fin 2 → ℝ | v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = fracIntegral k f (v 0)} := by
  have hlt : (univ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 0 < v 1} :=
    Language.definableOver_iff_definable.1 (by fun_prop)
  let D : Real.OMinimalStructure := ⟨_, hO.isOMinimalCollection hlt
    (hadd.mono (empty_subset _)) (hmul.mono (empty_subset _))⟩
  have hD {n : ℕ} (A : Set (Fin n → ℝ)) : D.IsDefinable A ↔ (univ : Set ℝ).Definable L A := Iff.rfl
  have hDP : D.IsPfaffianClosed := by
    intro n U a S hU hUd ha had ha0 hS
    refine (hD _).2 (hP n U a S hU ha ha0 ?_ hS)
    -- the graph of `a` is an intersection of sets that are given by the graphs of its coordinates
    let σ (i : Fin n) : Fin (n + 1) → Fin n ⊕ Fin n := Fin.lastCases (.inr i) .inl
    have h1 (i : Fin n) : (univ : Set ℝ).Definable L {v : Fin n ⊕ Fin n → ℝ |
        (fun i => v (.inl i)) ∈ U ∧ v (.inr i) = a (fun i => v (.inl i)) i} := by
      refine Eq.mp (congrArg _ (Set.ext fun v => ?_))
        (((hD _).1 (had.2 i)).preimage_comp (σ i))
      have h2 : Fin.init (v ∘ σ i) = fun i => v (.inl i) :=
        funext fun j => by simp [Fin.init, σ]
      have h3 : (v ∘ σ i) (Fin.last n) = v (.inr i) := by simp [σ]
      simp only [mem_preimage, mem_ofPred_eq, h2, h3]
    refine Eq.mp (congrArg _ (Set.ext fun v => ?_)) ((((hD _).1 hUd).preimage_comp Sum.inl).inter
      (definable_biInter_finset h1 Finset.univ))
    simp only [mem_inter_iff, mem_preimage, mem_iInter, mem_ofPred_eq, Finset.mem_univ,
      forall_true_left]
    exact ⟨fun h => ⟨h.1, funext fun i => (h.2 i).2⟩,
      fun h => ⟨h.1, fun i => ⟨h.1, congrFun h.2 i⟩⟩⟩
  exact definable_fracIntegral D D ⟨⟨le_rfl, hDP⟩, fun D' h => h.1⟩ hf hfd hk

end P0069
