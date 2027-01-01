module

public import Formalized.P0153.Defs

/-!
# P0153: a pattern that occurs in every monadically independent class

In a monadically independent class one formula with colours defines all finite graphs. We use this
only for the graphs whose vertices are the numbers `i < k` and all sets `I` of such numbers, where
`i` and `I` are adjacent if `i ∈ I`. So in some structure of the class there are elements `a i` and
`b I` such that the formula is true for `a i` and `b I`, in one of the two orders, if and only if
`i ∈ I` (`P0153.MonadicallyIndependent.exists_pattern`). To show that a class is monadically
dependent, it is enough to show that this is impossible for some number `k`.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

namespace P0153

/-- There is a finite graph with vertices `a i` for all `i < k` and `b I` for all sets `I` of
numbers `i < k`, which are different from each other, such that `a i` and `b I` are adjacent if and
only if `i ∈ I`. -/
theorem exists_subsetGraph (k : ℕ) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (a : Fin k → Fin m) (b : Set (Fin k) → Fin m),
      Function.Injective a ∧ Function.Injective b ∧ (∀ i I, a i ≠ b I) ∧
        ∀ i I, H.Adj (a i) (b I) ↔ i ∈ I := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin k ⊕ Set (Fin k))
  refine ⟨m, SimpleGraph.fromRel fun x y => ∃ i I, x = e (.inl i) ∧ y = e (.inr I) ∧ i ∈ I,
    e ∘ .inl, e ∘ .inr, e.injective.comp Sum.inl_injective, e.injective.comp Sum.inr_injective,
    fun i I h => Sum.inl_ne_inr (e.injective h), fun i I => ?_⟩
  simp [SimpleGraph.fromRel_adj]

/-- Let `C` be a monadically independent class. Then there is a formula `θ(x, y)` with colours such
that for every `k` there are a structure in `C`, an interpretation of the colours, and different
elements `a i` for `i < k` and `b I` for all sets `I` of numbers `i < k` with the following
property: `θ(a i, b I)` or `θ(b I, a i)` is true if and only if `i ∈ I`. -/
theorem MonadicallyIndependent.exists_pattern {L : Language.{u, v}}
    {C : Set (CategoryTheory.Bundled.{w} L.Structure)} (hC : MonadicallyIndependent C) :
    ∃ (n : ℕ) (θ : (L.sum (colours (Fin n))).Formula (Fin 2)), ∀ k : ℕ, ∃ M ∈ C,
      ∃ (σ : Fin n → Set M) (a : Fin k → M) (b : Set (Fin k) → M),
        Function.Injective a ∧ Function.Injective b ∧
          ∀ i I, (Evaluates θ σ ![a i, b I] ∨ Evaluates θ σ ![b I, a i]) ↔ i ∈ I := by
  obtain ⟨n, θ, h⟩ := hC
  refine ⟨n, θ, fun k => ?_⟩
  obtain ⟨m, H, a, b, ha, hb, hab, hH⟩ := exists_subsetGraph k
  obtain ⟨M, hM, σ, f, hf⟩ := h m H
  exact ⟨M, hM, σ, f ∘ a, f ∘ b, f.injective.comp ha, f.injective.comp hb, fun i I =>
    (hf _ _ (hab i I)).symm.trans (hH i I)⟩

end P0153
