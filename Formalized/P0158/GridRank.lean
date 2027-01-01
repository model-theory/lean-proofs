module

public import Formalized.P0158.Grid

/-!
# Dp-rank at most one from the finite form

`P0158.dpRankLE_completeTheory_of_grid`: let `𝕄` be a nonempty structure and `p(w)` a partial
type. Suppose that for all formulas `χ₁(w; y₁)` and `χ₂(w; y₂)` there are a finite part `p₀` of `p`
and a number `N` such that for all sequences `a` and `b` there are `i < i' < N` and `k < k' < N`
for which no realization `w` of `p₀` satisfies `χ₁(w; aᵢ)`, `¬χ₁(w; aᵢ')`, `χ₂(w; b_k)` and
`¬χ₂(w; b_k')`. Then `p` has dp-rank at most one in the complete theory of `𝕄`.

This is the converse of `P0158.exists_finset_forall_exists_lt`. It is used for the passage to a
countable sublanguage.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language

namespace P0158

variable {L : Language.{u, v}} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄] {l : ℕ}
  {p : Set (L.Formula (Fin l))}

/-- **Dp-rank at most one from the finite form.** -/
theorem dpRankLE_completeTheory_of_grid
    (hgrid : ∀ (k₁ k₂ : ℕ) (χ₁ : L.Formula (Fin l ⊕ Fin k₁)) (χ₂ : L.Formula (Fin l ⊕ Fin k₂)),
      ∃ (p₀ : Finset (L.Formula (Fin l))) (N : ℕ), ↑p₀ ⊆ p ∧
        ∀ (a : ℕ → Fin k₁ → 𝕄) (b : ℕ → Fin k₂ → 𝕄), ∃ i i' k k', i < i' ∧ i' < N ∧ k < k' ∧
          k' < N ∧ ∀ w : Fin l → 𝕄, (∀ χ ∈ p₀, χ.Realize w) → χ₁.Realize (Sum.elim w (a i)) →
            ¬ χ₁.Realize (Sum.elim w (a i')) → χ₂.Realize (Sum.elim w (b k)) →
            χ₂.Realize (Sum.elim w (b k'))) :
    (L.completeTheory 𝕄).DpRankLE p 1 := by
  classical
  intro M _ _ _ m φs b hICT
  obtain ⟨p₀, N, hp₀, hN⟩ := hgrid (m 0) (m 1) (φs 0) (φs 1)
  -- the sentence that says that there is a grid of size `N`
  let Q := {q : (Fin N × Fin N) × (Fin N × Fin N) // q.1.1 < q.1.2 ∧ q.2.1 < q.2.2}
  let sel : Q → Fin 4 → Fin N := fun q => ![q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2]
  let ψN : L.Formula (Fin N × (Fin (m 0) ⊕ Fin (m 1))) := Formula.iInf fun q : Q =>
    (gridFormula (φs 0) (φs 1) p₀).relabel fun x : Fin 4 × (Fin (m 0) ⊕ Fin (m 1)) =>
      (sel q x.1, x.2)
  let S : L.Sentence := Formula.iExs (Fin N × (Fin (m 0) ⊕ Fin (m 1)))
    (ψN.relabel (Sum.inr : _ → Empty ⊕ _))
  have hS : ∀ (M' : Type (max u v)) [L.Structure M'], M' ⊨ S ↔
      ∃ v : Fin N × (Fin (m 0) ⊕ Fin (m 1)) → M', ∀ q : Q,
        (gridFormula (φs 0) (φs 1) p₀).Realize fun x => v (sel q x.1, x.2) := by
    intro M' _
    simp only [Sentence.Realize, S, Formula.realize_iExs, Formula.realize_relabel,
      Sum.elim_comp_inr, ψN, Formula.realize_iInf]
    rfl
  -- the sentence is true in `M`
  have hM : M ⊨ S := by
    rw [hS]
    refine ⟨fun x => Sum.elim (b 0 x.1) (b 1 x.1) x.2, fun q => realize_gridFormula.2 ?_⟩
    obtain ⟨a, hap, ha⟩ := hICT ![(q.1.1.1 : ℕ), (q.1.2.1 : ℕ)]
    refine ⟨a, fun χ hχ => hap χ (hp₀ hχ), (ha 0 (q.1.1.1 : ℕ)).2 rfl, fun h => ?_,
      (ha 1 (q.1.2.1 : ℕ)).2 rfl, fun h => ?_⟩
    · have h' : (q.1.1.2 : ℕ) = q.1.1.1 := (ha 0 (q.1.1.2 : ℕ)).1 h
      exact absurd h' (ne_of_gt (Fin.lt_def.1 q.2.1))
    · have h' : (q.1.2.2 : ℕ) = q.1.2.1 := (ha 1 (q.1.2.2 : ℕ)).1 h
      exact absurd h' (ne_of_gt (Fin.lt_def.1 q.2.2))
  -- hence in `𝕄`
  have h𝕄 : 𝕄 ⊨ S := by
    by_contra hnot
    have hmem : S.not ∈ L.completeTheory 𝕄 := by
      rw [mem_completeTheory]
      exact hnot
    exact (Theory.realize_sentence_of_mem (L.completeTheory 𝕄) hmem : M ⊨ S.not) hM
  obtain ⟨v, hv⟩ := (hS 𝕄).1 h𝕄
  obtain ⟨i, i', k, k', hi, hi', hk, hk', hw⟩ := hN
    (fun i y => if h : i < N then v (⟨i, h⟩, Sum.inl y) else Classical.arbitrary 𝕄)
    (fun i y => if h : i < N then v (⟨i, h⟩, Sum.inr y) else Classical.arbitrary 𝕄)
  obtain ⟨w, h0, h1, h2, h3, h4⟩ := realize_gridFormula.1
    (hv ⟨((⟨i, hi.trans hi'⟩, ⟨i', hi'⟩), (⟨k, hk.trans hk'⟩, ⟨k', hk'⟩)), hi, hk⟩)
  refine h4 ?_
  have := hw w h0 (by simpa [sel, hi.trans hi'] using h1) (by simpa [sel, hi'] using h2)
    (by simpa [sel, hk.trans hk'] using h3)
  simpa [sel, hk'] using this

end P0158
