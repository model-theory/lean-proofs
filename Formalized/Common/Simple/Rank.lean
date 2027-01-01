module

public import Formalized.Common.Simple.Regular

/-!
# Finite SU-rank for sets of elements

Let `𝕄` be a monster model of a simple theory. The type of a set `U` over a small set `A` has
SU-rank at least `n` if there is a chain `A = D₀ ⊆ D₁ ⊆ … ⊆ Dₙ` of small sets such that the type of
`U` over `Dᵢ₊₁` forks over `Dᵢ`, for all `i < n`.

* `FirstOrder.Language.ForkRankGE`: this notion.
* `FirstOrder.Language.ForkRankGE.union`: the Lascar inequality `SU(PQ/A) ≤ SU(P/A) + SU(Q/AP)` for
  finite ranks.
* `FirstOrder.Language.isRegularSet_of_not_forkRankGE_two`: types of SU-rank one are regular.
* `FirstOrder.Language.not_forkIndep_of_not_forkRankGE_two`: if `P` and `Q` are independent over `A`
  and not algebraic over `A`, and `P ∪ Q` has rank at most one over `B ⊇ A`, then the type of
  `P ∪ Q` over `B` forks over `A`.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A B D P Q U : Set 𝕄} {m n : ℕ}

variable (L) in
/-- The type of the set `U` over `A` has **SU-rank at least `n`**: there is a chain of `n` small
sets above `A` such that the type of `U` forks in every step. In the usual definition one considers
all forking extensions of the type of `U` over `A`. They are the types of conjugates of `U` over
`A`, so after an automorphism over `A` they are types of `U`. -/
def ForkRankGE (κ : Cardinal.{w}) : ℕ → Set 𝕄 → Set 𝕄 → Prop
  | 0, _, _ => True
  | n + 1, U, A => ∃ D : Set 𝕄, SmallerThan κ D ∧ A ⊆ D ∧ ¬ L.ForkIndep A U D ∧ ForkRankGE κ n U D

variable {κ : Cardinal.{w}}

namespace ForkRankGE

theorem of_succ (h : L.ForkRankGE κ (n + 1) U A) : L.ForkRankGE κ n U A := by
  induction n generalizing A with
  | zero => trivial
  | succ n ih =>
    obtain ⟨D, hD, hAD, hf, h⟩ := h
    exact ⟨D, hD, hAD, hf, ih h⟩

theorem of_le (h : L.ForkRankGE κ n U A) (hm : m ≤ n) : L.ForkRankGE κ m U A := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- Conjugate sets have the same rank. -/
theorem image (h : L.ForkRankGE κ n U A) {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes A) :
    L.ForkRankGE κ n (σ '' U) A := by
  suffices H : ∀ B : Set 𝕄, L.ForkRankGE κ n U B → L.ForkRankGE κ n (σ '' U) (σ '' B) by
    simpa only [hσ.image_eq] using H A h
  clear h hσ
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    rintro B ⟨D, hD, hBD, hf, h⟩
    refine ⟨σ '' D, inferInstance, image_mono hBD, fun h' => hf ?_, ih D h⟩
    have := h'.image forkSmall_isInvariant σ.symm
    rwa [Equiv.symm_image_image, Equiv.symm_image_image, Equiv.symm_image_image] at this

theorem image_iff {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes A) :
    L.ForkRankGE κ n (σ '' U) A ↔ L.ForkRankGE κ n U A := by
  refine ⟨fun h => ?_, fun h => h.image hσ⟩
  have := h.image hσ.symm
  rwa [Equiv.symm_image_image] at this

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ A]
  [SmallerThan κ B] [SmallerThan κ P] [SmallerThan κ Q] [SmallerThan κ U]

include κ

omit [IsSimpleIn L 𝕄] [SmallerThan κ P] [SmallerThan κ Q] in
/-- The rank does not increase if the base becomes larger. -/
theorem mono (h : L.ForkRankGE κ n U B) (hAB : A ⊆ B) : L.ForkRankGE κ n U A := by
  rcases n with _ | n
  · trivial
  · obtain ⟨D, hD, hBD, hf, h⟩ := h
    exact ⟨D, hD, hAB.trans hBD, fun h' => hf (by indep only [h', hAB, hBD]), h⟩

/-- **The Lascar inequality** for finite ranks: if the type of `P` over `A` has rank at most `m`,
and the type of `Q` over `A ∪ P` has rank at most `n`, then the type of `P ∪ Q` over `A` has rank at
most `m + n`. -/
theorem union (h : L.ForkRankGE κ (m + n + 1) (P ∪ Q) A) :
    L.ForkRankGE κ (m + 1) P A ∨ L.ForkRankGE κ (n + 1) Q (A ∪ P) := by
  induction hs : m + n generalizing m n A with
  | zero =>
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    obtain ⟨D, hD, hAD, hf, -⟩ := h
    by_cases hP : L.ForkIndep A P D
    · exact .inr ⟨D ∪ P, inferInstance, union_subset_union_left P hAD,
        fun h' => hf (by indep only [hP, h', hAD]), trivial⟩
    · exact .inl ⟨D, hD, hAD, hP, trivial⟩
  | succ s ih =>
    obtain ⟨D, hD, hAD, hf, h⟩ := h
    by_cases hP : L.ForkIndep A P D
    · have hQ : ¬ L.ForkIndep (A ∪ P) Q (D ∪ P) := fun h' => hf (by indep only [hP, h', hAD])
      rcases n with _ | n
      · exact .inr ⟨D ∪ P, inferInstance, union_subset_union_left P hAD, hQ, trivial⟩
      · rcases ih (m := m) (n := n) (A := D) h (by omega) with h' | h'
        · exact .inl (h'.mono hAD)
        · exact .inr ⟨D ∪ P, inferInstance, union_subset_union_left P hAD, hQ, h'⟩
    · rcases m with _ | m
      · exact .inl ⟨D, hD, hAD, hP, trivial⟩
      · rcases ih (m := m) (n := n) (A := D) (by convert h using 1; omega) (by omega) with h' | h'
        · exact .inl ⟨D, hD, hAD, hP, h'⟩
        · exact .inr (h'.mono (union_subset_union_left P hAD))

end ForkRankGE

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ A]
  [SmallerThan κ B] [SmallerThan κ P] [SmallerThan κ Q] [SmallerThan κ U]

include κ

omit [IsSimpleIn L 𝕄] in
/-- The rank is at least one if and only if the set is not independent from itself. -/
theorem forkRankGE_one_iff : L.ForkRankGE κ 1 U A ↔ ¬ L.ForkIndep A U U :=
  ⟨fun ⟨_, _, _, hf, _⟩ h => hf h.of_self, fun h => ⟨A ∪ U, inferInstance, subset_union_left,
    fun h' => h (h'.mono_right subset_union_right), trivial⟩⟩

omit [SmallerThan κ A] in
/-- Types of SU-rank one are regular. -/
theorem isRegularSet_of_not_forkRankGE_two (h₁ : ¬ L.ForkIndep A U U)
    (h₂ : ¬ L.ForkRankGE κ 2 U A) : L.IsRegularSet κ A U := by
  refine ⟨h₁, fun D hD hAD τ hτ _ hf => ?_⟩
  by_contra h
  exact h₂ ((ForkRankGE.image_iff hτ).1 ⟨D, hD, hAD, hf, D ∪ U, inferInstance, subset_union_left,
    fun h' => h (by indep only [h']), trivial⟩)

/-- Let `P` and `Q` be independent over `A` and not algebraic over `A`. If the type of `P ∪ Q` over
`B ⊇ A` has rank at most one, then it forks over `A`. -/
theorem not_forkIndep_of_not_forkRankGE_two (hPQ : L.ForkIndep A P Q) (hP : ¬ L.ForkIndep A P P)
    (hQ : ¬ L.ForkIndep A Q Q) (hAB : A ⊆ B) (h : ¬ L.ForkRankGE κ 2 (P ∪ Q) B) :
    ¬ L.ForkIndep A (P ∪ Q) B := by
  intro h'
  refine h ⟨B ∪ P, inferInstance, subset_union_left, fun h₁ => hP ?_, B ∪ P ∪ Q, inferInstance,
    subset_union_left, fun h₁ => hQ ?_, trivial⟩
  · indep only [h₁, h', hAB]
  · indep only [h₁, h', hPQ, hAB]

/-- Let `P` and `Q` have rank at most one over `A` and let them not be independent over `A`. If
`P ∪ Q` is not algebraic over `B ⊇ A`, then it is independent from `B` over `A`. -/
theorem forkIndep_union_of_not_forkIndep (hPQ : ¬ L.ForkIndep A P Q) (hP : ¬ L.ForkRankGE κ 2 P A)
    (hQ : ¬ L.ForkRankGE κ 2 Q A) (hAB : A ⊆ B) (h : ¬ L.ForkIndep B (P ∪ Q) (P ∪ Q)) :
    L.ForkIndep A (P ∪ Q) B := by
  by_contra hno
  -- a set of rank one that depends on `D` over `A` is algebraic over `D`
  have key {U D D' : Set 𝕄} [SmallerThan κ D] [SmallerThan κ D'] (hU : ¬ L.ForkRankGE κ 2 U A)
      (hAD : A ⊆ D) (hD : ¬ L.ForkIndep A U D) : L.ForkIndep D U D' := by
    by_contra h'
    exact hU ⟨D, inferInstance, hAD, hD, D ∪ D', inferInstance, subset_union_left,
      fun h₁ => h' (h₁.mono_right subset_union_right), trivial⟩
  have hP' : ¬ L.ForkIndep A P B := fun h₁ => hno (by
    have h₂ : L.ForkIndep (A ∪ P) Q B := key hQ subset_union_left fun h₂ => hPQ (by
      indep only [h₂])
    indep only [h₁, h₂])
  have hQ' : ¬ L.ForkIndep A Q B := fun h₁ => hno (by
    have h₂ : L.ForkIndep (A ∪ Q) P B := key hP subset_union_left fun h₂ => hPQ (by
      indep only [h₂])
    indep only [h₁, h₂])
  have h₁ : L.ForkIndep B P (P ∪ Q) := key hP hAB hP'
  have h₂ : L.ForkIndep B Q (P ∪ Q) := key hQ hAB hQ'
  exact h (by indep only [h₁, h₂])

end FirstOrder.Language
