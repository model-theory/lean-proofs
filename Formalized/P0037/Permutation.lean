module

public import Formalized.P0037.Syndetic

/-!
# Permuting independent copies over a model

Stationarity over a model makes independent copies of one tuple interchangeable.
For a fixed formula there cannot be arbitrarily many positive and negative instances
at such copies, since permuting the parameters would yield a half-graph.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Cardinal Set Filter

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] [Nonempty K] {κ : Cardinal.{w}}
  [BigMonster L κ K] [RegularUncountable κ] {M : Set K} [SmallerThan κ M] [IsModelSet L M]
  {Y D : Set K} [SmallerThan κ Y] {ι : Type w'}

include κ

/-- Nonforking of a singleton over a model implies finite satisfiability there. -/
theorem coheir_one (ht : (L.completeTheory K).IsStable) {x : K}
    (hi : L.ForkIndep M {x} Y) : L.CoheirIndep M {x} Y := by
  obtain ⟨U, hU, hx⟩ := exists_ultrafilter_of_isModelSet L M (fun _ : Unit => x)
  obtain ⟨a, ha⟩ := exists_realizesLimit L U (M ∪ Y)
  have he : range a = {a ()} := (congrArg range (show a = fun _ => a () from
    funext fun y => congrArg a (Subsingleton.elim _ _))).trans range_const
  have hc := ha.coheirIndep hU
  rw [he] at hc
  obtain ⟨σ, hσ, he⟩ := (ha.mono subset_union_left).conjOver hx
  obtain ⟨τ, hτ, hτx⟩ := stationary_one ht ⟨σ, hσ, congr_fun he ()⟩ hc.forkIndep hi
  have h := hc.image_of_fixes coheirSmall_isInvariant (hτ.mono subset_union_left)
  rwa [image_singleton, hτx, (hτ.mono subset_union_right).image_eq] at h

/-- A single automorphism simultaneously sends each copy in one independent family
to the corresponding copy in another. -/
theorem align [Fintype ι] (ht : (L.completeTheory K).IsStable) {σ τ : ι → K ≃[L] K}
    (hσ : ∀ i, (σ i).Fixes M) (hτ : ∀ i, (τ i).Fixes M)
    (hi : L.IndepFam M fun i => σ i '' Y) (hj : L.IndepFam M fun i => τ i '' Y) :
    ∃ ρ : K ≃[L] K, ρ.Fixes M ∧ ∀ i, ∀ y ∈ Y, ρ (σ i y) = τ i y := by
  classical
  have : IsSimpleIn L K := ⟨ht.isSimple⟩
  have step (s : Finset ι) :
      ∃ ρ : K ≃[L] K, ρ.Fixes M ∧ ∀ i ∈ s, ∀ y ∈ Y, ρ (σ i y) = τ i y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.refl L K, fun _ _ => rfl, by simp⟩
    | insert i s h ih =>
      obtain ⟨ρ, hr, he⟩ := ih
      let A := ⋃ j ∈ (s : Set ι), τ j '' Y
      let a (y : Y) := ρ (σ i y)
      let b (y : Y) := τ i y
      have h₁ : L.ForkIndep M (range a) A := by
        apply (hi.image hr).forkIndep (s := {i}) (t := (s : Set ι)) (by simpa using h)
        · simpa using range_subset_iff.2 (show ∀ y : Y, a y ∈ ρ '' (σ i '' Y) from
            fun y => ⟨σ i y, ⟨y, y.property, rfl⟩, rfl⟩)
        refine (iUnion₂_mono fun j hj => ?_).trans subset_union_right
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨_, ⟨y, hy, rfl⟩, he j hj y hy⟩
      have h₂ : L.ForkIndep M (range b) A :=
        hj.forkIndep (s := {i}) (t := (s : Set ι)) (by simpa using h)
          (by simpa using range_subset_iff.2 (show ∀ y : Y, b y ∈ τ i '' Y from
            fun y => ⟨y, y.property, rfl⟩)) subset_union_right
      have h₃ : L.ConjOver M a b := by
        have h₄ : L.ConjOver M (Subtype.val : Y → K) a :=
          ⟨ρ.comp (σ i), hr.comp (hσ i), rfl⟩
        exact h₄.symm.trans ⟨τ i, hτ i, rfl⟩
      obtain ⟨η, hη, he'⟩ := stationary ht h₃ h₁ h₂
      refine ⟨η.comp ρ, (hη.mono subset_union_left).comp hr, fun j hj y hy => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact congr_fun he' ⟨y, hy⟩
      rw [Language.Equiv.comp_apply, he j hj y hy]
      exact hη _ (.inr (mem_iUnion₂.2 ⟨j, hj, y, hy, rfl⟩))
  obtain ⟨ρ, hr, he⟩ := step Finset.univ
  exact ⟨ρ, hr, fun i => he i (Finset.mem_univ i)⟩

/-- For a definable set, a fixed element cannot belong to many conjugates and miss
many others in an independent family. -/
theorem stable_bound (ht : (L.completeTheory K).IsStable) (hd : Y.Definable₁ L D) :
    ∃ k : ℕ, ∀ {ι : Type w'} (σ : ι → K ≃[L] K), (∀ i, (σ i).Fixes M) →
      (L.IndepFam M fun i => σ i '' Y) → ∀ x : K, ∀ f g : Fin k ↪ ι,
      (∀ i, (σ (f i)).symm x ∈ D) → (∀ i, (σ (g i)).symm x ∉ D) → False := by
  obtain ⟨m, φ, b, hb, hφ⟩ := unary_formula hd
  obtain ⟨k, hk⟩ := Theory.isStable_completeTheory_iff.1 ht 1 m φ
  refine ⟨k, fun {_} σ hσ hi x f g hf hg => ?_⟩
  have row (i : Fin k) : ∃ z : K, ∀ j : Fin k,
      φ.Realize (Sum.elim (fun _ => z) (σ (f j) ∘ b)) ↔ i < j := by
    let u (j : Fin k) := if i < j then f j else g j
    have hne (j l) : f j ≠ g l := fun h => hg l (h ▸ hf j)
    have hu : Function.Injective u := by
      intro j l he
      unfold u at he
      split at he <;> split at he
      · exact f.injective he
      · exact (hne _ _ he).elim
      · exact (hne _ _ he.symm).elim
      exact g.injective he
    obtain ⟨ρ, _, hρ⟩ := align ht (fun j => hσ (u j)) (fun j => hσ (f j))
      (hi.comp_injective hu) (hi.comp_injective f.injective)
    refine ⟨ρ x, fun j => ?_⟩
    have he : σ (f j) ∘ b = (ρ.comp (σ (u j))) ∘ b :=
      funext fun l => (hρ j (b l) (hb l)).symm
    rw [he, ← show (ρ.comp (σ (u j))) ((σ (u j)).symm x) = ρ x by simp]
    change φ.Realize (Sum.elim (ρ.comp (σ (u j)) ∘ (fun _ => (σ (u j)).symm x))
      (ρ.comp (σ (u j)) ∘ b)) ↔ i < j
    rw [← Sum.comp_elim, StrongHomClass.realize_formula, ← hφ]
    by_cases h : i < j
    · simpa [u, h] using hf j
    simp [u, h, hg j]
  choose z hz using row
  exact hk ⟨fun i _ => z i, fun j => σ (f j) ∘ b, hz⟩

end P0037
