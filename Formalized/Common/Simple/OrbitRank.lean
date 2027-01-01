module

public import Formalized.Common.Simple.Rank
import Formalized.Common.KimIndependence
import Formalized.Common.Monster.Closure
import Formalized.Common.OmegaStable.Supersimple

/-!
# Sets of rank one and orbits

Let `𝕄` be a monster model of a simple theory and let `X` be a set of elements that is preserved by
the automorphisms over the small set `A`. Suppose that `X` is not small, and that every small set is
contained in a small set `B` such that all elements of `X` outside of `B` are conjugate over `B`.
Then the SU-rank over `A` of the elements of `X` is at most `1`
(`FirstOrder.Language.not_forkRankGE_two_of_orbits`). An example is a strongly minimal set.

For the proof let `e` be an element of `X` that is not algebraic over `D ⊇ A`. We have to show that
a formula `φ(x; b)` in the type of `e` over `D` does not divide over `A`. Let `bᵢ = σᵢ(b)` be
conjugates of `b` over `A`, for `i = 0, 1, …`. Let `B ⊇ D` be a small set as above. There is an
element `e'` of `X` that lies in none of the sets `σᵢ(B)`. Then `σᵢ⁻¹(e')` is conjugate over `B` to
a conjugate of `e` over `D`. So `e'` satisfies all formulas `φ(x; bᵢ)`.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
  [RegularUncountable κ] [IsSimpleIn L 𝕄] {X A : Set 𝕄}

/-- Let `X` be a set that is preserved by the automorphisms over the small set `A`. Suppose that `X`
is not small, and that every small set is contained in a small set `B` such that all elements of `X`
outside of `B` are conjugate over `B`. Then the elements of `X` have SU-rank at most `1` over
`A`. -/
theorem not_forkRankGE_two_of_orbits [SmallerThan κ A]
    (hX : ∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A → ∀ x ∈ X, σ x ∈ X)
    (hbig : ∀ B : Set 𝕄, SmallerThan κ B → ∃ x ∈ X, x ∉ B)
    (horb : ∀ B : Set 𝕄, SmallerThan κ B → ∃ B' : Set 𝕄, SmallerThan κ B' ∧ B ⊆ B' ∧
      ∀ x ∈ X, ∀ y ∈ X, x ∉ B' → y ∉ B' → ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes B' ∧ σ x = y)
    {e : 𝕄} (he : e ∈ X) : ¬ L.ForkRankGE κ 2 {e} A := by
  rintro ⟨D, hD, hAD, hind, D', hD', hDD', hind', -⟩
  -- `e` is not algebraic over `D`
  have heD : e ∉ L.acl 𝕄 D := fun h => hind' fun n m φ a b ha _ hφ =>
    Formula.not_forks_of_mem_acl (fun i => by rw [show a i = e from ha i]; exact h) hφ
  refine hind fun n m φ a b ha hb hφ hforks => ?_
  have hbD (i) : b i ∈ D := (hb i).elim (fun h => hAD h) id
  obtain ⟨k, c, hc, hk⟩ := Formula.divides_iff_exists_conjOver.1 hforks.divides_of_isSimpleIn
  choose σ hσ hσc using hc
  obtain ⟨B, hB, hDB, hBorb⟩ := horb D hD
  -- a conjugate of `e` over `D` outside of `B`
  obtain ⟨ρ, hρ, hρe⟩ := (BigMonster.isMonster (L := L) (𝕄 := 𝕄)).exists_equiv_notMem
    RegularUncountable.aleph0_lt.le (SmallerThan.mk_lt κ D) heD (SmallerThan.mk_lt κ B)
  -- a common solution of the formulas `φ(x; c i)`
  obtain ⟨e', he', he'B⟩ := hbig (⋃ i, σ i '' B) inferInstance
  refine hk (Finset.range k) (Finset.card_range k) ⟨fun _ => e', fun i _ => ?_⟩
  have hmem : (σ i).symm e' ∈ X := hX _ (hσ i).symm e' he'
  have hnot : (σ i).symm e' ∉ B := fun h =>
    he'B (mem_iUnion.2 ⟨i, _, h, (σ i).apply_symm_apply e'⟩)
  have hρX : ρ e ∈ X := hX ρ (fun x hx => hρ x (hAD hx)) e he
  obtain ⟨τ, hτ, hτe⟩ := hBorb _ hρX _ hmem hρe hnot
  have h₁ : φ.Realize (((σ i).comp (τ.comp ρ)) ∘ Sum.elim a b) := ((σ i).comp (τ.comp ρ)
    ).toElementaryEmbedding.map_formula φ _ |>.2 hφ
  rw [Sum.comp_elim] at h₁
  convert h₁ using 2
  · funext j
    change e' = σ i (τ (ρ (a j)))
    rw [show a j = e from ha j, hτe, (σ i).apply_symm_apply]
  · rw [← hσc i]
    funext j
    change σ i (b j) = σ i (τ (ρ (b j)))
    rw [hρ _ (hbD j), hτ _ (hDB (hbD j))]

end FirstOrder.Language
