module

public import Formalized.P0037.Permutation
import Mathlib.Combinatorics.Pigeonhole

/-!
# A definable syndetic set meets every small model

Take independent copies over the model of all the parameters and shifts of a proposed
finite cover. Assign each shift a long block of copies. Form the negative sum of the
designated shifts. Adding one of them back cancels every dependence on that copy,
so if the defining set misses the model then this shift fails on its entire block.
By the pigeonhole principle one shift succeeds on many copies as well. This contradicts
the bound from stability.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language FirstOrder.Ring Cardinal Set

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] {κ : Cardinal.{w}}
  [BigMonster L κ K] [RegularUncountable κ] {M : Set K} [SmallerThan κ M] [IsModelSet L M]
  {Y D : Set K} [SmallerThan κ Y]

private theorem large_fiber {S : Type w'} [Fintype S] [Nonempty S]
    {k : ℕ} (f : S × Fin k → S) : ∃ t : S, ∃ g : Fin k ↪ S × Fin k, ∀ i, f (g i) = t := by
  classical
  obtain ⟨t, ht⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f (n := k) (by simp)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k) (β := {i // f i = t}) (by rwa [Fintype.card_fin, Fintype.card_subtype])
  exact ⟨t, ⟨fun i => (g i).val, Subtype.val_injective.comp g.injective⟩, fun i => (g i).property⟩

include κ

omit [IsModelSet L M] in
/-- Adding the designated term back makes the result independent of the corresponding
copy of the parameter tuple. -/
private theorem cancel_one [FieldStructure L K] [IsSimpleIn L K]
    {ι : Type w'} [Fintype ι] {σ : ι → K ≃[L] K} (hσ : ∀ i, (σ i).Fixes M)
    (hi : L.IndepFam M fun i => σ i '' Y) (c : ι → K) (hc : ∀ i, c i ∈ Y) (i : ι) :
    L.ForkIndep M {(σ i).symm (-(∑ j, σ j (c j))) + c i} Y := by
  classical
  let A := ⋃ j ∈ ({i}ᶜ : Set ι), σ j '' Y
  let t (j) := σ j (c j)
  have hdom : L.Dominates M A {-(∑ j, t j) + t i} := by
    apply dom_of_fixed
    intro ρ hρ
    apply fixes_one
    rw [← Finset.add_sum_erase Finset.univ t (Finset.mem_univ i),
      neg_add_rev, add_assoc, neg_add_cancel, add_zero]
    obtain ⟨r, hr⟩ := FieldStructure.equiv ρ
    rw [hr, map_neg, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [← hr]
    exact hρ _ (.inr (mem_iUnion₂.2 ⟨j, (Finset.mem_erase.1 hj).1, c j, hc j, rfl⟩))
  have h : L.ForkIndep M (σ i '' Y) A :=
    hi.forkIndep (s := {i}) (t := {i}ᶜ) disjoint_compl_right (by simp) subset_union_right
  have h' := (hdom _ h.symm).image_of_fixes forkSmall_isInvariant (hσ i).symm
  simpa only [image_singleton, add_map, t, Language.Equiv.symm_apply_apply,
    Language.Equiv.symm_image_image] using h'

/-- Every definable syndetic set intersects every small elementary submodel. The
parameters defining the set can lie outside the submodel. -/
theorem Syndetic.meets_model [CompatibleRing K] (ι : Language.ring →ᴸ L) [ι.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) (h : Syndetic D)
    (hd : (univ : Set K).Definable₁ L D) : ∃ x ∈ M, x ∈ D := by
  classical
  have : FieldStructure L K := FieldStructure.of_expansion ι
  have : IsSimpleIn L K := ⟨ht.isSimple⟩
  obtain ⟨s, hs⟩ := h
  obtain ⟨Y₀, _, h₀⟩ := definable_iff_finitely_definable.1 hd
  let Y := (Y₀ : Set K) ∪ (s : Set K)
  have hD : Y.Definable₁ L D := h₀.mono subset_union_left
  have hY (t : s) : (t : K) ∈ Y := .inr t.property
  have : Nonempty s := by obtain ⟨t, ht, _⟩ := hs 0; exact ⟨t, ht⟩
  choose k hk using fun t : s => stable_bound.{u, v, w, w} (M := M) ht
    (translate_definable ι hD (hY t))
  let n := Finset.univ.sup k
  have hn (t : s) : k t ≤ n := Finset.le_sup (Finset.mem_univ t)
  obtain ⟨σ, hσ, hi⟩ := copies (L := L) M Y (s × Fin n)
  let z := -(∑ i, σ i i.1)
  have hc (i) : ∃ t : s, (σ i).symm z + (t : K) ∈ D := by
    obtain ⟨t, ht, h⟩ := hs ((σ i).symm z)
    exact ⟨⟨t, ht⟩, h⟩
  choose f hf using hc
  obtain ⟨t, g, hg⟩ := large_fiber f
  let a := Fin.castLEEmb (hn t)
  let b : Fin n ↪ s × Fin n := ⟨fun j => (t, j), fun _ _ e => (Prod.mk.inj e).2⟩
  by_contra hx
  refine hk t σ hσ hi z (a.trans g) (a.trans b) (fun j => ?_) (fun j => ?_)
  · simpa only [hg] using! hf (g (a j))
  intro hj
  have hind := cancel_one hσ hi (fun i => i.1) (fun i => hY i.1) (b (a j))
  exact hx (unary_of_coheir (coheir_one ht hind) (Definable.mono hD subset_union_right) hj)

end P0037
