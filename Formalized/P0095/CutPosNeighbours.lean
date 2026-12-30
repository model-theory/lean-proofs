module

public import Formalized.P0095.CutPosBoxes
public import Formalized.P0095.CutPosInterpolation

/-!
# P0095: distinguishing pairs of points in positive characteristic

Let `K` be a field of characteristic `p > 0` with an element that is transcendental over the prime
field, and let `𝒟` be a family of finite subsets of `K` such that every finite subset of `K` is
contained in a member of `𝒟`. For every nonempty finite family of pairs `x e ≠ y e` there are a set
`D` in `𝒟` and a fractional linear transformation `g` such that, for more than a twentieth of the
indices `e`, exactly one of the points `g (x e)` and `g (y e)` lies in `D`
(`P0095.exists_separating_of_transcendental`). This is the counterpart of
`P0095.exists_separating`, which treats characteristic zero.

Suppose that this is false for a family of pairs. By interpolation, there are fractional linear
transformations that depend on a parameter `u`. Their values at some points are polynomials in `u`,
and at the other points a simple fraction `1 / (u - a)` is added, where `a` is a power of the
transcendental element. These data define a relation between finite additive subgroups of `K`
(`P0095.CutPos.Leads`). There is a finite group `V` that leads, in finitely many steps, to finite
groups with arbitrarily many elements (`P0095.CutPos.exists_leads_card`). Let `D` be a member of `𝒟`
that contains `V`. Each step preserves the property that `D` contains half of an affine copy of the
group (`P0095.CutPos.HalfCopy.of_leads`). So `D` would be infinite.
-/

@[expose] public section

open Finset Polynomial

namespace P0095

open Neighbours CutPos in
/-- **Distinguishing pairs in positive characteristic.** Let `𝒟` be a cofinal family of finite
subsets of a field of characteristic `p > 0` with an element that is transcendental over the prime
field. For every nonempty finite family of pairs `x e ≠ y e` there are a member `D` of `𝒟` and a
fractional linear transformation such that, for more than a twentieth of the pairs, exactly one of
the two points is mapped into `D`. The transformation has no pole in a given finite set `Z` and at
the points `x e` and `y e`. -/
theorem exists_separating_of_transcendental {K : Type*} [Field K] [DecidableEq K] (p : ℕ)
    [Fact p.Prime] [Algebra (ZMod p) K] {θ : K} (hθ : Transcendental (ZMod p) θ)
    (𝒟 : Set (Finset K)) (h𝒟 : ∀ F : Finset K, ∃ D ∈ 𝒟, F ⊆ D) (Z : Finset K) {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (x y : ι → K) (hne : ∀ e ∈ s, x e ≠ y e) :
    ∃ D ∈ 𝒟, ∃ a b c d : K, a * d - b * c ≠ 0 ∧ (∀ z ∈ Z, c * z + d ≠ 0) ∧
      (∀ e ∈ s, c * x e + d ≠ 0 ∧ c * y e + d ≠ 0) ∧
      (#s : ℝ) / 20 < #{e ∈ s | ¬((a * x e + b) / (c * x e + d) ∈ D ↔
        (a * y e + b) / (c * y e + d) ∈ D)} := by
  obtain ⟨T₁, hT₁⟩ := exists_half_cut s x y hne
  let T : Finset K := Z ∪ (s.image x ∪ s.image y)
  have hxT : ∀ e ∈ s, x e ∈ T := fun e he =>
    mem_union_right _ (mem_union_left _ (mem_image_of_mem x he))
  have hyT : ∀ e ∈ s, y e ∈ T := fun e he =>
    mem_union_right _ (mem_union_right _ (mem_image_of_mem y he))
  -- the nodes are powers of `θ`
  obtain ⟨k, hk⟩ := Set.countable_iff_exists_injOn.1 T₁.countable_toSet
  let b : K → K := fun y => θ ^ k y
  have hb : Set.InjOn b T₁ := fun y hy y' hy' h =>
    hk hy hy' (pow_injective_of_transcendental hθ h)
  obtain ⟨P, Ξ, hbΞ, hH⟩ := exists_interpolation_nodes (T₀ := T \ T₁) sdiff_disjoint hb
  obtain ⟨V, hVfin, hV⟩ := exists_leads_card p hθ ((T ∪ T₁).image P) (T₁.image b) (s.image x) Ξ
    fun a ha => by
      obtain ⟨y, -, rfl⟩ := mem_image.1 ha
      exact ⟨k y, rfl⟩
  obtain ⟨D, hD, hVD⟩ := h𝒟 (Set.toFinite (V : Set K)).toFinset
  by_contra hcon
  -- The assumption for all fractional linear expressions, also for constant ones.
  have hfew : ∀ a b c d : K, (∀ z ∈ T, c * z + d ≠ 0) →
      ∑ e ∈ s, |ind D ((a * x e + b) / (c * x e + d)) - ind D ((a * y e + b) / (c * y e + d))| ≤
        #s / 20 := by
    intro a b c d hpole
    by_cases hdet : a * d - b * c = 0
    · rw [sum_eq_zero fun e he => ?_]
      · positivity
      · rw [div_eq_div_of_det_eq_zero hdet (hpole _ (hxT e he)) (hpole _ (hyT e he)), sub_self,
          abs_zero]
    · rw [sum_abs_ind_sub]
      exact not_lt.1 fun h => hcon ⟨D, hD, a, b, c, d, hdet,
        fun z hz => hpole z (mem_union_left _ hz),
        fun e he => ⟨hpole _ (hxT e he), hpole _ (hyT e he)⟩, h⟩
  have hhalf : ∀ V', Relation.ReflTransGen
      (Leads ((T ∪ T₁).image P) (T₁.image b) (s.image x) Ξ) V V' → HalfCopy D V' := by
    intro V' h
    induction h with
    | refl => exact .of_subset hVfin fun v hv => hVD (by simpa using hv)
    | tail _ h ih => exact ih.of_leads hs hne hT₁ hxT hyT hfew hbΞ hH h
  obtain ⟨V', hVV', hcard⟩ := hV (2 * #D + 1)
  have := (hhalf V' hVV').card_le
  omega

end P0095
