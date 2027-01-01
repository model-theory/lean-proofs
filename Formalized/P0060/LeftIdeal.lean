module

public import Formalized.P0060.Semigroup
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Combinatorics.Hindman
import Mathlib.Topology.Algebra.Semigroup

/-!
# Idempotent ultrafilters in minimal left ideals

Let `D i` be a family of subsets of a group such that the ultrafilters that contain all sets `D i`
form a closed subsemigroup `S` of the semigroup of all ultrafilters. A *closed left ideal* of `S` is
a nonempty closed subset `I` with `𝒱 * 𝒲 ∈ I` for all `𝒱 ∈ S` and `𝒲 ∈ I`. By compactness and Zorn's
lemma there is a minimal closed left ideal, and by a theorem of R. Ellis it contains an idempotent
ultrafilter `𝒰`. Minimality implies that `𝒰` belongs to `S * 𝒱 * 𝒰` for every `𝒱 ∈ S`. This is
`P0060.exists_isIdempotentUltrafilter_minimal`.
-/

@[expose] public section

universe w' u₁

open Set Filter

namespace P0060

/-- **Minimal closed left ideals.** Let `S` be a nonempty compact subset of a semigroup with a
Hausdorff topology, such that the maps `x ↦ x * y` are continuous and `S` is closed under products.
Then there is an idempotent `u` in `S` such that for each `v ∈ S` there is `w ∈ S` with
`w * (v * u) = u`. -/
theorem exists_idempotent_forall_exists_mul_eq {M : Type u₁} [Semigroup M] [TopologicalSpace M]
    [T2Space M] (hcont : ∀ r : M, Continuous (· * r)) {S : Set M} (hne : S.Nonempty)
    (hS : IsCompact S) (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) :
    ∃ u ∈ S, u * u = u ∧ ∀ v ∈ S, ∃ w ∈ S, w * (v * u) = u := by
  -- the closed left ideals
  let 𝓘 : Set (Set M) := {I | IsClosed I ∧ I.Nonempty ∧ I ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I}
  obtain ⟨I, -, hI⟩ : ∃ I ⊆ S, Minimal (· ∈ 𝓘) I := by
    refine zorn_superset_nonempty 𝓘 (fun c hc hchain hcne => ?_) S
      ⟨hS.isClosed, hne, Subset.rfl, hmul⟩
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun t ht => (hc ht).1, ?_, ?_, ?_⟩,
      fun t ht => sInter_subset_of_mem ht⟩
    · rw [sInter_eq_iInter]
      have := hcne.to_subtype
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
        (DirectedOn.directed_val (IsChain.directedOn hchain.symm)) (fun t => (hc t.2).2.1)
        (fun t => hS.of_isClosed_subset (hc t.2).1 (hc t.2).2.2.1) fun t => (hc t.2).1
    · obtain ⟨t, ht⟩ := hcne
      exact (sInter_subset_of_mem ht).trans (hc ht).2.2.1
    · exact fun x hx y hy t ht => (hc ht).2.2.2 x hx y (hy t ht)
  obtain ⟨hcl, hIne, hIS, hleft⟩ := hI.prop
  obtain ⟨u, hu, huu⟩ := exists_idempotent_in_compact_subsemigroup hcont I hIne
    (hS.of_isClosed_subset hcl hIS) fun x hx y hy => hleft x (hIS hx) y hy
  refine ⟨u, hIS hu, huu, fun v hv => ?_⟩
  -- `S * (v * u)` is a closed left ideal in `I`, and so it is equal to `I`
  have hvu : v * u ∈ I := hleft v hv u hu
  have heq : (· * (v * u)) '' S = I := by
    refine hI.eq_of_subset ⟨(hS.image (hcont _)).isClosed, hne.image _, ?_, ?_⟩ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hmul x hx _ (hIS hvu)
    · rintro x hx _ ⟨y, hy, rfl⟩
      exact ⟨x * y, hmul x hx y hy, mul_assoc _ _ _⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hleft x hx _ hvu
  obtain ⟨w, hw, hwu⟩ := heq.symm ▸ hu
  exact ⟨w, hw, hwu⟩

attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup

/-- **Idempotent ultrafilters in a minimal left ideal.** Let `D i` be a family of subsets of a group
such that for each `g ∈ D i` there is `j` with `g * h ∈ D i` for all `h ∈ D j`, and suppose that
some ultrafilter contains all sets `D i`. Then there is an idempotent ultrafilter `𝒰` that contains
all sets `D i`, with the following property: for every ultrafilter `𝒱` that contains all sets `D i`
there is an ultrafilter `𝒲` that contains all sets `D i` such that `𝒰` is the product of `𝒲`, `𝒱`
and `𝒰`. -/
theorem exists_isIdempotentUltrafilter_minimal {Γ : Type w'} [Group Γ] {ι : Type u₁}
    {D : ι → Set Γ} (hD : ∀ i, ∀ g ∈ D i, ∃ j, ∀ h ∈ D j, g * h ∈ D i)
    (hne : ∃ 𝒱 : Ultrafilter Γ, ∀ i, D i ∈ 𝒱) :
    ∃ 𝒰 : Ultrafilter Γ, (∀ i, D i ∈ 𝒰) ∧ IsIdempotentUltrafilter 𝒰 ∧
      ∀ 𝒱 : Ultrafilter Γ, (∀ i, D i ∈ 𝒱) → ∃ 𝒲 : Ultrafilter Γ, (∀ i, D i ∈ 𝒲) ∧
        ∀ p : Γ → Prop, (∀ᶠ g in 𝒰, p g) ↔ ∀ᶠ g in 𝒲, ∀ᶠ h in 𝒱, ∀ᶠ a in 𝒰, p (g * (h * a)) := by
  let S : Set (Ultrafilter Γ) := {𝒲 | ∀ i, D i ∈ 𝒲}
  have hS : IsCompact S := by
    have : S = ⋂ i, {𝒲 | D i ∈ 𝒲} := ext fun 𝒲 => by simp [S]
    rw [this]
    exact (isClosed_iInter fun i => ultrafilter_isClosed_basic _).isCompact
  have hmul : ∀ 𝒰 ∈ S, ∀ 𝒲 ∈ S, 𝒰 * 𝒲 ∈ S := fun 𝒰 h𝒰 𝒲 h𝒲 i => by
    refine (Ultrafilter.eventually_mul 𝒰 𝒲 (· ∈ D i)).2 ?_
    filter_upwards [h𝒰 i] with g hg
    obtain ⟨j, hj⟩ := hD i g hg
    filter_upwards [h𝒲 j] with h hh using hj h hh
  obtain ⟨𝒰, h𝒰, hidem, h⟩ := exists_idempotent_forall_exists_mul_eq
    (fun 𝒲 : Ultrafilter Γ => Ultrafilter.continuous_mul_left 𝒲) (S := S) hne hS hmul
  have hcongr {𝒱 𝒲 : Ultrafilter Γ} (h : 𝒱 = 𝒲) (p : Γ → Prop) :
      (∀ᶠ g in 𝒱, p g) ↔ ∀ᶠ g in 𝒲, p g := by rw [h]
  refine ⟨𝒰, h𝒰, fun p => ?_, fun 𝒱 h𝒱 => ?_⟩
  · rw [← Ultrafilter.eventually_mul 𝒰 𝒰]
    exact hcongr hidem.symm p
  · obtain ⟨𝒲, h𝒲, h𝒲𝒰⟩ := h 𝒱 h𝒱
    refine ⟨𝒲, h𝒲, fun p => ?_⟩
    rw [hcongr h𝒲𝒰.symm p, Ultrafilter.eventually_mul]
    exact eventually_congr (.of_forall fun g => Ultrafilter.eventually_mul 𝒱 𝒰 _)

end P0060
