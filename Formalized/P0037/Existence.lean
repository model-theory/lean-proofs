module

public import Formalized.P0037.Cover

/-!
# Existence of an additive generic over a model

Extend the filter avoiding finite unions of translates of definable sets disjoint
from the model. Each translate of the resulting type is finitely satisfiable in
the model, so stationarity gives the independence criterion.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Ring Cardinal Set Filter

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [Field K] [CompatibleRing K] [L.Structure K]
  {κ : Cardinal.{w}} [BigMonster L κ K] [RegularUncountable κ]
  {M : Set K} [SmallerThan κ M] [IsModelSet L M]

include κ

private theorem translated_ultrafilter (ι : Language.ring →ᴸ L) [ι.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) :
    ∃ U : Ultrafilter (Fin 1 → K), ∀ (t : K) (D : Set K), (univ : Set K).Definable₁ L D →
      (∀ᶠ x : Fin 1 → K in U, x 0 + t ∈ D) → ∃ x ∈ M, x ∈ D := by
  classical
  let F : Filter (Fin 1 → K) :=
    { sets := {S | ∃ (D : Set K) (s : Finset K), (univ : Set K).Definable₁ L D ∧
        (∀ x ∈ M, x ∉ D) ∧ ∀ a : Fin 1 → K, (∀ t ∈ s, a 0 + t ∉ D) → a ∈ S}
      univ_sets := ⟨∅, ∅, definable_empty, by simp, fun _ _ => mem_univ _⟩
      sets_of_superset := fun ⟨D, s, hd, hm, h⟩ hs =>
        ⟨D, s, hd, hm, fun a ha => hs (h a ha)⟩
      inter_sets := fun ⟨D, s, hd, hm, h⟩ ⟨E, r, he, hn, h'⟩ =>
        ⟨D ∪ E, s ∪ r, Definable.union hd he, fun x hx e => e.elim (hm _ hx) (hn _ hx),
          fun a ha => ⟨h a (fun t ht h => ha t (Finset.mem_union.2 (.inl ht)) (.inl h)),
            h' a (fun t ht h => ha t (Finset.mem_union.2 (.inr ht)) (.inr h))⟩⟩ }
  have : F.NeBot := by
    constructor
    intro h
    obtain ⟨D, s, hd, hm, hD⟩ : ∅ ∈ F := h ▸ mem_bot
    have hs : Syndetic D := by
      refine ⟨s, fun x => ?_⟩
      by_contra! h'
      exact hD (fun _ => x) h'
    obtain ⟨x, hx, hx'⟩ := hs.meets_model (M := M) ι ht hd
    exact hm x hx hx'
  refine ⟨Ultrafilter.of F, fun t D hd h => ?_⟩
  by_contra! hm
  have h' : ∀ᶠ x : Fin 1 → K in Ultrafilter.of F, x 0 + t ∉ D :=
    Ultrafilter.of_le F ⟨D, {t}, hd, hm, fun _ hx => hx _ (Finset.mem_singleton_self t)⟩
  obtain ⟨_, hx, hx'⟩ := (h.and h').exists
  exact hx' hx

omit κ [BigMonster L κ K] [RegularUncountable κ] [CompatibleRing K] [Field K] in
private theorem unary_limit {U : Ultrafilter (Fin 1 → K)} {B D : Set K} {a : Fin 1 → K}
    (ha : L.RealizesLimit U B a) (hd : B.Definable₁ L D) (hx : a 0 ∈ D) :
    ∀ᶠ x : Fin 1 → K in U, x 0 ∈ D := by
  obtain ⟨m, φ, b, hb, hD⟩ := unary_formula hd
  have he (x : Fin 1 → K) : x 0 ∈ D ↔ φ.Realize (Sum.elim x b) := by
    rw [hD, show (fun _ => x 0) = x from funext fun i => congrArg x (Subsingleton.elim _ _)]
  exact ((ha φ b hb).1 ((he a).1 hx)).mono fun x h => (he x).2 h

/-- An additive generic exists over every small model. -/
theorem exists_generic_model (ι : Language.ring →ᴸ L) [ι.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) : ∃ a : K, Generic L M a := by
  have : FieldStructure L K := FieldStructure.of_expansion ι
  obtain ⟨U, hU⟩ := translated_ultrafilter (M := M) ι ht
  obtain ⟨a, ha⟩ := exists_realizesLimit L U M
  refine ⟨a 0, fun y hy => ?_⟩
  let Y : Set K := {0, y}
  obtain ⟨b, hb⟩ := exists_realizesLimit L U (M ∪ Y)
  have h (t : K) (ht : t ∈ Y) : L.ForkIndep M {b 0 + t} {y} := by
    refine (show L.ForkIndep M {b 0 + t} Y from ?_).mono_right (by simp [Y])
    apply CoheirIndep.forkIndep
    apply coheir_of_unary
    intro D hd hx
    exact hU t D (Definable.mono hd (subset_univ _))
      (unary_limit hb (translate_definable ι hd (.inr ht)) hx)
  have hi : L.ForkIndep M {b 0} {y} := by simpa using h 0 (by simp [Y])
  obtain ⟨σ, hσ, he⟩ := (hb.mono subset_union_left).conjOver ha
  obtain ⟨τ, hτ, he⟩ := stationary_one ht ⟨σ, hσ, congr_fun he 0⟩ hi hy
  have e := hτ y (.inr rfl)
  simpa only [image_singleton, add_map, he, e] using
    (h y (by simp [Y])).image_of_fixes forkSmall_isInvariant (hτ.mono subset_union_left)

end P0037
