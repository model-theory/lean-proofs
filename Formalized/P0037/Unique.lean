module

public import Formalized.P0037.Existence

/-!
# The unique additive generic over an arbitrary small base

Two independent generics over a model have the same type as their sum. To restrict
genericity to a smaller base, choose two models independent over that base. A generic
over a common larger model is independent over each of the two models.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Ring Cardinal Set

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] {κ : Cardinal.{w}}
  [BigMonster L κ K] [RegularUncountable κ] {C M : Set K} [SmallerThan κ C] [SmallerThan κ M]
  {x y : K}

include κ

section Field

variable [FieldStructure L K] [IsSimpleIn L K]

/-- A generic remains generic when restricted along a nonforking extension. -/
theorem Generic.restrict (h : Generic L M x) (hs : C ⊆ M) (hi : L.ForkIndep C {x} M) :
    Generic L C x := by
  intro y hy
  obtain ⟨σ, hσ, hσy⟩ := exists_fixes_forkIndep L (C ∪ {x}) {y} M
  rw [image_singleton] at hσy
  have hσc := hσ.mono (subset_union_left (s := C))
  have hy' : L.ForkIndep C {x} {σ y} := by
    simpa only [image_singleton, hσ _ (.inr rfl)] using
      hy.image_of_fixes forkSmall_isInvariant hσc
  have h₁ : L.ForkIndep C ({x} ∪ {σ y}) M := by indep only [hi, hσy]
  have h₂ : L.ForkIndep M {x} {σ y} := by indep only [hy', h₁, hs]
  have h₃ : L.Dominates C ({x} ∪ {σ y}) {x + σ y} := by
    apply dom_of_fixed
    intro τ hτ
    exact fixes_one (by rw [add_map, hτ _ (.inr (.inl rfl)), hτ _ (.inr (.inr rfl))])
  have h₄ : L.ForkIndep C {x + σ y} {σ y} := by indep only [h₃ _ h₁, h _ h₂, hs]
  simpa only [image_singleton, add_map, hσ.symm x (.inr rfl),
    Language.Equiv.symm_apply_apply] using h₄.image_of_fixes forkSmall_isInvariant hσc.symm

variable [Infinite K]

/-- Over a model, compare independent realizations to their sum. -/
theorem Generic.unique_model [IsModelSet L M] (ht : (L.completeTheory K).IsStable)
    (hx : Generic L M x) (hy : Generic L M y) :
    ∃ τ : K ≃[L] K, τ.Fixes M ∧ τ x = y := by
  obtain ⟨ρ, hρ, hi⟩ := exists_fixes_forkIndep L M {y} {x}
  rw [image_singleton] at hi
  obtain ⟨σ, hσ, hs⟩ := hx.translate ht hi.symm (show ρ y ∈ ({ρ y} : Set K) from rfl)
  obtain ⟨τ, hτ, ht'⟩ := (hy.image hρ).translate ht hi (show x ∈ ({x} : Set K) from rfl)
  refine ⟨ρ.symm.comp (τ.symm.comp σ),
    hρ.symm.comp ((hτ.symm.mono subset_union_left).comp (hσ.mono subset_union_left)), ?_⟩
  rw [Language.Equiv.comp_apply, Language.Equiv.comp_apply, hs, add_comm, ← ht',
    Language.Equiv.symm_apply_apply, Language.Equiv.symm_apply_apply]

/-- In an infinite stable field, any two generics over a small set have the same type. -/
theorem Generic.unique (ht : (L.completeTheory K).IsStable)
    (hx : Generic L C x) (hy : Generic L C y) :
    ∃ τ : K ≃[L] K, τ.Fixes C ∧ τ x = y := by
  obtain ⟨M, _, _, hs⟩ := exists_isModelSet_superset (L := L) C
  obtain ⟨σ, hσ, hi⟩ := exists_fixes_forkIndep L C {x, y} M
  have hx' := (hx.image hσ).extend hs (hi.mono_left (by simp))
  have hy' := (hy.image hσ).extend hs (hi.mono_left (by simp))
  obtain ⟨τ, hτ, he⟩ := hx'.unique_model ht hy'
  exact ⟨σ.symm.comp (τ.comp σ), hσ.symm.comp ((hτ.mono hs).comp hσ),
    by simp [he]⟩

end Field

variable [Infinite K] [CompatibleRing K]

/-- A generic over a model is independent of the model over each smaller base. -/
theorem Generic.independent [IsModelSet L M] (ι : Language.ring →ᴸ L) [ι.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) (hx : Generic L M x) (hs : C ⊆ M) :
    L.ForkIndep C {x} M := by
  have : IsSimpleIn L K := ⟨ht.isSimple⟩
  have : FieldStructure L K := FieldStructure.of_expansion ι
  obtain ⟨N, _, _, hcn, hn⟩ := exists_isModelSet_forkIndep L C M
  obtain ⟨P, _, _, hp⟩ := exists_isModelSet_superset (L := L) (M ∪ N)
  have hmp : M ⊆ P := subset_union_left.trans hp
  have hnp : N ⊆ P := subset_union_right.trans hp
  obtain ⟨y, hy⟩ := exists_generic_model (M := N) ι ht
  obtain ⟨σ, hσ, hi⟩ := exists_fixes_forkIndep L M {x} P
  obtain ⟨τ, hτ, hj⟩ := exists_fixes_forkIndep L N {y} P
  rw [image_singleton] at hi hj
  have hx' := (hx.image hσ).extend hmp hi
  have hy' := (hy.image hτ).extend hnp hj
  obtain ⟨ρ, hρ, he⟩ := hy'.unique_model ht hx'
  have ht' : L.ForkIndep C {τ y} M := by indep only [hn, hj, hcn, hmp]
  have hfix := hσ.symm.comp (hρ.mono hmp)
  simpa only [image_singleton, Language.Equiv.comp_apply, he, Language.Equiv.symm_apply_apply,
    hfix.image_eq] using ht'.image_of_fixes forkSmall_isInvariant (hfix.mono hs)

/-- There is a generic over any small base. -/
theorem exists_generic (ι : Language.ring →ᴸ L) [ι.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) : ∃ a : K, Generic L C a := by
  have : IsSimpleIn L K := ⟨ht.isSimple⟩
  have : FieldStructure L K := FieldStructure.of_expansion ι
  obtain ⟨M, _, _, hcm⟩ := exists_isModelSet_superset (L := L) C
  obtain ⟨x, hx⟩ := exists_generic_model (M := M) ι ht
  exact ⟨x, hx.restrict hcm (hx.independent ι ht hcm)⟩

end P0037
