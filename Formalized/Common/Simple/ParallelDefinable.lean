module

public import Formalized.Common.Simple.Parallel
public import Formalized.Common.Simple.Separation

/-!
# Parallelism is type-definable

Let `𝕄` be a monster model of a simple theory and let `A` be a small set. We consider the pairs of
tuples `(c, u)` that have a given type over `A`. To each such pair belongs the Lascar strong type of
`u` over `A ∪ {c}`. We show that the relation that two of these strong types are parallel is
type-definable over `A` (`FirstOrder.Language.Parallel.typeDefinable_setOf_conjOver`). If the sets
`A ∪ {c}` are models, then this is true because parallel types over models are connected by a chain
of length two. In general we take nonforking extensions to models.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language.Parallel

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} {A : Set 𝕄}
  {γ : Type u₁} {δ : Type u₂} {ι : Type u₃} [BigMonster L κ 𝕄] [RegularUncountable κ]
  [IsSimpleIn L 𝕄] [SmallerThan κ A] [SmallerThan κ γ] [SmallerThan κ δ] [SmallerThan κ ι]

include κ

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] [SmallerThan κ δ]
  [SmallerThan κ γ] in
/-- Let `m` enumerate a model. The strong type of `σ(u)` over `σ(m)` depends only on `σ(m)`. -/
theorem of_comp_eq {u : γ → 𝕄} {m x : ι → 𝕄} [IsModelSet L (range m)] {σ τ : 𝕄 ≃[L] 𝕄}
    (hσ : σ ∘ m = x) (hτ : τ ∘ m = x) : L.Parallel κ (σ ∘ u, range x) (τ ∘ u, range x) := by
  subst hσ
  have hfix : (τ.comp σ.symm).Fixes (range (σ ∘ m)) := by
    rw [Equiv.fixes_range_iff, Equiv.comp_comp, Equiv.symm_comp_comp, hτ]
  have : IsModelSet L (range (σ ∘ m)) := by
    rw [range_comp]
    infer_instance
  have h := SameLascarType.of_fixes (E := range (σ ∘ m)) Subset.rfl hfix (σ ∘ u)
  rw [Equiv.comp_comp, Equiv.symm_comp_comp] at h
  exact .of_sameLascarType h

omit [SmallerThan κ A] [SmallerThan κ δ] in
/-- Let `m` enumerate a model. The pairs `(σ(m), τ(m))` such that the types of `σ(u)` over `σ(m)`
and of `τ(u)` over `τ(m)` have a common nonforking extension form a type-definable set. -/
theorem typeDefinable_setOf_parallelStep (u : γ → 𝕄) (m : ι → 𝕄) [IsModelSet L (range m)] :
    (∅ : Set 𝕄).TypeDefinable L {w : ι ⊕ ι → 𝕄 | ∃ σ τ : 𝕄 ≃[L] 𝕄, σ ∘ m = w ∘ Sum.inl ∧
      τ ∘ m = w ∘ Sum.inr ∧ L.ParallelStep κ (σ ∘ u, range (w ∘ Sum.inl))
        (τ ∘ u, range (w ∘ Sum.inr))} := by
  let f : (ι ⊕ ι) ⊕ γ → (ι ⊕ ι) ⊕ γ := Sum.map Sum.swap id
  have h := typeDefinable_setOf_forkIndep (L := L) u m
  convert (h.inter (h.preimage_comp f)).exists_sumElim using 1
  ext w
  constructor
  · rintro ⟨σ, τ, hσ, hτ, _, _, _, _, d, ⟨θ, hθ, hθd⟩, ⟨θ', hθ', hθd'⟩, h₃, h₄⟩
    refine ⟨d, ⟨θ.comp σ, fun i => ?_, fun g => congr_fun hθd g, h₃⟩,
      θ'.comp τ, fun i => ?_, fun g => congr_fun hθd' g, h₄⟩
    · exact (congrArg θ (congr_fun hσ i)).trans (hθ _ ⟨i, rfl⟩)
    · exact (congrArg θ' (congr_fun hτ i)).trans (hθ' _ ⟨i, rfl⟩)
  · rintro ⟨d, ⟨σ, hσ, hσd, h₃⟩, τ, hτ, hτd, h₄⟩
    replace hσ : σ ∘ m = w ∘ Sum.inl := funext hσ
    replace hτ : τ ∘ m = w ∘ Sum.inr := funext hτ
    have h₁ : IsModelSet L (range (w ∘ Sum.inl)) := by
      rw [← hσ, range_comp]
      infer_instance
    have h₂ : IsModelSet L (range (w ∘ Sum.inr)) := by
      rw [← hτ, range_comp]
      infer_instance
    obtain rfl : σ ∘ u = d := funext hσd
    have hτd' : τ ∘ u = σ ∘ u := funext hτd
    refine ⟨σ, τ, hσ, hτ, h₁, inferInstance, h₂, inferInstance, σ ∘ u, .refl _ _, ?_, h₃, h₄⟩
    rw [hτd']
    exact .refl _ _

omit [SmallerThan κ A] [SmallerThan κ δ] in
/-- Let `m` enumerate a model. The pairs `(σ(m), τ(m))` such that the types of `σ(u)` over `σ(m)`
and of `τ(u)` over `τ(m)` are parallel form a type-definable set. -/
theorem typeDefinable_setOf_range (u : γ → 𝕄) (m : ι → 𝕄) [IsModelSet L (range m)] :
    (∅ : Set 𝕄).TypeDefinable L {w : ι ⊕ ι → 𝕄 | ∃ σ τ : 𝕄 ≃[L] 𝕄, σ ∘ m = w ∘ Sum.inl ∧
      τ ∘ m = w ∘ Sum.inr ∧ L.Parallel κ (σ ∘ u, range (w ∘ Sum.inl))
        (τ ∘ u, range (w ∘ Sum.inr))} := by
  have h := typeDefinable_setOf_parallelStep (L := L) (κ := κ) u m
  convert ((h.preimage_comp (Sum.map Sum.inl id : ι ⊕ ι → (ι ⊕ ι) ⊕ ι)).inter
    (h.preimage_comp (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) : ι ⊕ ι → (ι ⊕ ι) ⊕ ι))).exists_sumElim
      using 1
  ext w
  constructor
  · rintro ⟨σ, τ, hσ, hτ, hpar⟩
    have h₁ : IsModelSet L (range (w ∘ Sum.inl)) := by
      rw [← hσ, range_comp]
      infer_instance
    have h₂ : IsModelSet L (range (w ∘ Sum.inr)) := by
      rw [← hτ, range_comp]
      infer_instance
    obtain ⟨ρ, h₃, h₄⟩ := ParallelStep.exists_image_between
      (hpar.transGen Subset.rfl Subset.rfl (ForkIndep.symm (forkIndep_of_subset Subset.rfl _))
        (ForkIndep.symm (forkIndep_of_subset Subset.rfl _)))
    dsimp only at h₃ h₄
    rw [← range_comp] at h₃ h₄
    exact ⟨ρ ∘ w ∘ Sum.inl, ⟨σ, ρ.comp σ, hσ, congrArg (ρ ∘ ·) hσ, h₃⟩,
      ρ.comp σ, τ, congrArg (ρ ∘ ·) hσ, hτ, h₄⟩
  · rintro ⟨z, ⟨σ₁, τ₁, hσ₁, hτ₁, h₁⟩, σ₂, τ₂, hσ₂, hτ₂, h₂⟩
    exact ⟨σ₁, τ₂, hσ₁, hτ₂, ((Parallel.of_parallelStep h₁).trans
      (.of_comp_eq hτ₁ hσ₂)).trans (.of_parallelStep h₂)⟩

/-- **Parallelism is type-definable**, on the set of the pairs `(c, u)` of a given type over `A`.
The pair `(c, u)` stands for the strong type of `u` over `A ∪ {c}`. -/
theorem typeDefinable_setOf_conjOver (c : δ → 𝕄) (u : γ → 𝕄) :
    A.TypeDefinable L {w : (δ ⊕ γ) ⊕ (δ ⊕ γ) → 𝕄 |
      L.ConjOver A (Sum.elim c u) (w ∘ Sum.inl) ∧ L.ConjOver A (Sum.elim c u) (w ∘ Sum.inr) ∧
        L.Parallel κ (w ∘ Sum.inl ∘ Sum.inr, A ∪ range (w ∘ Sum.inl ∘ Sum.inl))
          (w ∘ Sum.inr ∘ Sum.inr, A ∪ range (w ∘ Sum.inr ∘ Sum.inl))} := by
  -- a model `M` that contains `A` and `c` and is independent from `u`
  obtain ⟨M, hM₁, hM₂, hcM, hM⟩ := exists_isModelSet_forkIndep L (A ∪ range c) (range u)
  let m : M → 𝕄 := (↑)
  have hm : range m = M := Subtype.range_coe
  have : IsModelSet L (range m) := by rwa [hm]
  -- the strong type of a conjugate of `u` is parallel to the type over the conjugate of `M`
  have key {ρ : 𝕄 ≃[L] 𝕄} (hρ : ρ.Fixes A) :
      L.Parallel κ (ρ ∘ u, A ∪ range (ρ ∘ c)) (ρ ∘ u, range (ρ ∘ m)) := by
    have h₁ : A ∪ range (ρ ∘ c) = ρ '' (A ∪ range c) := by
      rw [image_union, hρ.image_eq, range_comp]
    rw [h₁, range_comp ρ m, hm]
    refine .of_forkIndep (image_mono hcM) ?_
    rw [range_comp]
    exact (ForkIndep.symm hM).image forkSmall_isInvariant ρ
  let g₁ : (δ ⊕ γ) ⊕ M → ((δ ⊕ γ) ⊕ (δ ⊕ γ)) ⊕ (M ⊕ M) :=
    Sum.elim (fun i => .inl (.inl i)) fun i => .inr (.inl i)
  let g₂ : (δ ⊕ γ) ⊕ M → ((δ ⊕ γ) ⊕ (δ ⊕ γ)) ⊕ (M ⊕ M) :=
    Sum.elim (fun i => .inl (.inr i)) fun i => .inr (.inr i)
  have hT := typeDefinable_setOf_sameTypeOver (L := L) (A := A) (Sum.elim (Sum.elim c u) m)
  convert (((hT.preimage_comp g₁).inter (hT.preimage_comp g₂)).inter
    (((typeDefinable_setOf_range (L := L) (κ := κ) u m).mono
      (empty_subset A)).preimage_comp Sum.inr)).exists_sumElim using 1
  ext w
  constructor
  · rintro ⟨⟨ρ, hρ, hw⟩, ⟨ρ', hρ', hw'⟩, hpar⟩
    have h₁ : ρ ∘ c = w ∘ Sum.inl ∘ Sum.inl := congrArg (· ∘ Sum.inl) hw
    have h₂ : ρ ∘ u = w ∘ Sum.inl ∘ Sum.inr := congrArg (· ∘ Sum.inr) hw
    have h₃ : ρ' ∘ c = w ∘ Sum.inr ∘ Sum.inl := congrArg (· ∘ Sum.inl) hw'
    have h₄ : ρ' ∘ u = w ∘ Sum.inr ∘ Sum.inr := congrArg (· ∘ Sum.inr) hw'
    rw [← h₁, ← h₂, ← h₃, ← h₄] at hpar
    refine ⟨Sum.elim (ρ ∘ m) (ρ' ∘ m), ⟨?_, ?_⟩, ρ, ρ', rfl, rfl,
      ((key hρ).symm.trans hpar).trans (key hρ')⟩
    · change L.SameTypeOver A _ _
      convert ρ.sameTypeOver hρ (Sum.elim (Sum.elim c u) m) using 1
      funext i
      rcases i with i | i
      · exact (congr_fun hw i).symm
      · rfl
    · change L.SameTypeOver A _ _
      convert ρ'.sameTypeOver hρ' (Sum.elim (Sum.elim c u) m) using 1
      funext i
      rcases i with i | i
      · exact (congr_fun hw' i).symm
      · rfl
  · rintro ⟨z, ⟨hz, hz'⟩, σ, τ, hσ, hτ, hpar⟩
    obtain ⟨ρ, hρ, hw⟩ := conjOver_iff_sameTypeOver.2 hz
    obtain ⟨ρ', hρ', hw'⟩ := conjOver_iff_sameTypeOver.2 hz'
    have h₀ : ρ ∘ Sum.elim c u = w ∘ Sum.inl := congrArg (· ∘ Sum.inl) hw
    have h₀' : ρ' ∘ Sum.elim c u = w ∘ Sum.inr := congrArg (· ∘ Sum.inl) hw'
    have h₁ : ρ ∘ c = w ∘ Sum.inl ∘ Sum.inl := congrArg (· ∘ Sum.inl) h₀
    have h₂ : ρ ∘ u = w ∘ Sum.inl ∘ Sum.inr := congrArg (· ∘ Sum.inr) h₀
    have h₃ : ρ' ∘ c = w ∘ Sum.inr ∘ Sum.inl := congrArg (· ∘ Sum.inl) h₀'
    have h₄ : ρ' ∘ u = w ∘ Sum.inr ∘ Sum.inr := congrArg (· ∘ Sum.inr) h₀'
    have h₅ : ρ ∘ m = z ∘ Sum.inl := congrArg (· ∘ Sum.inr) hw
    have h₆ : ρ' ∘ m = z ∘ Sum.inr := congrArg (· ∘ Sum.inr) hw'
    refine ⟨⟨ρ, hρ, h₀⟩, ⟨ρ', hρ', h₀'⟩, ?_⟩
    have hk := key hρ
    have hk' := key hρ'
    rw [h₁, h₂, h₅] at hk
    rw [h₃, h₄, h₆] at hk'
    have h₇ := Parallel.of_comp_eq (κ := κ) (u := u) h₅ hσ
    have h₈ := Parallel.of_comp_eq (κ := κ) (u := u) hτ h₆
    rw [h₂] at h₇
    rw [h₄] at h₈
    exact (((hk.trans h₇).trans hpar).trans h₈).trans hk'.symm

end FirstOrder.Language.Parallel
