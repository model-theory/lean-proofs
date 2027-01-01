module

public import Formalized.Common.Simple.ParallelDefinable
public import Formalized.P0112.ValueOne.Configuration

/-!
# Classes of parallel strong types

Let `a` and `u` be finite tuples in a monster model of a supersimple theory. We consider the
conjugates `(a', u')` of `(a, u)` over `A`, and we call two of them equivalent if the strong type of
`u'` over `A ∪ {a'}` and the strong type of `u''` over `A ∪ {a''}` are parallel. The class of
`(a, u)` takes the place of the canonical base of the strong type of `u` over `A ∪ {a}`.

* `P0112.isEquivOn_parallelRel`: this is an equivalence relation as in
  `Formalized.P0112.ValueOne.EquivOn`.
* `P0112.ParallelRel.not_forkIndep`: if `u` is not independent from `a` over `A`, then equivalent
  pairs are not independent over `A`.
* `P0112.link_parallelRel_left`, `P0112.link_parallelRel_right`: sequences of conjugates that are
  indiscernible over `A ∪ {a}` are linked. This is also true for `A ∪ {b}`, if `u` is independent
  from `b` over `A ∪ {a}` and from `a` over `A ∪ {b}`.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0112

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} {A B D : Set 𝕄}
  {α : Type u₁} {γ : Type u₃} {a : α → 𝕄} {u : γ → 𝕄} {x y y' y₀ : α ⊕ γ → 𝕄}

variable (L) in
/-- The pairs `y = (a', u')` and `y' = (a'', u'')` are conjugates of `(a, u)` over `A`, and the
strong types of `u'` over `A ∪ {a'}` and of `u''` over `A ∪ {a''}` are parallel. -/
def ParallelRel (κ : Cardinal.{w}) (A : Set 𝕄) (y₀ y y' : α ⊕ γ → 𝕄) : Prop :=
  L.ConjOver A y₀ y ∧ L.ConjOver A y₀ y' ∧
    L.Parallel κ (y ∘ Sum.inr, A ∪ range (y ∘ Sum.inl)) (y' ∘ Sum.inr, A ∪ range (y' ∘ Sum.inl))

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] [IsSimpleIn L 𝕄]
  [SmallerThan κ α] [SmallerThan κ γ]

include κ

theorem isEquivOn_parallelRel (y₀ : α ⊕ γ → 𝕄) : IsEquivOn L A y₀ (ParallelRel L κ A y₀) where
  conjOver h := h.1
  refl h := ⟨h, h, .of_sameLascarType (.refl _ _)⟩
  symm h := ⟨h.2.1, h.1, h.2.2.symm⟩
  trans h h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  typeDefinable := by
    have := Parallel.typeDefinable_setOf_conjOver (L := L) (κ := κ) (A := A) (y₀ ∘ Sum.inl)
      (y₀ ∘ Sum.inr)
    rwa [Sum.elim_comp_inl_inr] at this

/-- If `u` is not independent from `a` over `A`, then no pair that is equivalent to `(a, u)` is
independent from `(a, u)` over `A`. -/
theorem ParallelRel.not_forkIndep (h : ParallelRel L κ A y₀ x y₀)
    (hu : ¬ L.ForkIndep A (range (y₀ ∘ Sum.inr)) (range (y₀ ∘ Sum.inl))) :
    ¬ L.ForkIndep A (range x) (range y₀) := by
  intro hx
  refine hu ?_
  have h₁ : range (x ∘ Sum.inl) ⊆ range x := range_comp_subset_range _ _
  have h₂ : range (y₀ ∘ Sum.inl) ⊆ range y₀ := range_comp_subset_range _ _
  have h₃ : range (y₀ ∘ Sum.inr) ⊆ range y₀ := range_comp_subset_range _ _
  have h₄ : L.ForkIndep (A ∪ range (y₀ ∘ Sum.inl)) (range (y₀ ∘ Sum.inr)) (range x) := by
    indep only [hx, h₂, h₃]
  have h₅ : L.Parallel κ (x ∘ Sum.inr, A ∪ range (x ∘ Sum.inl)) (y₀ ∘ Sum.inr,
      (A ∪ range (y₀ ∘ Sum.inl)) ∪ range (x ∘ Sum.inl)) :=
    h.2.2.trans (.of_forkIndep subset_union_left (by indep only [h₄, h₁]))
  have h₆ : L.ForkIndep (A ∪ range (x ∘ Sum.inl)) (range (y₀ ∘ Sum.inr))
      ((A ∪ range (y₀ ∘ Sum.inl)) ∪ range (x ∘ Sum.inl)) := by
    refine Parallel.forkIndep h₅ Subset.rfl
      (union_subset (subset_union_left.trans subset_union_left) subset_union_right) ?_
    exact ForkIndep.symm (forkIndep_of_subset Subset.rfl _)
  indep only [h₄, h₆, hx, h₁, h₂, h₃]

omit [SmallerThan κ A] in
/-- Let `F` be an equivalence relation on the conjugates of `y₀` over `A` such that conjugates over
`D` with the same strong type over `D` are equivalent. Then the first two members of a sequence of
conjugates over `D` that is indiscernible over `D` are linked. -/
theorem link_of_isIndiscernibleSeq {ι : Type*} [SmallerThan κ ι] [SmallerThan κ D] {y₀ : ι → 𝕄}
    {F : (ι → 𝕄) → (ι → 𝕄) → Prop} (hF : IsEquivOn L A y₀ F) (hAD : A ⊆ D)
    (hD : ∀ y y', L.ConjOver D y₀ y → L.SameLascarType D y y' → F y y') {I : ℕ → ι → 𝕄}
    (hI : L.IsIndiscernibleSeq D I) (h₀ : L.ConjOver D y₀ (I 0)) : Link L A F (I 0) (I 1) := by
  obtain ⟨σ, -, hσL, hσI⟩ := exists_fixes_sameLascarType_forkIndep (L := L) D (range (I 0))
    (range (I 0))
  obtain ⟨τ, hτ, hτI, -⟩ := ForkIndep.exists_fixes_isIndiscernibleSeq_entries hσI hI
  have h₁ : L.SameLascarType D (I 0) (τ.symm ∘ σ ∘ I 0) := by
    have := (hσL.comp (I 0)).image (hτ.mono subset_union_left).symm
    rwa [show τ.symm ∘ id ∘ I 0 = I 0 from Equiv.fixes_range_iff.1
      (hτ.mono subset_union_right).symm] at this
  have h₂ : L.IsIndiscernibleSeq (D ∪ range (τ.symm ∘ σ ∘ I 0)) I := by
    have := hτI.image τ.symm
    simp only [Equiv.symm_comp_comp] at this
    rwa [image_union, (hτ.mono subset_union_left).symm.image_eq, ← range_comp, ← range_comp]
      at this
  exact ⟨_, I, hF.symm (hD _ _ h₀ h₁), h₂.mono (union_subset_union_left _ hAD), rfl, rfl⟩

/-- Conjugates of `(a, u)` over `A ∪ {a}` with the same strong type over this set are
equivalent. -/
theorem parallelRel_of_sameLascarType_left
    (hy : L.ConjOver (A ∪ range (y₀ ∘ Sum.inl)) y₀ y)
    (hyy' : L.SameLascarType (A ∪ range (y₀ ∘ Sum.inl)) y y') : ParallelRel L κ A y₀ y y' := by
  have hy' := hy.trans (conjOver_iff_sameTypeOver.2 hyy'.sameTypeOver)
  have key {y : α ⊕ γ → 𝕄} (hy : L.ConjOver (A ∪ range (y₀ ∘ Sum.inl)) y₀ y) :
      y ∘ Sum.inl = y₀ ∘ Sum.inl := by
    obtain ⟨σ, hσ, rfl⟩ := hy
    exact Equiv.fixes_range_iff.1 (hσ.mono subset_union_right)
  refine ⟨hy.mono subset_union_left, hy'.mono subset_union_left, ?_⟩
  rw [key hy, key hy']
  exact .of_sameLascarType (hyy'.comp Sum.inr)

/-- Let `u` be independent from `B` over `A ∪ {a}` and from `a` over `A ∪ B`. Then conjugates of
`(a, u)` over `A ∪ B` with the same strong type over this set are equivalent. -/
theorem parallelRel_of_sameLascarType_right [SmallerThan κ B]
    (h₁ : L.ForkIndep (A ∪ range (y₀ ∘ Sum.inl)) (range (y₀ ∘ Sum.inr)) B)
    (h₂ : L.ForkIndep (A ∪ B) (range (y₀ ∘ Sum.inr)) (range (y₀ ∘ Sum.inl)))
    (hy : L.ConjOver (A ∪ B) y₀ y) (hyy' : L.SameLascarType (A ∪ B) y y') :
    ParallelRel L κ A y₀ y y' := by
  have hy' := hy.trans (conjOver_iff_sameTypeOver.2 hyy'.sameTypeOver)
  have key {y : α ⊕ γ → 𝕄} (hy : L.ConjOver (A ∪ B) y₀ y) :
      L.Parallel κ (y ∘ Sum.inr, A ∪ range (y ∘ Sum.inl)) (y ∘ Sum.inr, A ∪ B) := by
    obtain ⟨σ, hσ, rfl⟩ := hy
    have hσA := (hσ.mono subset_union_left).image_eq
    have hσB := (hσ.mono subset_union_right).image_eq
    have h₃ := h₁.image forkSmall_isInvariant σ
    have h₄ := h₂.image forkSmall_isInvariant σ
    rw [image_union, hσA, hσB, ← range_comp, ← range_comp] at h₃
    rw [image_union, hσA, hσB, ← range_comp, ← range_comp] at h₄
    change L.Parallel κ (σ ∘ y₀ ∘ Sum.inr, A ∪ range (σ ∘ y₀ ∘ Sum.inl)) (σ ∘ y₀ ∘ Sum.inr, A ∪ B)
    have h₅ : L.Parallel κ (σ ∘ y₀ ∘ Sum.inr, A ∪ range (σ ∘ y₀ ∘ Sum.inl)) (σ ∘ y₀ ∘ Sum.inr,
        (A ∪ range (σ ∘ y₀ ∘ Sum.inl)) ∪ B) :=
      .of_forkIndep subset_union_left (by indep only [h₃])
    refine h₅.trans (Parallel.symm ?_)
    exact .of_forkIndep (union_subset_union_left _ subset_union_left) (by indep only [h₄])
  exact ⟨hy.mono subset_union_left, hy'.mono subset_union_left,
    ((key hy).trans (.of_sameLascarType (hyy'.comp Sum.inr))).trans (key hy').symm⟩

/-- Sequences of conjugates of `(a, u)` over `A ∪ {a}` that are indiscernible over this set are
linked. -/
theorem link_parallelRel_left {I : ℕ → α ⊕ γ → 𝕄}
    (hI : L.IsIndiscernibleSeq (A ∪ range (y₀ ∘ Sum.inl)) I)
    (h₀ : L.ConjOver (A ∪ range (y₀ ∘ Sum.inl)) y₀ (I 0)) :
    Link L A (ParallelRel L κ A y₀) (I 0) (I 1) :=
  link_of_isIndiscernibleSeq (isEquivOn_parallelRel y₀) subset_union_left
    (fun _ _ hy hyy' => parallelRel_of_sameLascarType_left hy hyy') hI h₀

/-- Let `u` be independent from `B` over `A ∪ {a}` and from `a` over `A ∪ B`. Then the sequences of
conjugates of `(a, u)` over `A ∪ B` that are indiscernible over this set are linked. -/
theorem link_parallelRel_right [SmallerThan κ B]
    (h₁ : L.ForkIndep (A ∪ range (y₀ ∘ Sum.inl)) (range (y₀ ∘ Sum.inr)) B)
    (h₂ : L.ForkIndep (A ∪ B) (range (y₀ ∘ Sum.inr)) (range (y₀ ∘ Sum.inl)))
    {I : ℕ → α ⊕ γ → 𝕄} (hI : L.IsIndiscernibleSeq (A ∪ B) I) (h₀ : L.ConjOver (A ∪ B) y₀ (I 0)) :
    Link L A (ParallelRel L κ A y₀) (I 0) (I 1) :=
  link_of_isIndiscernibleSeq (isEquivOn_parallelRel y₀) subset_union_left
    (fun _ _ hy hyy' => parallelRel_of_sameLascarType_right h₁ h₂ hy hyy') hI h₀

end P0112
