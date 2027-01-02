module

public import Formalized.Common.Simple.Regular

/-!
# Weight in a monster model

Finite real tuples suffice for the witnesses used here. We identify a tuple with its set of
entries when discussing independence. A tuple of weight one that forks with another tuple
is dominated by it. This is the basic exchange step.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {A B C D E F : Set K}

variable (L κ) in
/-- A uniform finite bound for preweight over all small nonforking extensions of a type. -/
def FiniteWeight (C A : Set K) : Prop :=
  ∃ d : ℕ, ∀ B : Set K, SmallerThan κ B → C ⊆ B → L.ForkIndep C A B →
    ∀ n : ℕ, ∀ b : Fin n → Set K, (∀ i, (b i).Finite) → L.IndepFam B b →
      (∀ i, ¬ L.ForkIndep B A (b i)) → n ≤ d

variable (L κ) in
/-- A nonalgebraic finite tuple of weight one. No two independent tuples can both fork
with it, even after a nonforking extension. -/
structure One (C A : Set K) : Prop where
  finite : A.Finite
  nonalg : ¬ L.ForkIndep C A A
  alt : ∀ B : Set K, SmallerThan κ B → C ⊆ B → L.ForkIndep C A B →
    ∀ D E : Set K, D.Finite → E.Finite → L.ForkIndep B D E →
      L.ForkIndep B A D ∨ L.ForkIndep B A E

variable (L) in
/-- Domination equivalence over a fixed base. -/
structure Same (C A B : Set K) : Prop where
  forward : L.Dominates C A B
  backward : L.Dominates C B A

theorem Same.refl (L : Language.{u, v}) {K : Type w} [L.Structure K] (C A : Set K) :
    Same L C A A := ⟨.of_subset Subset.rfl, .of_subset Subset.rfl⟩

theorem Same.symm (h : Same L C A B) : Same L C B A := ⟨h.backward, h.forward⟩

theorem Same.trans (h : Same L C A B) (h' : Same L C B D) : Same L C A D :=
  ⟨h.forward.trans h'.forward, h'.backward.trans h.backward⟩

theorem Same.image (h : Same L C A B) {σ : K ≃[L] K} (hσ : σ.Fixes C) :
    Same L C (σ '' A) (σ '' B) := ⟨h.forward.image hσ, h.backward.image hσ⟩

theorem Same.swap (L : Language.{u, v}) {K : Type w} [L.Structure K] (C A B : Set K) :
    Same L C (A ∪ B) (B ∪ A) := by
  rw [union_comm]
  exact .refl _ _ _

theorem One.image (h : One L κ C A) {σ : K ≃[L] K} (hσ : σ.Fixes C) :
    One L κ C (σ '' A) := by
  refine ⟨h.finite.image _, fun h' => h.nonalg ?_, fun B hB hCB hA D E hD hE hind => ?_⟩
  · simpa only [Language.Equiv.symm_image_image] using
      h'.image_of_fixes forkSmall_isInvariant hσ.symm
  have hi := h.alt (σ.symm '' B) inferInstance
    (hσ.symm.image_eq.symm.subset.trans (image_mono hCB))
    (by simpa only [Language.Equiv.symm_image_image] using
      hA.image_of_fixes forkSmall_isInvariant hσ.symm)
    _ _ (hD.image _) (hE.image _) (hind.image forkSmall_isInvariant σ.symm)
  exact hi.imp
    (fun hd => by
      simpa only [Language.Equiv.image_symm_image] using
        hd.image forkSmall_isInvariant σ)
    (fun he => by
      simpa only [Language.Equiv.image_symm_image] using
        he.image forkSmall_isInvariant σ)

variable [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K]
  [SmallerThan κ C]

include κ

/-- A nonforking extension of a type of weight one still has weight one. -/
theorem One.extend [SmallerThan κ D] (h : One L κ C A) (hCD : C ⊆ D)
    (hA : L.ForkIndep C A D) : One L κ D A := by
  have := h.finite.to_subtype
  refine ⟨h.finite, fun h' => h.nonalg (by indep only [hA, h', hCD]),
    fun B hB hDB h' => h.alt B hB (hCD.trans hDB) ?_⟩
  indep only [hA, h', hCD, hDB]

/-- A tuple of weight one is dominated by every small set with which it forks. -/
theorem One.dominated [SmallerThan κ B] (h : One L κ C A)
    (hd : ¬ L.ForkIndep C A B) : L.Dominates C B A := by
  have := h.finite.to_subtype
  obtain ⟨B₀, hs, hfin, hd₀⟩ : ∃ B₀ ⊆ B, B₀.Finite ∧ ¬ L.ForkIndep C A B₀ := by
    by_contra! h'
    exact hd (.of_forall_finite_right h')
  intro E hi
  refine .of_forall_finite_right fun E₀ ht hf => ?_
  exact (h.alt C inferInstance Subset.rfl (forkIndep_of_subset Subset.rfl A).symm
    B₀ E₀ hfin hf ((hi.mono_left hs).mono_right ht)).resolve_left hd₀

/-- Two independent sets can be replaced at once by sets they dominate. -/
theorem domUnion [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ D] [SmallerThan κ E]
    (h : L.Dominates C A B) (h' : L.Dominates C D E) (had : L.ForkIndep C A D) :
    L.Dominates C (A ∪ D) (B ∪ E) := by
  intro F hi
  refine .of_forall_finite_right fun F₀ hs hf => ?_
  have := hf.to_subtype
  have hr : L.ForkIndep C (A ∪ D) F₀ := hi.mono_right hs
  have h₁ : L.ForkIndep C B (D ∪ F₀) := h _ (by indep only [hr, had])
  have h₂ : L.ForkIndep C E (B ∪ F₀) := h' _ (by indep only [hr, h₁])
  indep only [h₁, h₂]

theorem Same.indep [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ D] [SmallerThan κ E]
    (h : Same L C A B) (h' : Same L C D E) (had : L.ForkIndep C A D) :
    L.ForkIndep C B E :=
  (h'.forward _ (h.forward _ had).symm).symm

theorem Same.union [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ D] [SmallerThan κ E]
    (h : Same L C A B) (h' : Same L C D E) (had : L.ForkIndep C A D) :
    Same L C (A ∪ D) (B ∪ E) :=
  ⟨domUnion h.forward h'.forward had,
    domUnion h.backward h'.backward (h.indep h' had)⟩

theorem domLower [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ D]
    (h : L.Dominates (C ∪ D) A B) : L.Dominates C (A ∪ D) (B ∪ D) :=
  h.union_right Subset.rfl (forkIndep_of_subset subset_union_right _).symm

theorem Same.lower [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ D]
    (h : Same L (C ∪ D) A B) : Same L C (A ∪ D) (B ∪ D) :=
  ⟨domLower h.forward, domLower h.backward⟩

end P0037
