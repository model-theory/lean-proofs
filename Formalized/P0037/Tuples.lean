module

public import Formalized.P0037.Decomposition
public import Formalized.P0037.Geometry

/-!
# Independent tuples of generics

A tuple of independent additive generics has a translation-invariant type. Its dimension is
the sum of the dimensions of the individual coordinates.
-/

@[expose] public section

universe u v w u₁

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {C D : Set K} {ι : Type u₁} [Finite ι] {r : ℕ} [BigMonster L κ K]
  [RegularUncountable κ] [IsSimpleIn L K] [SmallerThan κ C]

include κ

/-- An independent family of tuples of a given dimension has the expected total dimension. -/
theorem dim_iUnion [Fintype ι] {b : ι → Set K} [∀ i, SmallerThan κ (b i)]
    (hi : L.IndepFam C b) (hd : ∀ i, Dim L κ C r (b i)) :
    Dim L κ C (Fintype.card ι * r) (⋃ i, b i) := by
  classical
  have step (s : Finset ι) : Dim L κ C (s.card * r) (⋃ i ∈ (s : Set ι), b i) := by
    induction s using Finset.induction_on with
    | empty => simpa using Dim.empty L κ C
    | insert i s hs ih =>
      have h : L.ForkIndep C (b i) (⋃ j ∈ (s : Set ι), b j) :=
        hi.forkIndep (s := {i}) (by simpa using hs) (by simp) subset_union_right
      rw [Finset.card_insert_of_notMem hs, Nat.succ_mul, Nat.add_comm, Finset.coe_insert,
        biUnion_insert]
      exact (hd i).union ih h
  simpa using step Finset.univ

variable [Field K] [Infinite K] [FieldStructure L K] [IsModelSet L C] [SmallerThan κ D]

/-- Shift the coordinates one by one, fixing all other coordinates at each step. -/
theorem shift_tuple (ht : (L.completeTheory K).IsStable) {v w : ι → K}
    (hg : ∀ i, Generic L C (v i)) (hi : L.IndepFam C fun i => {v i})
    (hf : L.ForkIndep C (range v) D) (hw : range w ⊆ D) :
    L.ConjOver (C ∪ D) v (v + w) := by
  classical
  let R (i : ι) := ⋃ j ∈ ({i}ᶜ : Set ι), ({v j} : Set K)
  have move (i : ι) : ∃ σ : K ≃[L] K, σ.Fixes (C ∪ D) ∧ σ (v i) = v i + w i ∧
      ∀ j, j ≠ i → σ (v j) = v j := by
    have h₁ : L.ForkIndep C {v i} (R i) :=
      hi.forkIndep (s := {i}) disjoint_compl_right (by simp) subset_union_right
    have hs : R i ⊆ range v :=
      iUnion₂_subset fun j _ => singleton_subset_iff.2 (mem_range_self j)
    have hs' : ({v i} : Set K) ⊆ range v := singleton_subset_iff.2 (mem_range_self i)
    have h₂ : L.ForkIndep C {v i} (D ∪ R i) := by indep only [h₁, hs, hs', hf]
    obtain ⟨σ, hσ, he⟩ := (hg i).translate ht h₂ (.inl (hw (mem_range_self i)))
    refine ⟨σ, hσ.mono (union_subset_union_right _ subset_union_left), he, fun j hj => ?_⟩
    exact hσ _ (.inr (.inr (mem_iUnion₂.2 ⟨j, hj, rfl⟩)))
  have step (s : Finset ι) : ∃ σ : K ≃[L] K, σ.Fixes (C ∪ D) ∧
      ∀ i, σ (v i) = if i ∈ s then v i + w i else v i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.refl L K, .refl _, by simp⟩
    | insert i s hi ih =>
      obtain ⟨σ, hσ, hv⟩ := ih
      obtain ⟨τ, hτ, he, hfix⟩ := move i
      refine ⟨τ.comp σ, hτ.comp hσ, fun j => ?_⟩
      rw [Language.Equiv.comp_apply, hv j]
      by_cases h : j = i
      · subst j
        simp [hi, he]
      by_cases hj : j ∈ s <;> simp [h, hj, add_map, hfix j h, hτ _ (.inr (hw (mem_range_self j)))]
  have := Fintype.ofFinite ι
  obtain ⟨σ, hσ, he⟩ := step Finset.univ
  exact ⟨σ, hσ, funext fun i => by simpa using he i⟩

omit [SmallerThan κ D] [IsModelSet L C] [Infinite K] in
/-- Find a realization with a decomposition over a small model containing any given
parameters. -/
theorem Generic.model {a : K} (ha : Generic L C a) (hw : FiniteWeight L κ C {a})
    (S : Set K) [SmallerThan κ S] :
    ∃ (M : Set K) (x : K) (r : ℕ), IsModelSet L M ∧ SmallerThan κ M ∧ S ⊆ M ∧
      Generic L M x ∧ Dim L κ M r {x} := by
  obtain ⟨B, r, hB, hs, hi, hd⟩ := hw.decomposition
  obtain ⟨M, hM, hM', hbm⟩ := exists_isModelSet_superset (L := L) (B ∪ S)
  obtain ⟨σ, hσ, hi'⟩ := exists_fixes_forkIndep L B {a} M
  rw [image_singleton] at hi'
  have hs' : B ⊆ M := subset_union_left.trans hbm
  have hg := ((ha.extend hs hi).image hσ).extend hs' hi'
  have hd' : Dim L κ B r {σ a} := by simpa only [image_singleton] using hd.image hσ
  exact ⟨M, σ a, r, hM, hM', subset_union_right.trans hbm, hg, hd'.extend hs' hi'⟩

omit [SmallerThan κ D] [IsModelSet L C] [Infinite K] in
/-- In any fixed finite number of coordinates take independent copies of the same generic. -/
theorem Generic.tuple {a : K} (ha : Generic L C a) (hd : Dim L κ C r {a}) (n : ℕ) :
    ∃ v : Fin n → K, (∀ i, Generic L C (v i)) ∧ (L.IndepFam C fun i => {v i}) ∧
      Dim L κ C (n * r) (range v) := by
  obtain ⟨σ, hσ, hi⟩ := copies (L := L) C {a} (Fin n)
  simp only [image_singleton] at hi
  refine ⟨fun i => σ i a, fun i => ha.image (hσ i), hi, ?_⟩
  have hh (i : Fin n) : Dim L κ C r {σ i a} := by
    simpa only [image_singleton] using hd.image (hσ i)
  simpa only [Fintype.card_fin, iUnion_singleton_eq_range (fun i => σ i a)] using
    dim_iUnion hi hh

end P0037
