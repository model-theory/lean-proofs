module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Compactification.StoneCech

/-!
# Finite unions of finite intersections and ultrafilters

Let `C i` be subsets of a set `X`, and let `S` be another subset. We give a criterion for `S` to be
a finite union of finite intersections of the sets `C i`, in terms of ultrafilters on `X`: if `D₁`
and `D₂` are ultrafilters such that every set `C i` in `D₁` is also in `D₂`, and if `S` is in `D₁`,
then `S` is in `D₂`. This is the compactness argument for eliminations down to a set of formulas
that is closed under conjunctions and disjunctions, without formulas.
-/

public section

open Set

/-- Let `C i` be subsets of `X`, and let `S ⊆ X`. Suppose that for all ultrafilters `D₁` and `D₂`
on `X` the following holds: if every set `C i` in `D₁` belongs to `D₂`, and if `S` belongs to `D₁`,
then `S` belongs to `D₂`. Then `S` is a finite union of finite intersections of sets `C i`. -/
theorem exists_finset_finset_forall_mem_iff {X ι : Type*} (C : ι → Set X) (S : Set X)
    (h : ∀ D₁ D₂ : Ultrafilter X, (∀ i, C i ∈ D₁ → C i ∈ D₂) → S ∈ D₁ → S ∈ D₂) :
    ∃ T : Finset (Finset ι), ∀ x, x ∈ S ↔ ∃ t ∈ T, ∀ i ∈ t, x ∈ C i := by
  classical
  -- every ultrafilter that contains `S` contains a finite intersection that is a subset of `S`
  have h1 (D₁ : Ultrafilter X) (hS : S ∈ D₁) :
      ∃ t : Finset ι, (∀ x, (∀ i ∈ t, x ∈ C i) → x ∈ S) ∧ ∀ i ∈ t, C i ∈ D₁ := by
    obtain ⟨t, ht⟩ := (ultrafilter_isClosed_basic Sᶜ).isCompact.elim_finite_subfamily_closed
      (fun i : {i // C i ∈ D₁} => {D : Ultrafilter X | C i ∈ D})
      (fun i => ultrafilter_isClosed_basic _) (by
        refine disjoint_left.2 fun D₂ hD₂ hD₂' => ?_
        have h2 := h D₁ D₂ (fun i hi => mem_iInter.1 hD₂' ⟨i, hi⟩) hS
        exact Ultrafilter.compl_mem_iff_notMem.1 hD₂ h2)
    refine ⟨t.image (↑), fun x hx => ?_, fun i hi => ?_⟩
    · by_contra hxS
      refine disjoint_left.1 ht (show (pure x : Ultrafilter X) ∈ _ from hxS)
        (mem_iInter₂.2 fun i hi => ?_)
      exact hx _ (Finset.mem_image_of_mem _ hi)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
      exact j.2
  -- finitely many of these intersections cover `S`
  choose! t ht ht' using h1
  obtain ⟨T, hT, hST⟩ := (ultrafilter_isClosed_basic S).isCompact.elim_nhds_subcover
    (fun D => {D' : Ultrafilter X | ∀ i ∈ t D, C i ∈ D'}) fun D hD => by
      have h2 : {D' : Ultrafilter X | ∀ i ∈ t D, C i ∈ D'} =
          ⋂ i ∈ t D, {D' : Ultrafilter X | C i ∈ D'} := by
        ext; simp
      rw [h2]
      exact (isOpen_biInter_finset fun i _ => ultrafilter_isOpen_basic (C i)).mem_nhds
        (mem_iInter₂.2 (ht' D hD))
  refine ⟨T.image t, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨D, hD, h3⟩ := mem_iUnion₂.1 (hST (show (pure x : Ultrafilter X) ∈ _ from hx))
    exact ⟨t D, Finset.mem_image_of_mem _ hD, h3⟩
  · rintro ⟨_, hs, h4⟩
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hs
    exact ht D (hT D hD) x h4
