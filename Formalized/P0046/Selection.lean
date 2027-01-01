module

public import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Powerset

/-!
# Selections below a singular cardinal

Let `μ` be a singular cardinal. This file contains the two facts from combinatorics that are used
for types over sets of size `μ` and for global types.

* `Cardinal.exists_forall_of_lt_cof_ord`: suppose that every set of size less than `μ` has one of
  fewer than `cf μ` properties, and that every subset of a set with one of the properties also has
  this property. Then one of the properties is true for all sets of size less than `μ`.
* `Cardinal.IsSingular.exists_forall_erase_mem`: a selection of finitely many objects from a family
  of size at most `μ`, such that each object is good for a set that is given by the other objects.
-/

@[expose] public section

universe u w

open Set

namespace Cardinal

variable {μ : Cardinal.{w}} {A : Type w}

/-- A union of fewer than `cf μ` sets of size less than `μ` has size less than `μ`. -/
theorem mk_iUnion_lt_of_lt_cof_ord {ι : Type u} (hμ : ℵ₀ ≤ μ)
    (hι : lift.{w} #ι < lift.{u} μ.ord.cof) {B : ι → Set A} (hB : ∀ i, #(B i) < μ) :
    #(⋃ i, B i) < μ := by
  rw [← lift_lt.{w, u}]
  refine (mk_iUnion_le_lift B).trans_lt (mul_lt_of_lt (aleph0_le_lift.2 hμ)
    (hι.trans_le (lift_le.2 (Ordinal.cof_ord_le μ))) ?_)
  rw [← lift_iSup ⟨μ, by rintro _ ⟨i, rfl⟩; exact (hB i).le⟩]
  refine lift_lt.2 (lift_iSup_lt_of_lt_cof_ord ?_ hB)
  rwa [← lift_ord, ← Ordinal.lift_cof]

/-- **Uniformity.** Suppose that every set of size less than `μ` has one of fewer than `cf μ`
properties `P i`, and that these properties pass to subsets. Then there is an `i` such that all sets
of size less than `μ` have the property `P i`. -/
theorem exists_forall_of_lt_cof_ord {ι : Type u} (hμ : ℵ₀ ≤ μ)
    (hι : lift.{w} #ι < lift.{u} μ.ord.cof) {P : ι → Set A → Prop}
    (hP : ∀ i ⦃B B' : Set A⦄, B ⊆ B' → P i B' → P i B)
    (h : ∀ B : Set A, #B < μ → ∃ i, P i B) : ∃ i, ∀ B : Set A, #B < μ → P i B := by
  by_contra! H
  choose B hB hP' using H
  obtain ⟨i, hi⟩ := h (⋃ i, B i) (mk_iUnion_lt_of_lt_cof_ord hμ hι hB)
  exact hP' i (hP i (subset_iUnion B i) hi)

/-- **Selection.** Let `μ` be a singular cardinal, and let `F` be a family of at most `μ` objects.
Suppose that every set of size less than `μ` is *good* for some object `f`, where `D f` is the
family of the sets that are good for `f`, and that subsets of good sets are good. Let `S H`, for
all finite sets `H` of objects, be sets of size at most `cf μ`. Then for every number `r` there are
objects `f₀, …, fᵣ₋₁` such that, for every `i`, the set `S {fⱼ | j ≠ i}` is good for `fᵢ`. -/
theorem IsSingular.exists_forall_erase_mem (hμ : μ.IsSingular) {F : Type w} [DecidableEq F]
    (hF : #F ≤ μ) {D : F → Set (Set A)} (hD : ∀ f, ∀ B ∈ D f, ∀ B' ⊆ B, B' ∈ D f)
    (h : ∀ B : Set A, #B < μ → ∃ f, B ∈ D f) (S : Finset F → Set A)
    (hS : ∀ H, #(S H) ≤ μ.ord.cof) (r : ℕ) :
    ∃ f : Fin r → F, ∀ i, S ((Finset.univ.erase i).image f) ∈ D (f i) := by
  have hμ₀ : ℵ₀ ≤ μ.ord.cof :=
    Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hμ.aleph0_le))
  have hcof : μ.ord.cof < μ := hμ.cof_ord_lt
  -- the family `F` is a union of `cf μ` smaller sets `G t`, and every finite set is in one of them
  obtain ⟨ι⟩ : Nonempty (F ↪ μ.ord.ToType) := by rwa [← Cardinal.le_def, mk_ord_toType]
  obtain ⟨s, hs, hsc⟩ := Order.exists_cof_eq μ.ord.ToType
  rw [Ordinal.cof_toType] at hsc
  let G : s → Set F := fun t => {f | ι f ≤ t}
  have hG (t : s) : #(G t) < μ := by
    refine (mk_preimage_of_injective ι (Iic (t : μ.ord.ToType)) ι.injective).trans_lt ?_
    have := mk_Iic_lt (t : μ.ord.ToType) (by simp) (by simpa using hμ.aleph0_le)
    rwa [mk_ord_toType] at this
  induction r generalizing S with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ r ih =>
    -- objects that are good for all sets `S H` with `H ⊆ G t`
    let C : s → Set A := fun t => ⋃ H : Finset (G t), S (H.map (Function.Embedding.subtype _))
    have hC (t : s) : #(C t) < μ := by
      refine (mk_iUnion_le _).trans_lt (mul_lt_of_lt hμ.aleph0_le ?_ ?_)
      · rcases finite_or_infinite (G t) with _ | _
        · have := Fintype.ofFinite (G t)
          exact (mk_lt_aleph0 _).trans_le hμ.aleph0_le
        · rw [mk_finset_of_infinite]
          exact hG t
      · exact (ciSup_le' fun H => hS _).trans_lt hcof
    choose g hg using fun t => h (C t) (hC t)
    obtain ⟨f, hf⟩ := ih (fun H => S H ∪ ⋃ t, S (insert (g t) H)) fun H =>
      (mk_union_le _ _).trans (add_le_of_le hμ₀ (hS H)
        ((mk_iUnion_le _).trans (mul_le_of_le hμ₀ hsc.le (ciSup_le' fun t => hS _))))
    have : Nonempty μ.ord.ToType := by
      rw [← mk_ne_zero_iff, mk_ord_toType]
      exact (aleph0_pos.trans_le hμ.aleph0_le).ne'
    obtain ⟨x, hx⟩ := Finite.exists_le fun i => ι (f i)
    obtain ⟨t, ht, hxt⟩ := hs x
    refine ⟨Fin.cons (g ⟨t, ht⟩) f, Fin.cases ?_ fun i => ?_⟩
    · refine hD _ _ (hg ⟨t, ht⟩) _ ?_
      refine subset_iUnion_of_subset
        (Finset.univ.image fun i => (⟨f i, (hx i).trans hxt⟩ : G ⟨t, ht⟩)) (le_of_eq ?_)
      congr 1
      ext y
      simp [Fin.exists_fin_succ]
    · refine hD _ _ (hf i) _ (subset_union_of_subset_right
        (subset_iUnion_of_subset ⟨t, ht⟩ (le_of_eq ?_)) _)
      congr 1
      ext y
      simp [Fin.exists_fin_succ, eq_comm]

end Cardinal
