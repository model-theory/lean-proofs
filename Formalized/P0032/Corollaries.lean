module

public import Formalized.P0032.Main
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Baire.BaireMeasurable

/-!
# P0032: the topology of the automorphism group is determined by the group

Let `M` be a countable recursively saturated model of Peano arithmetic. The group `aut M` has the
topology of pointwise convergence, where `M` is discrete. This file contains the small index
property in the usual topological form and Corollary 1.3 of the paper.

* `P0032.isOpen_of_mk_quotient_lt`: every subgroup of index less than the continuum is open.
* `P0032.continuous_of_monoidHom`: every homomorphism to the group of all permutations of a set with
  fewer than continuum many elements is continuous.
* `P0032.continuous_mulEquiv`: every isomorphism of abstract groups to a closed group of
  permutations of a countable set, for example to the automorphism group of a countable structure,
  is a homeomorphism.
* `P0032.eq_top_of_normal`: there is no proper normal subgroup of index less than the continuum.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping Topology
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinal

/-- A Borel subgroup of index less than the continuum of a Polish group is open. -/
theorem Subgroup.isOpen_of_measurableSet_of_mk_quotient_lt {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) (hm : MeasurableSet (H : Set G)) (hH : #(G ⧸ H) < 𝔠) :
    IsOpen (H : Set G) := by
  obtain ⟨u, hu, huH⟩ := hm.residualEq_isOpen
  refine H.isOpen_of_residual_inter_subset (C := {x | x ∈ (H : Set G) ↔ x ∈ u}) (O := u)
    huH.mem_iff hu ?_ fun x hx ↦ hx.1.mpr hx.2
  -- otherwise the subgroup would be meagre
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  refine absurd hH (not_lt.mpr (H.continuum_le_mk_quotient_of_isMeagre ?_))
  exact huH.mem_iff.mono fun x hx hxH ↦ by simpa [hne] using hx.mp hxH

namespace P0032

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M]

section Topology

variable [TopologicalSpace M] [DiscreteTopology M]

/-- **The small index property.** Every subgroup of index less than the continuum is open in the
topology of pointwise convergence. -/
theorem isOpen_of_mk_quotient_lt (hM : RecursivelySaturated ℒₒᵣ M) (H : Subgroup (aut M))
    (hH : #(aut M ⧸ H) < 𝔠) : IsOpen (H : Set (aut M)) :=
  (isOpen_iff_exists_stabilizer le_rfl).mpr (exists_forall_apply_eq_mem hM H hH)

/-- **Corollary 1.3 (i) of the paper.** Every homomorphism from the automorphism group to the group
of all permutations of a set with fewer than continuum many elements is continuous. -/
theorem continuous_of_monoidHom (hM : RecursivelySaturated ℒₒᵣ M) {X : Type} [TopologicalSpace X]
    [DiscreteTopology X] (hX : #X < 𝔠) (f : aut M →* Equiv.Perm X) : Continuous f := by
  refine continuous_of_continuousAt_one f ?_
  rw [ContinuousAt, map_one]
  refine Equiv.Perm.hasBasis_nhds_one_fixingSubgroup.tendsto_right_iff.mpr fun s hs ↦ ?_
  have h₁ (ξ : X) : ∀ᶠ g in 𝓝 (1 : aut M), f g • ξ = ξ := by
    have h₂ : #(aut M ⧸ (MulAction.stabilizer (Equiv.Perm X) ξ).comap f) < 𝔠 :=
      ((mk_quotient_comap_le f _).trans (Cardinal.mk_le_of_injective
        (MulAction.injective_ofQuotientStabilizer (Equiv.Perm X) ξ))).trans_lt hX
    exact (isOpen_of_mk_quotient_lt hM _ h₂).mem_nhds (Subgroup.one_mem _)
  filter_upwards [(Filter.eventually_all_finite hs).mpr fun ξ _ ↦ h₁ ξ] with g hg
  exact (mem_fixingSubgroup_iff _).mpr hg

/-- **Corollary 1.3 (ii) of the paper.** Let `P` be a closed group of permutations of a countable
set `N`, for example the automorphism group of a countable structure. Then every isomorphism of
abstract groups from the automorphism group of `M` to `P` is a homeomorphism. -/
theorem continuous_mulEquiv (hM : RecursivelySaturated ℒₒᵣ M) {N : Type} [Countable N]
    [TopologicalSpace N] [DiscreteTopology N] {P : Subgroup (Equiv.Perm N)}
    (hP : IsClosed (P : Set (Equiv.Perm N))) (f : aut M ≃* P) :
    Continuous f ∧ Continuous f.symm := by
  have hcount {X : Type} [Countable X] : #X < 𝔠 :=
    Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum
  have : PolishSpace P := hP.polishSpace
  have hf : Continuous f := (continuous_of_monoidHom hM (X := N) hcount
    (P.subtype.comp f.toMonoidHom)).subtype_mk _
  refine ⟨hf, continuous_of_continuousAt_one f.symm ?_⟩
  -- the image of the stabilizer of an element is a Borel subgroup of countable index
  intro V hV
  rw [map_one] at hV
  obtain ⟨a, ha⟩ := exists_stabilizer_subset le_rfl hV
  let U : Subgroup (aut M) := (MulAction.stabilizer (Equiv.Perm M) a).comap (aut M).subtype
  have hU : IsOpen (U : Set (aut M)) := isOpen_setOf_apply_eq (aut M) a a
  have hUi : #(aut M ⧸ U) < 𝔠 := ((mk_quotient_comap_le (aut M).subtype _).trans
    (Cardinal.mk_le_of_injective
      (MulAction.injective_ofQuotientStabilizer (Equiv.Perm M) a))).trans_lt hcount
  borelize ↥(aut M)
  borelize ↥P
  have h₁ : MeasurableSet (U.comap f.symm.toMonoidHom : Set P) := by
    have h₂ := hU.measurableSet.image_of_continuousOn_injOn hf.continuousOn f.injective.injOn
    convert h₂ using 1
    ext x
    exact ⟨fun hx ↦ ⟨f.symm x, hx, f.apply_symm_apply x⟩, by
      rintro ⟨y, hy, rfl⟩
      change f.symm (f y) ∈ U
      rwa [f.symm_apply_apply]⟩
  have h₂ := Subgroup.isOpen_of_measurableSet_of_mk_quotient_lt _ h₁
    ((mk_quotient_comap_le f.symm.toMonoidHom U).trans_lt hUi)
  exact Filter.mem_of_superset (h₂.mem_nhds (Subgroup.one_mem _)) fun x hx ↦ ha _ hx

end Topology

/-- **Corollary 1.3 (iii) of the paper.** The automorphism group has no proper normal subgroup of
index less than the continuum. -/
theorem eq_top_of_normal (hM : RecursivelySaturated ℒₒᵣ M) (S : Subgroup (aut M)) [S.Normal]
    (hS : #(aut M ⧸ S) < 𝔠) : S = ⊤ := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have hopen := isOpen_of_mk_quotient_lt hM S hS
  obtain ⟨a, ha⟩ := (isOpen_iff_exists_stabilizer le_rfl).mp hopen
  -- the group `T` is contained in `S`
  have hT (t : aut M) (ht : GermTrivial (t : Equiv.Perm M)) : t ∈ S := by
    obtain ⟨d, -, ht⟩ := ht
    let ι : stab (insert 0 (Set.Iic d)) →* aut M := Subgroup.inclusion (stab_le_aut _)
    have h₁ : IsOpen (S.comap ι : Set (stab (insert 0 (Set.Iic d)))) :=
      (isOpen_iff_exists_stabilizer (stab_le_aut _)).mpr ⟨a, fun x hx ↦ ha (ι x) hx⟩
    have h₂ := eq_top_of_isOpen_of_normal hM d 0 (S.comap ι) h₁
    have h₃ : (t : Equiv.Perm M) ∈ stab (insert 0 (Set.Iic d)) := by
      rwa [Set.insert_eq_of_mem (by simp)]
    have h₄ : (⟨t, h₃⟩ : stab (insert 0 (Set.Iic d))) ∈ S.comap ι := h₂ ▸ Subgroup.mem_top _
    exact h₄
  -- the group `T` is dense
  refine eq_top_iff.mpr fun g _ ↦ ?_
  obtain ⟨t, ht, htT, hta⟩ := exists_germTrivial_apply_eq hM g.2 a
  have h₁ : (⟨t, ht⟩ : aut M)⁻¹ * g ∈ S := ha (⟨t, ht⟩⁻¹ * g) (by
    change t⁻¹ ((g : Equiv.Perm M) a) = a
    rw [← hta]
    simp)
  have h₂ := S.mul_mem (hT ⟨t, ht⟩ htT) h₁
  rwa [mul_inv_cancel_left] at h₂

end P0032
