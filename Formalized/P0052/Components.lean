module

public import Formalized.P0052.Splittings
public import Mathlib.Data.Set.Countable

/-!
# P0052: components of a family of balls

Let `𝓑` be a family of balls on a set `X`. A ball `C` *lies finitely below* a ball `A`
(`P0052.FinBelow`) if `C ⊆ A`, there are only finitely many balls between `C` and `A`, and all of
them except possibly `C` have splittings. Two balls belong to the same component if they lie
finitely below a common ball (`P0052.component`).

The components are the connected components of the graph in which every ball with a splitting is
joined to its children. In this file we work with the relation `FinBelow` and not with paths in the
graph, and we do not prove this description.

* `P0052.IsBallFamily.finBelow_trans`: the relation `FinBelow` is transitive.
* `P0052.IsBallFamily.component_eq_of_mem`: the components form a partition of `𝓑`.
* `P0052.IsBallFamily.surrounds_of_subset`: a ball that contains a member of a component belongs to
  the component or contains all its members.
* `P0052.IsBallFamily.countable_component`: every component is countable.
* `P0052.component_image`: components are preserved by permutations of `X` that preserve `𝓑`.
-/

@[expose] public section

namespace P0052

variable {X : Type*} {𝓑 : Set (Set X)}

/-! ### The relation `FinBelow` -/

/-- Every ball lies finitely below itself. -/
theorem FinBelow.refl {B : Set X} (hB : B ∈ 𝓑) : FinBelow 𝓑 B B where
  left_mem := hB
  right_mem := hB
  subset := subset_rfl
  finite := (Set.finite_singleton B).subset fun _ hD => hD.2.2.antisymm hD.2.1
  exists_isSplitting _ _ hBD hDB := absurd hDB hBD.not_subset

/-- If `E` is a ball between `B` and `D`, and `B` lies finitely below `D`, then `B` lies finitely
below `E`. -/
theorem FinBelow.of_subset_right {B D E : Set X} (h : FinBelow 𝓑 B D) (hE : E ∈ 𝓑) (hBE : B ⊆ E)
    (hED : E ⊆ D) : FinBelow 𝓑 B E where
  left_mem := h.left_mem
  right_mem := hE
  subset := hBE
  finite := h.finite.subset fun _ hF => ⟨hF.1, hF.2.1, hF.2.2.trans hED⟩
  exists_isSplitting F hF hBF hFE := h.exists_isSplitting F hF hBF (hFE.trans hED)

/-- If `E` is a ball between `B` and `D`, and `B` lies finitely below `D`, then `E` lies finitely
below `D`. -/
theorem FinBelow.of_subset_left {B D E : Set X} (h : FinBelow 𝓑 B D) (hE : E ∈ 𝓑) (hBE : B ⊆ E)
    (hED : E ⊆ D) : FinBelow 𝓑 E D where
  left_mem := hE
  right_mem := h.right_mem
  subset := hED
  finite := h.finite.subset fun _ hF => ⟨hF.1, hBE.trans hF.2.1, hF.2.2⟩
  exists_isSplitting F hF hEF hFD := h.exists_isSplitting F hF (hBE.trans_ssubset hEF) hFD

namespace IsBallFamily

variable (h𝓑 : IsBallFamily 𝓑)

include h𝓑

/-- The relation `FinBelow` is transitive. A ball between `C` and `A` is comparable with `D`. -/
theorem finBelow_trans {C D A : Set X} (h₁ : FinBelow 𝓑 C D) (h₂ : FinBelow 𝓑 D A) :
    FinBelow 𝓑 C A := by
  have hcomp (E : Set X) (hE : E ∈ 𝓑) (hCE : C ⊆ E) : E ⊆ D ∨ D ⊆ E :=
    h𝓑.subset_or_subset_of_subset hE h₁.right_mem h₁.left_mem hCE h₁.subset
  refine ⟨h₁.left_mem, h₂.right_mem, h₁.subset.trans h₂.subset, ?_, fun E hE hCE hEA => ?_⟩
  · refine (h₁.finite.union h₂.finite).subset fun E ⟨hE, hCE, hEA⟩ => ?_
    exact (hcomp E hE hCE).imp (fun h => ⟨hE, hCE, h⟩) fun h => ⟨hE, h, hEA⟩
  · by_cases hED : E ⊆ D
    · exact h₁.exists_isSplitting E hE hCE hED
    · exact h₂.exists_isSplitting E hE ⟨(hcomp E hE hCE.subset).resolve_left hED, hED⟩ hEA

/-- If a ball lies finitely below two balls, then one of these two lies finitely below the other. -/
theorem finBelow_or_finBelow {B D D' : Set X} (h : FinBelow 𝓑 B D) (h' : FinBelow 𝓑 B D') :
    FinBelow 𝓑 D D' ∨ FinBelow 𝓑 D' D :=
  (h𝓑.subset_or_subset_of_subset h.right_mem h'.right_mem h.left_mem h.subset h'.subset).imp
    (h'.of_subset_left h.right_mem h.subset) (h.of_subset_left h'.right_mem h'.subset)

/-! ### Components -/

omit h𝓑 in
/-- A ball belongs to its component. -/
theorem mem_component_self (_ : IsBallFamily 𝓑) {B : Set X} (hB : B ∈ 𝓑) : B ∈ component 𝓑 B :=
  ⟨B, .refl hB, .refl hB⟩

omit h𝓑 in
/-- The relation of belonging to the same component is symmetric. -/
theorem mem_component_comm {B C : Set X} : C ∈ component 𝓑 B ↔ B ∈ component 𝓑 C :=
  exists_congr fun _ => and_comm

/-- The relation of belonging to the same component is transitive. -/
theorem mem_component_trans {B C E : Set X} (hC : C ∈ component 𝓑 B) (hE : E ∈ component 𝓑 C) :
    E ∈ component 𝓑 B := by
  obtain ⟨D, hBD, hCD⟩ := hC
  obtain ⟨D', hCD', hED'⟩ := hE
  rcases h𝓑.finBelow_or_finBelow hCD hCD' with h | h
  exacts [⟨D', h𝓑.finBelow_trans hBD h, hED'⟩, ⟨D, hBD, h𝓑.finBelow_trans hED' h⟩]

/-- If a ball `C` belongs to the component of `B`, then `B` and `C` have the same component. -/
theorem component_eq_of_mem {B C : Set X} (hC : C ∈ component 𝓑 B) :
    component 𝓑 C = component 𝓑 B :=
  Set.Subset.antisymm (fun _ hE => h𝓑.mem_component_trans hC hE)
    fun _ hE => h𝓑.mem_component_trans (mem_component_comm.1 hC) hE

/-- A ball that contains a member of a component belongs to the component or surrounds it. -/
theorem surrounds_of_subset {B C D : Set X} (hC : C ∈ component 𝓑 B) (hD : D ∈ 𝓑) (hCD : C ⊆ D)
    (hDB : D ∉ component 𝓑 B) : Surrounds D (component 𝓑 B) := by
  refine ⟨hDB, fun C' hC' => ?_⟩
  obtain ⟨E, hCE, hC'E⟩ := h𝓑.mem_component_trans (mem_component_comm.1 hC) hC'
  rcases h𝓑.subset_or_subset_of_subset hD hCE.right_mem hCE.left_mem hCD hCE.subset with h | h
  · refine absurd (h𝓑.mem_component_trans hC ⟨E, hCE, ?_⟩) hDB
    exact hCE.of_subset_left hD hCD h
  · exact hC'E.subset.trans h

/-- For a given ball `D` and a given number `n` there are only finitely many balls `C` such that `C`
lies finitely below `D` and there are at most `n` balls between `C` and `D`, where `C` and `D` are
counted, too. Each of them except `D` lies in one of the finitely many children of `D`. -/
theorem finite_finBelow (n : ℕ) (D : Set X) :
    {C | FinBelow 𝓑 C D ∧ {E ∈ 𝓑 | C ⊆ E ∧ E ⊆ D}.ncard ≤ n}.Finite := by
  induction n generalizing D with
  | zero =>
    refine Set.finite_empty.subset fun C hC => ?_
    have := (Set.ncard_eq_zero hC.1.finite).1 (Nat.le_zero.1 hC.2)
    exact this.subset (show C ∈ {E ∈ 𝓑 | C ⊆ E ∧ E ⊆ D} from
      ⟨hC.1.left_mem, subset_rfl, hC.1.subset⟩)
  | succ n ih =>
    by_cases hsplit : ∃ 𝒞, IsSplitting 𝓑 D 𝒞
    · obtain ⟨𝒞, h𝒞⟩ := hsplit
      have hchild : {D₁ | IsChild 𝓑 D₁ D}.Finite :=
        Set.finite_of_encard_le_coe (h𝓑.encard_isChild_le h𝒞)
      refine ((Set.finite_singleton D).union (hchild.biUnion fun D₁ _ => ih D₁)).subset ?_
      rintro C ⟨hC, hcard⟩
      by_cases hCD : C = D
      · exact .inl hCD
      · -- `C` is contained in a child `D₁` of `D`
        obtain ⟨D₁, hD₁, hCD₁⟩ := h𝓑.exists_isChild hC.right_mem h𝒞 hC.left_mem
          (hC.subset.ssubset_of_ne hCD)
        refine .inr (Set.mem_biUnion (show D₁ ∈ {D₁ | IsChild 𝓑 D₁ D} from hD₁)
          ⟨hC.of_subset_right hD₁.1 hCD₁ hD₁.2.1.subset, Nat.le_of_lt_succ ?_⟩)
        have hlt : {E ∈ 𝓑 | C ⊆ E ∧ E ⊆ D₁} ⊂ {E ∈ 𝓑 | C ⊆ E ∧ E ⊆ D} :=
          ⟨fun E hE => ⟨hE.1, hE.2.1, hE.2.2.trans hD₁.2.1.subset⟩, fun h =>
            hD₁.2.1.not_subset (h ⟨hC.right_mem, hC.subset, subset_rfl⟩).2.2⟩
        exact (Set.ncard_lt_ncard hlt hC.finite).trans_le hcard
    · refine (Set.finite_singleton D).subset fun C hC => ?_
      by_contra hCD
      exact hsplit (hC.1.exists_isSplitting D hC.1.right_mem (hC.1.subset.ssubset_of_ne hCD)
        subset_rfl)

/-- Every component is countable: there are only countably many balls `D` such that `B` lies
finitely below `D`, and for each of them only countably many balls lie finitely below `D`. -/
theorem countable_component (B : Set X) : (component 𝓑 B).Countable := by
  have hup : {D | FinBelow 𝓑 B D}.Countable := by
    -- These balls form a chain. They are determined by the number of balls between `B` and them.
    refine Set.MapsTo.countable_of_injOn (f := fun D => {E ∈ 𝓑 | B ⊆ E ∧ E ⊆ D}.ncard)
      (Set.mapsTo_univ _ _) ?_ (Set.countable_univ (α := ℕ))
    have key {D D' : Set X} (hD : FinBelow 𝓑 B D) (hD' : FinBelow 𝓑 B D') (hDD' : D ⊆ D')
        (h : {E ∈ 𝓑 | B ⊆ E ∧ E ⊆ D}.ncard = {E ∈ 𝓑 | B ⊆ E ∧ E ⊆ D'}.ncard) : D = D' := by
      have : {E ∈ 𝓑 | B ⊆ E ∧ E ⊆ D} = {E ∈ 𝓑 | B ⊆ E ∧ E ⊆ D'} :=
        Set.eq_of_subset_of_ncard_le (fun E hE => ⟨hE.1, hE.2.1, hE.2.2.trans hDD'⟩) h.ge
          hD'.finite
      exact hDD'.antisymm (this.symm.subset
        (show D' ∈ {E ∈ 𝓑 | B ⊆ E ∧ E ⊆ D'} from ⟨hD'.right_mem, hD'.subset, subset_rfl⟩)).2.2
    intro D hD D' hD' h
    rcases h𝓑.subset_or_subset_of_subset hD.right_mem hD'.right_mem hD.left_mem hD.subset
      hD'.subset with h' | h'
    exacts [key hD hD' h' h, (key hD' hD h' h.symm).symm]
  have hdown (D : Set X) : {C | FinBelow 𝓑 C D}.Countable := by
    refine (Set.countable_iUnion fun n => (h𝓑.finite_finBelow n D).countable).mono fun C hC => ?_
    exact Set.mem_iUnion.2 ⟨_, hC, le_rfl⟩
  refine (hup.biUnion fun D _ => hdown D).mono ?_
  rintro C ⟨D, hBD, hCD⟩
  exact Set.mem_biUnion (show D ∈ {D | FinBelow 𝓑 B D} from hBD) hCD

end IsBallFamily

/-! ### Symmetries -/

section Image

variable {σ : X ≃ X} (hσ : ∀ B, σ '' B ∈ 𝓑 ↔ B ∈ 𝓑)

include hσ

/-- The images of the members of a splitting of `A` form a splitting of the image of `A`. -/
theorem IsSplitting.image [DecidableEq (Set X)] {A : Set X} {𝒞 : Finset (Set X)}
    (h : IsSplitting 𝓑 A 𝒞) : IsSplitting 𝓑 (σ '' A) (𝒞.image (σ '' ·)) where
  mem := Finset.forall_mem_image.2 fun C hC => (hσ C).2 (h.mem C hC)
  ssubset := Finset.forall_mem_image.2 fun C hC =>
    σ.injective.image_strictMono (h.ssubset C hC)
  pairwiseDisjoint := by
    rw [Finset.coe_image]
    rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hne
    exact (Set.disjoint_image_iff σ.injective).2
      (h.pairwiseDisjoint hC hD fun h' => hne (h' ▸ rfl))
  sUnion_eq := by rw [Finset.coe_image, ← Set.image_sUnion, h.sUnion_eq]

/-- The relation `FinBelow` is preserved by permutations that preserve the family of balls. -/
theorem FinBelow.image {C A : Set X} (h : FinBelow 𝓑 C A) : FinBelow 𝓑 (σ '' C) (σ '' A) where
  left_mem := (hσ C).2 h.left_mem
  right_mem := (hσ A).2 h.right_mem
  subset := Set.image_mono h.subset
  finite := by
    refine (h.finite.image (σ '' ·)).subset ?_
    rintro D ⟨hD, hCD, hDA⟩
    obtain ⟨D, rfl⟩ := σ.surjective.image_surjective D
    exact ⟨D, ⟨(hσ D).1 hD, (Set.image_subset_image_iff σ.injective).1 hCD,
      (Set.image_subset_image_iff σ.injective).1 hDA⟩, rfl⟩
  exists_isSplitting D hD hCD hDA := by
    classical
    obtain ⟨D, rfl⟩ := σ.surjective.image_surjective D
    have hsub {S T : Set X} : σ '' S ⊆ σ '' T ↔ S ⊆ T := Set.image_subset_image_iff σ.injective
    obtain ⟨𝒞, h𝒞⟩ := h.exists_isSplitting D ((hσ D).1 hD)
      ⟨hsub.1 hCD.1, fun h' => hCD.2 (hsub.2 h')⟩ (hsub.1 hDA)
    exact ⟨_, h𝒞.image hσ⟩

/-- The image of `C` lies finitely below the image of `A` if and only if `C` lies finitely below
`A`. -/
theorem finBelow_image_iff {C A : Set X} : FinBelow 𝓑 (σ '' C) (σ '' A) ↔ FinBelow 𝓑 C A := by
  refine ⟨fun h => ?_, fun h => h.image hσ⟩
  have := h.image (σ := σ.symm) fun B => by rw [← hσ, σ.image_symm_image]
  rwa [σ.symm_image_image, σ.symm_image_image] at this

/-- Components are preserved by permutations of `X` that preserve the family of balls. -/
theorem component_image (B : Set X) : component 𝓑 (σ '' B) = (σ '' ·) '' component 𝓑 B := by
  ext E
  obtain ⟨E, rfl⟩ := σ.surjective.image_surjective E
  rw [σ.injective.image_injective.mem_set_image]
  constructor
  · rintro ⟨D, hBD, hED⟩
    obtain ⟨D, rfl⟩ := σ.surjective.image_surjective D
    exact ⟨D, (finBelow_image_iff hσ).1 hBD, (finBelow_image_iff hσ).1 hED⟩
  · rintro ⟨D, hBD, hED⟩
    exact ⟨σ '' D, hBD.image hσ, hED.image hσ⟩

end Image

end P0052
