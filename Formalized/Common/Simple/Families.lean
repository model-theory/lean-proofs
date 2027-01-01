module

public import Formalized.Common.Simple.Calculus
import Mathlib.Data.Finset.Max

/-!
# Independent families in simple theories

Let `𝕄` be a monster model of a simple theory. A family `uᵢ` of small sets is *independent over* `C`
if the union of the `uᵢ` with `i ∈ s` is independent over `C` from the union of the `uᵢ` with
`i ∈ t`, for all disjoint sets `s` and `t` of indices.

* `FirstOrder.Language.IndepFam`: independent families.
* `FirstOrder.Language.IndepFam.of_forall_lt`: it is enough that each member is independent from the
  earlier ones.
* `FirstOrder.Language.IndepFam.attach`: new elements are added to the members of the family.
* `FirstOrder.Language.IndepFam.descend`, `FirstOrder.Language.IndepFam.ascend`: change of the base.
* `FirstOrder.Language.Dominates`: `A` dominates `B` over `C` if everything that is independent from
  `A` over `C` is independent from `B`.
* `FirstOrder.Language.IndepFam.dominates`: the members of an independent family can be replaced by
  sets that they dominate.
* `FirstOrder.Language.exists_attached`: copies of sets that are independent from each other and
  from everything that is given.
* `FirstOrder.Language.IndepFam.exists_conjOver`: the independence theorem for finite families.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A B C D W : Set 𝕄} {ι : Type u₁}
  {ι' : Type u₂} {u u' v : ι → Set 𝕄}

instance (priority := 40) SmallerThan.coe_set {κ : Cardinal.{w}} [SmallerThan κ ι] (s : Set ι) :
    SmallerThan κ s :=
  .of_injective _ Subtype.val_injective

instance SmallerThan.biUnion {κ : Cardinal.{w}} [RegularUncountable κ]
    [∀ i, SmallerThan κ (u i)] (s : Set ι) [SmallerThan κ s] : SmallerThan κ ↥(⋃ i ∈ s, u i) := by
  rw [biUnion_eq_iUnion]
  infer_instance

instance SmallerThan.option {κ : Cardinal.{w}} [RegularUncountable κ] [SmallerThan κ ι] :
    SmallerThan κ (Option ι) :=
  .of_injective _ (_root_.Equiv.optionEquivSumPUnit.{0} ι).injective

/-- A finite subset of the union of the `uᵢ` with `i ∈ s` is contained in a finite part of the
union. -/
theorem exists_finset_subset_biUnion (hA : A.Finite) {s : Set ι} (h : A ⊆ ⋃ i ∈ s, u i) :
    ∃ F : Finset ι, (F : Set ι) ⊆ s ∧ A ⊆ ⋃ i ∈ (F : Set ι), u i := by
  classical
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a A _ _ ih =>
    rw [insert_subset_iff] at h
    obtain ⟨F, hF, hAF⟩ := ih h.2
    obtain ⟨i, hi, ha⟩ := mem_iUnion₂.1 h.1
    refine ⟨insert i F, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset hi hF
    · rw [Finset.coe_insert, biUnion_insert]
      exact insert_subset (.inl ha) (hAF.trans subset_union_right)

variable (L) in
/-- The family `uᵢ` is **independent over `C`**: for disjoint sets `s` and `t` of indices the union
of the `uᵢ` with `i ∈ s` is independent over `C` from the union of the `uᵢ` with `i ∈ t`. -/
def IndepFam (C : Set 𝕄) (u : ι → Set 𝕄) : Prop :=
  ∀ s t : Set ι, Disjoint s t → L.ForkIndep C (⋃ i ∈ s, u i) (⋃ i ∈ t, u i)

variable (L) in
/-- `A` **dominates** `B` over `C`: if `A` is independent from a set over `C`, then `B` is
independent from this set over `C`. -/
def Dominates (C A B : Set 𝕄) : Prop :=
  ∀ E : Set 𝕄, L.ForkIndep C A E → L.ForkIndep C B E

namespace Dominates

theorem of_subset (h : B ⊆ A) : L.Dominates C A B := fun _ hE => hE.mono_left h

theorem trans (h : L.Dominates C A B) (h' : L.Dominates C B D) : L.Dominates C A D :=
  fun E hE => h' E (h E hE)

theorem image (h : L.Dominates C A B) {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes C) :
    L.Dominates C (σ '' A) (σ '' B) := by
  intro E hE
  have := hE.image_of_fixes forkSmall_isInvariant hσ.symm
  rw [Equiv.symm_image_image] at this
  simpa using (h _ this).image_of_fixes forkSmall_isInvariant hσ

end Dominates

namespace IndepFam

/-- The usual form in which the independence of a family is used. -/
theorem forkIndep (h : L.IndepFam C u) {s t : Set ι} (hst : Disjoint s t)
    (hA : A ⊆ ⋃ i ∈ s, u i) (hB : B ⊆ C ∪ ⋃ i ∈ t, u i) : L.ForkIndep C A B :=
  (h s t hst).mono hA hB

theorem mono (h : L.IndepFam C u) (hu : ∀ i, u' i ⊆ u i) : L.IndepFam C u' := fun _ _ hst =>
  h.forkIndep hst (iUnion₂_mono fun i _ => hu i)
    ((iUnion₂_mono fun i _ => hu i).trans subset_union_right)

theorem comp_injective (h : L.IndepFam C u) {f : ι' → ι} (hf : Function.Injective f) :
    L.IndepFam C fun j => u (f j) := fun s t hst => by
  have := h (f '' s) (f '' t) ((disjoint_image_iff hf).2 hst)
  rwa [biUnion_image, biUnion_image] at this

/-- The members of an independent family can be put together in groups. -/
theorem group (h : L.IndepFam C u) (f : ι → ι') :
    L.IndepFam C fun k => ⋃ i ∈ f ⁻¹' {k}, u i := fun s t hst => by
  have key (s : Set ι') : (⋃ k ∈ s, ⋃ i ∈ f ⁻¹' {k}, u i) ⊆ ⋃ i ∈ f ⁻¹' s, u i := by
    refine iUnion₂_subset fun k hk => iUnion₂_subset fun i hi => ?_
    exact subset_biUnion_of_mem (u := u) (show f i ∈ s from (show f i = k from hi) ▸ hk)
  exact h.forkIndep (hst.preimage f) (key s) ((key t).trans subset_union_right)

theorem image (h : L.IndepFam C u) {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes C) :
    L.IndepFam C fun i => σ '' u i := fun s t hst => by
  have := (h s t hst).image_of_fixes forkSmall_isInvariant hσ
  rwa [image_iUnion₂, image_iUnion₂] at this

/-- An automorphism maps independent families to independent families. -/
theorem image_base (h : L.IndepFam C u) (σ : 𝕄 ≃[L] 𝕄) :
    L.IndepFam (σ '' C) fun i => σ '' u i := fun s t hst => by
  have := (h s t hst).image forkSmall_isInvariant σ
  rwa [image_iUnion₂, image_iUnion₂] at this

/-- Independence of a family is a property of its finite parts. -/
theorem of_finset
    (h : ∀ F G : Finset ι, Disjoint F G →
      L.ForkIndep C (⋃ i ∈ (F : Set ι), u i) (⋃ i ∈ (G : Set ι), u i)) : L.IndepFam C u := by
  intro s t hst
  refine .of_forall_finite_left fun A hA hfin => .of_forall_finite_right fun B hB hfin' => ?_
  obtain ⟨F, hF, hAF⟩ := exists_finset_subset_biUnion hfin hA
  obtain ⟨G, hG, hBG⟩ := exists_finset_subset_biUnion hfin' hB
  exact (h F G (Finset.disjoint_coe.1 (hst.mono hF hG))).mono hAF (hBG.trans subset_union_right)

end IndepFam

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄]
  [SmallerThan κ C] [SmallerThan κ ι] [∀ i, SmallerThan κ (u i)] [∀ i, SmallerThan κ (v i)]

include κ

/-- If `A` dominates `B` over `C` and is independent from `D ⊇ C` over `C`, then `A` dominates `B`
over `D`. -/
theorem Dominates.mono_base [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ D]
    (h : L.Dominates C A B) (hCD : C ⊆ D) (hA : L.ForkIndep C A D) : L.Dominates D A B := by
  refine fun E hE => .of_forall_finite_right fun E₀ hE₀ hfin => ?_
  have := hfin.to_subtype
  have h₁ : L.ForkIndep D A E₀ := hE.mono_right hE₀
  have h₂ : L.ForkIndep C B (D ∪ E₀) := h _ (by indep only [h₁, hA, hCD])
  indep only [h₂, hCD]

namespace IndepFam

omit [SmallerThan κ ι] [∀ i, SmallerThan κ (v i)] in
/-- A family is independent if each member is independent from the earlier ones. -/
theorem of_forall_lt [LinearOrder ι]
    (h : ∀ i, L.ForkIndep C (u i) (⋃ j ∈ Iio i, u j)) : L.IndepFam C u := by
  classical
  -- we put the elements of two finite sets one after the other into the two unions
  have key (H : Finset ι) : ∀ F G : Finset ι, Disjoint F G → F ⊆ H → G ⊆ H →
      L.ForkIndep C (⋃ i ∈ (F : Set ι), u i) (⋃ i ∈ (G : Set ι), u i) := by
    induction H using Finset.induction_on_max with
    | empty =>
      intro F G _ hF _
      rw [Finset.subset_empty.1 hF]
      exact forkIndep_of_subset (by simp) _
    | insert m H hm ih =>
      have step (F G : Finset ι) (hFG : Disjoint F G) (hF : F ⊆ insert m H) (hG : G ⊆ insert m H)
          (hmF : m ∈ F) : L.ForkIndep C (⋃ i ∈ (F : Set ι), u i) (⋃ i ∈ (G : Set ι), u i) := by
        have hF' : F.erase m ⊆ H := Finset.subset_insert_iff.1 hF
        have hG' : G ⊆ H := fun i hi => (Finset.mem_insert.1 (hG hi)).resolve_left
          fun him => Finset.disjoint_left.1 hFG hmF (him ▸ hi)
        have h₁ := ih (F.erase m) G (hFG.mono_left (Finset.erase_subset _ _)) hF' hG'
        have h₂ : L.ForkIndep C (u m) ((⋃ i ∈ (F.erase m : Set ι), u i) ∪
            ⋃ i ∈ (G : Set ι), u i) := (h m).mono_right <| union_subset
          (biUnion_subset_biUnion_left fun i hi => hm i (hF' hi))
          (biUnion_subset_biUnion_left fun i hi => hm i (hG' hi))
        rw [← Finset.insert_erase hmF, Finset.coe_insert, biUnion_insert]
        indep only [h₁, h₂]
      intro F G hFG hF hG
      by_cases hmF : m ∈ F
      · exact step F G hFG hF hG hmF
      by_cases hmG : m ∈ G
      · exact (step G F hFG.symm hG hF hmG).symm
      exact ih F G hFG ((Finset.subset_insert_iff_of_notMem hmF).1 hF)
        ((Finset.subset_insert_iff_of_notMem hmG).1 hG)
  exact .of_finset fun F G hFG => key (F ∪ G) F G hFG Finset.subset_union_left
    Finset.subset_union_right

omit [SmallerThan κ ι] [∀ i, SmallerThan κ (v i)] in
/-- A family is independent if each member is independent from the union of the others. -/
theorem of_forall_ne (h : ∀ i, L.ForkIndep C (u i) (⋃ j ∈ ({i}ᶜ : Set ι), u j)) :
    L.IndepFam C u := by
  classical
  refine .of_finset fun F G hFG => ?_
  induction F using Finset.induction_on with
  | empty => exact forkIndep_of_subset (by simp) _
  | insert m F hm ih =>
    rw [Finset.disjoint_insert_left] at hFG
    have h₁ := ih hFG.2
    have h₂ : L.ForkIndep C (u m) ((⋃ i ∈ (F : Set ι), u i) ∪ ⋃ i ∈ (G : Set ι), u i) :=
      (h m).mono_right <| union_subset
        (biUnion_subset_biUnion_left fun i hi => ne_of_mem_of_not_mem hi hm)
        (biUnion_subset_biUnion_left fun i hi => ne_of_mem_of_not_mem hi hFG.1)
    rw [Finset.coe_insert, biUnion_insert]
    indep only [h₁, h₂]

omit [∀ i, SmallerThan κ (v i)] in
/-- One member of an independent family can be replaced by a set that is independent from the other
members. -/
theorem update [DecidableEq ι] (h : L.IndepFam C u) (m : ι) [SmallerThan κ A]
    (hA : L.ForkIndep C A (⋃ j ∈ ({m}ᶜ : Set ι), u j)) :
    L.IndepFam C (Function.update u m A) := by
  have hsub (s : Set ι) (hm : m ∉ s) : (⋃ i ∈ s, Function.update u m A i) = ⋃ i ∈ s, u i :=
    iUnion₂_congr fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hm) _ _
  have step (s t : Set ι) (hst : Disjoint s t) (hm : m ∈ s) :
      L.ForkIndep C (⋃ i ∈ s, Function.update u m A i) (⋃ i ∈ t, Function.update u m A i) := by
    have hmt : m ∉ t := disjoint_left.1 hst hm
    have h₁ := h (s \ {m}) t (hst.mono_left sdiff_subset)
    have h₂ : L.ForkIndep C A ((⋃ i ∈ s \ {m}, u i) ∪ ⋃ i ∈ t, u i) :=
      hA.mono_right <| union_subset (biUnion_subset_biUnion_left fun i hi => hi.2)
        (biUnion_subset_biUnion_left fun i hi => ne_of_mem_of_not_mem hi hmt)
    have hs : (⋃ i ∈ s, Function.update u m A i) = A ∪ ⋃ i ∈ s \ {m}, u i := by
      conv_lhs => rw [← insert_sdiff_self_of_mem hm, biUnion_insert, Function.update_self]
      rw [hsub (s \ {m}) fun h => h.2 rfl]
    rw [hs, hsub t hmt]
    indep only [h₁, h₂]
  intro s t hst
  by_cases hms : m ∈ s
  · exact step s t hst hms
  by_cases hmt : m ∈ t
  · have := step t s hst.symm hmt
    have : ∀ i, SmallerThan κ ↥(Function.update u m A i) := fun i => by
      by_cases hi : i = m
      · subst hi
        rwa [Function.update_self]
      · rw [Function.update_of_ne hi]
        infer_instance
    exact ForkIndep.symm ‹_›
  rw [hsub s hms, hsub t hmt]
  exact h s t hst

omit [∀ i, SmallerThan κ (v i)] in
/-- A new member. -/
theorem option (h : L.IndepFam C u) [SmallerThan κ A] (hA : L.ForkIndep C A (⋃ i, u i)) :
    L.IndepFam C fun o : Option ι => o.elim A u := by
  classical
  have hsmall : ∀ o : Option ι, SmallerThan κ ↥(o.elim A u) := by
    rintro (_ | i) <;> dsimp only [Option.elim] <;> infer_instance
  refine of_forall_ne ?_
  rintro (_ | i)
  · refine hA.mono_right (iUnion₂_subset ?_)
    rintro (_ | i) hi
    · exact absurd rfl hi
    · exact subset_iUnion u i
  · have h₁ : L.ForkIndep C A (u i ∪ ⋃ j ∈ ({i}ᶜ : Set ι), u j) := hA.mono_right <|
      union_subset (subset_iUnion u i) (iUnion₂_subset fun j _ => subset_iUnion u j)
    have h₂ : L.ForkIndep C (u i) (⋃ j ∈ ({i}ᶜ : Set ι), u j) :=
      h.forkIndep (s := {i}) (disjoint_compl_right) (by simp) subset_union_right
    have h₃ : L.ForkIndep C (u i) (A ∪ ⋃ j ∈ ({i}ᶜ : Set ι), u j) := by indep only [h₁, h₂]
    refine h₃.mono_right (iUnion₂_subset ?_)
    rintro (_ | j) hj
    · exact subset_union_left
    · refine Subset.trans ?_ subset_union_right
      exact subset_biUnion_of_mem (u := u) (show j ∈ ({i}ᶜ : Set ι) from fun h => hj (by simp_all))

/-- New elements are added to the members of an independent family. -/
theorem attach [Finite ι] (h : L.IndepFam C u)
    (hv : ∀ i, L.ForkIndep (C ∪ u i) (v i) (⋃ j ∈ ({i}ᶜ : Set ι), (u j ∪ v j))) :
    L.IndepFam C fun i => u i ∪ v i := by
  classical
  -- we add the elements to one member after the other
  have key (F : Finset ι) : L.IndepFam C fun i => if i ∈ F then u i ∪ v i else u i := by
    induction F using Finset.induction_on with
    | empty => simpa using h
    | insert m F hm ih =>
      have hsmall : ∀ i, SmallerThan κ ↥(if i ∈ F then u i ∪ v i else u i) := fun i => by
        split_ifs <;> infer_instance
      have hsub : (⋃ j ∈ ({m}ᶜ : Set ι), if j ∈ F then u j ∪ v j else u j) ⊆
          ⋃ j ∈ ({m}ᶜ : Set ι), (u j ∪ v j) := by
        refine iUnion₂_mono fun j _ => ?_
        split_ifs
        · exact Subset.rfl
        · exact subset_union_left
      have h₁ : L.ForkIndep C (u m) (⋃ j ∈ ({m}ᶜ : Set ι), if j ∈ F then u j ∪ v j else u j) :=
        ih.forkIndep (s := {m}) disjoint_compl_right (by simp [hm]) subset_union_right
      have h₂ := (hv m).mono_right hsub
      convert ih.update m (A := u m ∪ v m) (by indep only [h₁, h₂]) using 2 with i
      by_cases hi : i = m
      · subst hi
        simp
      · simp [hi]
  obtain ⟨_⟩ := nonempty_fintype ι
  simpa using key Finset.univ

omit [∀ i, SmallerThan κ (v i)] in
/-- If a family is independent over `C ∪ A`, and if its members are independent from `A` over `C`,
then the family is independent over `C`, and its union is independent from `A` over `C`. -/
theorem descend [SmallerThan κ A] (h : L.IndepFam (C ∪ A) u) (hA : ∀ i, L.ForkIndep C (u i) A) :
    L.IndepFam C u ∧ L.ForkIndep C (⋃ i, u i) A := by
  classical
  have key (F : Finset ι) : L.ForkIndep C (⋃ i ∈ (F : Set ι), u i) A := by
    induction F using Finset.induction_on with
    | empty => exact forkIndep_of_subset (by simp) _
    | insert m F hm ih =>
      have h₁ : L.ForkIndep (C ∪ A) (u m) (⋃ i ∈ (F : Set ι), u i) :=
        h.forkIndep (s := {m}) (by simpa using hm) (by simp) subset_union_right
      have h₂ := hA m
      rw [Finset.coe_insert, biUnion_insert]
      indep only [ih, h₁, h₂]
  have h' : L.ForkIndep C (⋃ i, u i) A := by
    refine .of_forall_finite_left fun B hB hfin => ?_
    obtain ⟨F, -, hF⟩ := exists_finset_subset_biUnion hfin (s := univ) (by simpa using hB)
    exact (key F).mono_left hF
  refine ⟨fun s t hst => ?_, h'⟩
  have h₁ := h s t hst
  have h₂ : L.ForkIndep C (⋃ i ∈ s, u i) A :=
    h'.mono_left (iUnion₂_subset fun i _ => subset_iUnion u i)
  indep only [h₁, h₂]

omit [∀ i, SmallerThan κ (v i)] in
/-- If the union of an independent family is independent from `D` over `C`, then the family is
independent over `C ∪ D`. -/
theorem ascend [SmallerThan κ D] (h : L.IndepFam C u) (hD : L.ForkIndep C (⋃ i, u i) D) :
    L.IndepFam (C ∪ D) u := by
  intro s t hst
  have h₁ := h s t hst
  have h₂ : L.ForkIndep C ((⋃ i ∈ s, u i) ∪ ⋃ i ∈ t, u i) D := hD.mono_left <|
    union_subset (iUnion₂_subset fun i _ => subset_iUnion u i)
      (iUnion₂_subset fun i _ => subset_iUnion u i)
  indep only [h₁, h₂]

/-- The members of a finite independent family can be replaced by sets that they dominate. -/
theorem of_dominates [Finite ι] (h : L.IndepFam C u) (hv : ∀ i, L.Dominates C (u i) (v i)) :
    L.IndepFam C v := by
  classical
  have key (F : Finset ι) : L.IndepFam C fun i => if i ∈ F then v i else u i := by
    induction F using Finset.induction_on with
    | empty => simpa using h
    | insert m F hm ih =>
      have hsmall : ∀ i, SmallerThan κ ↥(if i ∈ F then v i else u i) := fun i => by
        split_ifs <;> infer_instance
      have h₁ : L.ForkIndep C (u m) (⋃ j ∈ ({m}ᶜ : Set ι), if j ∈ F then v j else u j) :=
        ih.forkIndep (s := {m}) disjoint_compl_right (by simp [hm]) subset_union_right
      convert ih.update m (hv m _ h₁) using 2 with i
      by_cases hi : i = m
      · subst hi
        simp
      · simp [hi]
  obtain ⟨_⟩ := nonempty_fintype ι
  simpa using key Finset.univ

/-- The members of a finite independent family can be replaced by sets that they dominate. The
union of the old members dominates the union of the new ones. -/
theorem dominates [Finite ι] (h : L.IndepFam C u) (hv : ∀ i, L.Dominates C (u i) (v i)) :
    L.IndepFam C v ∧ L.Dominates C (⋃ i, u i) (⋃ i, v i) := by
  refine ⟨h.of_dominates hv, fun E hE => .of_forall_finite_right fun E₀ hE₀ hfin => ?_⟩
  have := hfin.to_subtype
  -- we regard `E₀` as a further member of the family
  have h₁ := h.option (ForkIndep.symm (hE.mono_right hE₀))
  have hu : ∀ o : Option ι, SmallerThan κ ↥(o.elim E₀ u) := by
    rintro (_ | i) <;> dsimp only [Option.elim] <;> infer_instance
  have hv' : ∀ o : Option ι, SmallerThan κ ↥(o.elim E₀ v) := by
    rintro (_ | i) <;> dsimp only [Option.elim] <;> infer_instance
  have h₂ : L.IndepFam C fun o : Option ι => o.elim E₀ v := h₁.of_dominates fun o => by
    cases o with
    | none => exact .of_subset Subset.rfl
    | some i => exact hv i
  refine h₂.forkIndep (s := {none}ᶜ) (t := {none}) disjoint_compl_left ?_ ?_
  · exact iUnion_subset fun i =>
      subset_biUnion_of_mem (u := fun o : Option ι => o.elim E₀ v) (x := some i) (by simp)
  · simp

omit [SmallerThan κ ι] in
/-- Let each member of an independent family consist of two parts that are independent. Then the
union of the first parts is independent from the union of the second parts. -/
theorem halves [Finite ι] (h : L.IndepFam C fun i => u i ∪ v i)
    (h' : ∀ i, L.ForkIndep C (u i) (v i)) : L.ForkIndep C (⋃ i, u i) (⋃ i, v i) := by
  classical
  have key (F : Finset ι) : L.ForkIndep C (⋃ i ∈ (F : Set ι), u i) (⋃ i ∈ (F : Set ι), v i) := by
    induction F using Finset.induction_on with
    | empty => exact forkIndep_of_subset (by simp) _
    | insert m F hm ih =>
      have h₁ : L.ForkIndep C (u m ∪ v m) ((⋃ i ∈ (F : Set ι), u i) ∪ ⋃ i ∈ (F : Set ι), v i) := by
        refine h.forkIndep (s := {m}) (t := F) (by simpa using hm) (by simp) ?_
        refine Subset.trans (union_subset ?_ ?_) subset_union_right
        · exact iUnion₂_mono fun i _ => subset_union_left
        · exact iUnion₂_mono fun i _ => subset_union_right
      have h₂ := h' m
      rw [Finset.coe_insert, biUnion_insert, biUnion_insert]
      indep only [ih, h₁, h₂]
  obtain ⟨_⟩ := nonempty_fintype ι
  simpa using key Finset.univ

omit [SmallerThan κ ι] [∀ i, SmallerThan κ (v i)] in
/-- If each member of an independent family contains an independent family, then all members of
these families together form an independent family. -/
theorem sigma [Finite ι] {J : ι → Type u₃} [∀ i, SmallerThan κ (J i)] (h : L.IndepFam C u)
    {x : ∀ i, J i → Set 𝕄} (hx : ∀ i, L.IndepFam C (x i)) (hxu : ∀ i j, x i j ⊆ u i) :
    L.IndepFam C fun p : Σ i, J i => x p.1 p.2 := by
  classical
  intro s t hst
  -- the parts of the two unions that belong to one member
  let S (r : Set (Σ i, J i)) (i : ι) : Set 𝕄 := ⋃ j ∈ {j | (⟨i, j⟩ : Σ i, J i) ∈ r}, x i j
  have hS (r : Set (Σ i, J i)) (i : ι) : S r i ⊆ u i := iUnion₂_subset fun j _ => hxu i j
  have hsmall (r : Set (Σ i, J i)) (i : ι) : SmallerThan κ ↥(S r i) := .of_subset (hS r i)
  have hrS (r : Set (Σ i, J i)) : (⋃ p ∈ r, x p.1 p.2) ⊆ ⋃ i, S r i := by
    refine iUnion₂_subset fun p hp => Subset.trans ?_ (subset_iUnion _ p.1)
    exact subset_biUnion_of_mem (u := x p.1) (show p.2 ∈ {j | (⟨p.1, j⟩ : Σ i, J i) ∈ r} from hp)
  refine IndepOf.mono (halves (u := S s) (v := S t) ?_ fun i => ?_) (hrS s)
    ((hrS t).trans subset_union_right)
  · exact h.mono fun i => union_subset (hS s i) (hS t i)
  · refine hx i _ _ (disjoint_left.2 fun j hj hj' => disjoint_left.1 hst hj hj')

omit [SmallerThan κ ι] [∀ i, SmallerThan κ (u i)] [∀ i, SmallerThan κ (v i)] in
/-- Two independent families that are independent from each other form an independent family. -/
theorem sum {v : ι' → Set 𝕄} [SmallerThan κ ι] [SmallerThan κ ι'] [∀ i, SmallerThan κ (u i)]
    [∀ i, SmallerThan κ (v i)] (h : L.IndepFam C u) (h' : L.IndepFam C v)
    (huv : L.ForkIndep C (⋃ i, u i) (⋃ i, v i)) : L.IndepFam C (Sum.elim u v) := by
  intro s t hst
  have key (s : Set (ι ⊕ ι')) : (⋃ i ∈ s, Sum.elim u v i) =
      (⋃ i ∈ Sum.inl ⁻¹' s, u i) ∪ ⋃ i ∈ Sum.inr ⁻¹' s, v i := by
    ext x
    simp [mem_iUnion, Sum.exists]
  have h₁ := h _ _ (hst.preimage Sum.inl)
  have h₂ := h' _ _ (hst.preimage Sum.inr)
  have h₃ : L.ForkIndep C ((⋃ i ∈ Sum.inl ⁻¹' s, u i) ∪ ⋃ i ∈ Sum.inl ⁻¹' t, u i)
      ((⋃ i ∈ Sum.inr ⁻¹' s, v i) ∪ ⋃ i ∈ Sum.inr ⁻¹' t, v i) := by
    refine huv.mono (union_subset ?_ ?_) (Subset.trans (union_subset ?_ ?_) subset_union_right) <;>
      exact iUnion₂_subset fun i _ => subset_iUnion _ i
  rw [key, key]
  indep only [h₁, h₂, h₃]

end IndepFam

omit [SmallerThan κ ι] in
/-- Let `uᵢ` and `vᵢ` be finitely many sets with `uᵢ ⊆ W`. There are automorphisms `σᵢ` over
`C ∪ uᵢ` such that `σᵢ(vᵢ)` is independent over `C ∪ uᵢ` from `W` and all `σⱼ(vⱼ)` with `j ≠ i`. -/
theorem exists_attached [Finite ι] [SmallerThan κ W] (hu : ∀ i, u i ⊆ W) :
    ∃ σ : ι → 𝕄 ≃[L] 𝕄, (∀ i, (σ i).Fixes (C ∪ u i)) ∧
      ∀ i, L.ForkIndep (C ∪ u i) (σ i '' v i) (W ∪ ⋃ j ∈ ({i}ᶜ : Set ι), σ j '' v j) := by
  classical
  have key (F : Finset ι) : ∃ σ : ι → 𝕄 ≃[L] 𝕄, (∀ i, (σ i).Fixes (C ∪ u i)) ∧
      ∀ i ∈ F, L.ForkIndep (C ∪ u i) (σ i '' v i)
        (W ∪ ⋃ j ∈ ((F.erase i : Finset ι) : Set ι), σ j '' v j) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨fun _ => .refl L 𝕄, fun _ => .refl _, by simp⟩
    | insert m F hm ih =>
      obtain ⟨σ, hσ, h⟩ := ih
      obtain ⟨τ, hτ, h'⟩ := exists_fixes_forkIndep L (C ∪ u m) (v m)
        (W ∪ ⋃ j ∈ (F : Set ι), σ j '' v j)
      -- the other automorphisms do not change
      have hne (i : ι) (hi : i ∈ F) : Function.update σ m τ i = σ i :=
        Function.update_of_ne (ne_of_mem_of_not_mem hi hm) _ _
      have hcongr (G : Finset ι) (hG : G ⊆ F) :
          (⋃ j ∈ (G : Set ι), Function.update σ m τ j '' v j) = ⋃ j ∈ (G : Set ι), σ j '' v j :=
        iUnion₂_congr fun j hj => by rw [hne j (hG hj)]
      refine ⟨Function.update σ m τ, fun i => ?_, fun i hi => ?_⟩
      · by_cases hi : i = m
        · subst hi
          rwa [Function.update_self]
        · rw [Function.update_of_ne hi]
          exact hσ i
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [Finset.erase_insert hm, Function.update_self, hcongr F Subset.rfl]
          exact h'
        · have him : i ≠ m := ne_of_mem_of_not_mem hi hm
          have h₁ := h i hi
          have h₂ : L.ForkIndep (C ∪ u m) (τ '' v m)
              (W ∪ ((⋃ j ∈ ((F.erase i : Finset ι) : Set ι), σ j '' v j) ∪ σ i '' v i)) := by
            refine h'.mono_right (union_subset_union_right W (union_subset ?_ ?_))
            · exact biUnion_subset_biUnion_left (Finset.coe_subset.2 (Finset.erase_subset _ _))
            · exact subset_biUnion_of_mem (u := fun j => σ j '' v j) (Finset.mem_coe.2 hi)
          have hum := hu m
          have hui := hu i
          rw [hne i hi, Finset.erase_insert_of_ne him.symm, Finset.coe_insert, biUnion_insert,
            Function.update_self, hcongr _ (Finset.erase_subset _ _)]
          indep only [h₁, h₂, hum, hui]
  obtain ⟨_⟩ := nonempty_fintype ι
  obtain ⟨σ, hσ, h⟩ := key Finset.univ
  refine ⟨σ, hσ, fun i => ?_⟩
  have := h i (Finset.mem_univ i)
  rwa [Finset.coe_erase, Finset.coe_univ, ← compl_eq_univ_sdiff] at this

omit [SmallerThan κ ι] [∀ i, SmallerThan κ (v i)] in
/-- **The independence theorem** over a small model `C`, for finite families. -/
theorem IndepFam.exists_conjOver [IsModelSet L C] [Finite ι] {γ : Type u₂} [SmallerThan κ γ]
    (hu : L.IndepFam C u) {x₀ : γ → 𝕄} {x : ι → γ → 𝕄} (hx : ∀ i, L.ConjOver C x₀ (x i))
    (hxu : ∀ i, L.ForkIndep C (range (x i)) (u i)) :
    ∃ y : γ → 𝕄, L.ConjOver C x₀ y ∧ (∀ i, L.ConjOver (C ∪ u i) (x i) y) ∧
      L.ForkIndep C (range y) (⋃ i, u i) := by
  classical
  have key (F : Finset ι) : ∃ y : γ → 𝕄, L.ConjOver C x₀ y ∧
      (∀ i ∈ F, L.ConjOver (C ∪ u i) (x i) y) ∧
        L.ForkIndep C (range y) (⋃ i ∈ (F : Set ι), u i) := by
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨x₀, .refl _ _, by simp, ?_⟩
      have h₀ : HasExistenceIn L 𝕄 := inferInstance
      simpa using h₀.forkIndep_empty C (range x₀)
    | insert m F hm ih =>
      obtain ⟨y, hy, hyF, h⟩ := ih
      have hF : L.ForkIndep C (⋃ i ∈ (F : Set ι), u i) (u m) :=
        hu.forkIndep (t := {m}) (by simpa using hm) Subset.rfl (by simp)
      obtain ⟨y', h₁, h₂, h₃⟩ := ForkIndep.exists_conjOver (hy.symm.trans (hx m)) h (hxu m) hF
      refine ⟨y', hy.trans (h₁.mono subset_union_left), fun i hi => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact h₂
        · refine (hyF i hi).trans (h₁.mono (union_subset_union_right C ?_))
          exact subset_biUnion_of_mem (u := u) (Finset.mem_coe.2 hi)
      · rwa [Finset.coe_insert, biUnion_insert, union_comm]
  obtain ⟨_⟩ := nonempty_fintype ι
  obtain ⟨y, hy, hyF, h⟩ := key Finset.univ
  exact ⟨y, hy, fun i => hyF i (Finset.mem_univ i), by simpa using h⟩

end FirstOrder.Language
