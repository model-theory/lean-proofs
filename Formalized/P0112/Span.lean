module

public import Formalized.Common.Simple.Regular
import Mathlib.SetTheory.Cardinal.NatCard
import PaperLib.ModelTheory.Stability.Pregeometry

/-!
# The pregeometry of a regular type

Let `𝕄` be a monster model of a simple theory, let `C` be a small set and let `x₀` be a tuple whose
type over `C` is regular. The realizations of this type are called *points*. A point `x` *depends*
on a set `U` if `x` is not independent from `U` over `C`. This dependence defines a pregeometry on
the points.

* `FirstOrder.Language.span C x₀ U`: the set of all elements of `C`, of `U` and of the points that
  depend on `U`. A point depends on `U` if and only if its entries lie in the span of `U`
  (`FirstOrder.Language.IsRegularSet.range_subset_span_iff`).
* `FirstOrder.Language.IsRegularSet.span_subset_span`: the span is idempotent.
* `FirstOrder.Language.IsFree C U e`: the points `eᵢ` together with `U` are independent over `C`.
* `FirstOrder.Language.IsFree.card_le`, `FirstOrder.Language.IsFree.subset_span_of_card_le`,
  `FirstOrder.Language.IsFree.exchange`, `FirstOrder.Language.IsFree.of_subset_span`: the
  consequences of the exchange property.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {C D U V : Set 𝕄} {ρ : Type u₁}
  {x₀ x y : ρ → 𝕄} {ι : Type u₂} {ι' : Type u₃} {e : ι → ρ → 𝕄} {e' : ι' → ρ → 𝕄}

variable (L) in
/-- The union of `C`, of `U` and of all points that depend on `U`. The points are the realizations
of the type of `x₀` over `C`. -/
def span (C : Set 𝕄) (x₀ : ρ → 𝕄) (U : Set 𝕄) : Set 𝕄 :=
  C ∪ U ∪ ⋃ x ∈ {x : ρ → 𝕄 | L.ConjOver C x₀ x ∧ ¬ L.ForkIndep C (range x) U}, range x

variable (L) in
/-- The family `eᵢ` is **free over `U`**: the sets of entries of the `eᵢ` together with `U` form an
independent family over `C`. -/
def IsFree (C U : Set 𝕄) (e : ι → ρ → 𝕄) : Prop :=
  L.IndepFam C fun o : Option ι => o.elim U fun i => range (e i)

theorem base_subset_span : C ⊆ L.span C x₀ U := fun _ hx => .inl (.inl hx)

theorem subset_span : U ⊆ L.span C x₀ U := fun _ hx => .inl (.inr hx)

theorem range_subset_span_of_not_forkIndep (hx : L.ConjOver C x₀ x)
    (h : ¬ L.ForkIndep C (range x) U) : range x ⊆ L.span C x₀ U :=
  fun _ hy => .inr (mem_iUnion₂.2 ⟨x, ⟨hx, h⟩, hy⟩)

/-- The span is contained in a set if this set contains `C`, `U` and all points that depend on
`U`. -/
theorem span_subset (hC : C ⊆ V) (hU : U ⊆ V)
    (h : ∀ x : ρ → 𝕄, L.ConjOver C x₀ x → ¬ L.ForkIndep C (range x) U → range x ⊆ V) :
    L.span C x₀ U ⊆ V :=
  union_subset (union_subset hC hU) (iUnion₂_subset fun x hx => h x hx.1 hx.2)

theorem span_mono (h : U ⊆ V) : L.span C x₀ U ⊆ L.span C x₀ V :=
  span_subset base_subset_span (h.trans subset_span) fun _ hx hU =>
    range_subset_span_of_not_forkIndep hx fun hV => hU (hV.mono_right h)

theorem image_span_subset {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes C) :
    σ '' L.span C x₀ U ⊆ L.span C x₀ (σ '' U) := by
  rw [image_subset_iff]
  refine span_subset ?_ ?_ fun x hx hU => ?_
  · intro c hc
    rw [mem_preimage, hσ c hc]
    exact base_subset_span hc
  · exact image_subset_iff.1 subset_span
  · rw [← image_subset_iff, ← range_comp]
    refine range_subset_span_of_not_forkIndep (hx.trans ⟨σ, hσ, rfl⟩) fun h => hU ?_
    have := h.image_of_fixes forkSmall_isInvariant hσ.symm
    rwa [range_comp, Equiv.symm_image_image, Equiv.symm_image_image] at this

/-- Automorphisms over `C` preserve the span. -/
theorem image_span {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes C) :
    σ '' L.span C x₀ U = L.span C x₀ (σ '' U) := by
  refine (image_span_subset hσ).antisymm ?_
  have := image_mono (f := σ) (image_span_subset (x₀ := x₀) (U := σ '' U) hσ.symm)
  rwa [Equiv.symm_image_image, Equiv.image_symm_image] at this

namespace IsFree

theorem image (h : L.IsFree C U e) {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes C) :
    L.IsFree C (σ '' U) fun i => σ ∘ e i := by
  refine (IndepFam.image h hσ).mono fun o => ?_
  cases o with
  | none => exact Subset.rfl
  | some i => exact (range_comp _ _).subset

theorem mono (h : L.IsFree C U e) (hV : V ⊆ U) : L.IsFree C V e :=
  IndepFam.mono h fun o => by
    cases o with
    | none => exact hV
    | some i => exact Subset.rfl

/-- A part of a free family is free. -/
theorem comp_injective (h : L.IsFree C U e) {f : ι' → ι} (hf : Function.Injective f) :
    L.IsFree C U fun j => e (f j) := by
  have := IndepFam.comp_injective h (Option.map_injective hf)
  refine this.mono fun o => ?_
  cases o <;> exact Subset.rfl

/-- The members of a free family are independent from the base set and the other members. -/
theorem forkIndep (h : L.IsFree C U e) {s t : Set ι} (hst : Disjoint s t) :
    L.ForkIndep C (⋃ i ∈ s, range (e i)) (U ∪ ⋃ i ∈ t, range (e i)) := by
  refine IndepFam.forkIndep h (s := some '' s) (t := insert none (some '' t)) ?_ ?_ ?_
  · rw [disjoint_insert_right]
    exact ⟨by simp, (disjoint_image_iff (Option.some_injective ι)).2 hst⟩
  · rw [biUnion_image]
    exact Subset.rfl
  · rw [biUnion_insert, biUnion_image]
    exact subset_union_right

/-- The members of a free family form an independent family. -/
theorem indepFam (h : L.IsFree C U e) : L.IndepFam C fun i => range (e i) :=
  IndepFam.comp_injective h (Option.some_injective ι)

/-- Some members of a free family are free over the other members and the base set. -/
theorem regroup (h : L.IsFree C U e) {f : ι' → ι} (hf : Function.Injective f)
    (hV : V ⊆ U ∪ ⋃ i ∈ (range f)ᶜ, range (e i)) : L.IsFree C V fun j => e (f j) := by
  intro s t hst
  -- the old indices that belong to a set of new indices
  let G (s : Set (Option ι')) : Set (Option ι) :=
    {o | none ∈ s ∧ (∀ j, o ≠ some (f j)) ∨ ∃ j, some j ∈ s ∧ o = some (f j)}
  have key (s : Set (Option ι')) :
      (⋃ o ∈ s, o.elim V fun j => range (e (f j))) ⊆
        ⋃ o ∈ G s, o.elim U fun i => range (e i) := by
    refine iUnion₂_subset ?_
    rintro (_ | j) hj
    · refine hV.trans (union_subset ?_ (iUnion₂_subset fun i hi => ?_))
      · exact subset_biUnion_of_mem (u := fun o : Option ι => o.elim U fun i => range (e i))
          (show none ∈ G s from .inl ⟨hj, by simp⟩)
      · exact subset_biUnion_of_mem (u := fun o : Option ι => o.elim U fun i => range (e i))
          (show some i ∈ G s from .inl ⟨hj, fun j h => hi ⟨j, (Option.some.inj h).symm⟩⟩)
    · exact subset_biUnion_of_mem (u := fun o : Option ι => o.elim U fun i => range (e i))
        (show some (f j) ∈ G s from .inr ⟨j, hj, rfl⟩)
  refine IndepFam.forkIndep h (s := G s) (t := G t) (disjoint_left.2 ?_) (key s)
    ((key t).trans subset_union_right)
  rintro o (⟨hs, ho⟩ | ⟨j, hs, rfl⟩) (⟨ht, ho'⟩ | ⟨j', ht, ho'⟩)
  · exact disjoint_left.1 hst hs ht
  · exact ho j' ho'
  · exact ho' j rfl
  · obtain rfl := hf (Option.some.inj ho')
    exact disjoint_left.1 hst hs ht

/-- A free family is independent from the base set. -/
theorem forkIndep_iUnion (h : L.IsFree C U e) : L.ForkIndep C (⋃ i, range (e i)) U := by
  simpa using h.forkIndep (s := Set.univ) (t := ∅) (disjoint_empty _)

end IsFree

/-! ### Sets of points -/

variable (L) in
/-- The points: the realizations of the type of `x₀` over `C`. -/
private abbrev Pt (C : Set 𝕄) (x₀ : ρ → 𝕄) : Type _ := {x : ρ → 𝕄 // L.ConjOver C x₀ x}

/-- The entries of the points in a set. -/
private def ent (W : Set (Pt L C x₀)) : Set 𝕄 := ⋃ y ∈ W, range y.1

private theorem ent_mono {W W' : Set (Pt L C x₀)} (h : W ⊆ W') : ent W ⊆ ent W' :=
  biUnion_subset_biUnion_left h

private theorem ent_insert (y : Pt L C x₀) (W : Set (Pt L C x₀)) :
    ent (insert y W) = range y.1 ∪ ent W := biUnion_insert _ _ _

private theorem ent_subset_iff {W : Set (Pt L C x₀)} :
    ent W ⊆ V ↔ ∀ y ∈ W, range y.1 ⊆ V := iUnion₂_subset_iff

private instance {κ : Cardinal.{w}} [RegularUncountable κ] [SmallerThan κ ρ]
    (F : Finset (Pt L C x₀)) : SmallerThan κ ↥(ent (F : Set (Pt L C x₀))) := by
  unfold ent
  infer_instance

/-- The points that lie in the span of `U` and finitely many points of the set `W`. -/
private def cl (U : Set 𝕄) (W : Set (Pt L C x₀)) : Set (Pt L C x₀) :=
  {x | ∃ F : Finset (Pt L C x₀), (F : Set (Pt L C x₀)) ⊆ W ∧
    range x.1 ⊆ L.span C x₀ (U ∪ ent (F : Set (Pt L C x₀)))}

private theorem mem_cl_iff {W : Set (Pt L C x₀)} (hW : W.Finite) {x : Pt L C x₀} :
    x ∈ cl U W ↔ range x.1 ⊆ L.span C x₀ (U ∪ ent W) := by
  constructor
  · rintro ⟨F, hF, h⟩
    exact h.trans (span_mono (union_subset_union_right U (ent_mono hF)))
  · intro h
    obtain ⟨F, rfl⟩ := hW.exists_finset_coe
    exact ⟨F, Subset.rfl, h⟩

/-! ### Transitivity -/

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄]
  [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ U] [SmallerThan κ V] [SmallerThan κ ρ]

include κ

omit [SmallerThan κ V] [SmallerThan κ U] [SmallerThan κ D] in
/-- An independent family is free over every set from which it is independent. -/
theorem IndepFam.isFree [SmallerThan κ U] [SmallerThan κ ι]
    (h : L.IndepFam C fun i => range (e i)) (hU : L.ForkIndep C (⋃ i, range (e i)) U) :
    L.IsFree C U e :=
  h.option hU.symm

omit [SmallerThan κ V] [SmallerThan κ U] [SmallerThan κ D] in
/-- Points form a free family over `U` if each of them is independent from `U` and the other
ones. -/
theorem isFree_of_forall [SmallerThan κ U] [Finite ι]
    (h : ∀ i, L.ForkIndep C (range (e i)) (U ∪ ⋃ j ∈ ({i}ᶜ : Set ι), range (e j))) :
    L.IsFree C U e := by
  classical
  have h₁ : L.IndepFam C fun i => range (e i) :=
    .of_forall_ne fun i => (h i).mono_right subset_union_right
  refine h₁.option ?_
  have key (F : Finset ι) : L.ForkIndep C U (⋃ i ∈ (F : Set ι), range (e i)) := by
    induction F using Finset.induction_on with
    | empty =>
      have h₀ : HasExistenceIn L 𝕄 := inferInstance
      simpa using h₀.forkIndep_empty C U
    | insert m F hm ih =>
      have h₂ : L.ForkIndep C (range (e m)) (U ∪ ⋃ i ∈ (F : Set ι), range (e i)) :=
        (h m).mono_right (union_subset_union_right U
          (biUnion_subset_biUnion_left fun i hi => ne_of_mem_of_not_mem hi hm))
      rw [Finset.coe_insert, biUnion_insert]
      indep only [ih, h₂]
  obtain ⟨_⟩ := nonempty_fintype ι
  simpa using key Finset.univ

namespace IsRegularSet

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ C] [SmallerThan κ U]
  [SmallerThan κ V] [SmallerThan κ ρ] in
/-- Regularity for points: a point that is independent from `D` is independent over `D` from every
point that depends on `D`. -/
theorem forkIndep_points (h₀ : L.IsRegularSet κ C (range x₀)) (hx : L.ConjOver C x₀ x)
    (hy : L.ConjOver C x₀ y) (hCD : C ⊆ D) (h : L.ForkIndep C (range x) D)
    (h' : ¬ L.ForkIndep C (range y) D) : L.ForkIndep D (range x) (range y) := by
  obtain ⟨σ, hσ, rfl⟩ := hx
  obtain ⟨τ, hτ, rfl⟩ := hy
  have := (h₀.image hσ).forkIndep D ‹_› hCD (τ.comp σ.symm) (hτ.comp hσ.symm)
  rw [Equiv.image_comp, Equiv.symm_image_image, ← range_comp, ← range_comp] at this
  exact this h h'

omit [SmallerThan κ D] [SmallerThan κ V] in
/-- A point that is independent from `U` is independent from every subset of the span of `U`. -/
theorem forkIndep_of_subset_span (h₀ : L.IsRegularSet κ C (range x₀)) (hx : L.ConjOver C x₀ x)
    (h : L.ForkIndep C (range x) U) (hV : V ⊆ L.span C x₀ U) : L.ForkIndep C (range x) V := by
  classical
  -- finitely many points that depend on `U` can be added to `U`
  have key (F : Finset (ρ → 𝕄)) (hF : ∀ y ∈ F, L.ConjOver C x₀ y ∧ ¬ L.ForkIndep C (range y) U) :
      L.ForkIndep C (range x) (U ∪ ⋃ y ∈ (F : Set (ρ → 𝕄)), range y) := by
    induction F using Finset.induction_on with
    | empty => simpa using h
    | insert y F hy ih =>
      replace ih := ih fun z hz => hF z (Finset.mem_insert_of_mem hz)
      obtain ⟨hy, hyU⟩ := hF y (Finset.mem_insert_self y F)
      have h₁ : L.ForkIndep C (range x) (C ∪ (U ∪ ⋃ y ∈ (F : Set (ρ → 𝕄)), range y)) := by
        indep only [ih]
      have h₂ := h₀.forkIndep_points hx hy subset_union_left h₁ fun h => hyU (h.mono_right
        (subset_union_left.trans subset_union_right))
      rw [Finset.coe_insert, biUnion_insert]
      indep only [h₁, h₂]
  refine .of_forall_finite_right fun V₀ hV₀ hfin => ?_
  obtain ⟨F, hF, hVF⟩ := exists_finset_subset_biUnion (hfin.sdiff (t := C ∪ U))
    (sdiff_subset_iff.2 (hV₀.trans hV))
  refine IndepOf.mono (key F fun y hy => hF hy) Subset.rfl ?_
  rw [← union_assoc]
  exact sdiff_subset_iff.1 hVF

omit [SmallerThan κ D] [SmallerThan κ V] in
/-- A point depends on `U` if and only if its entries lie in the span of `U`. -/
theorem range_subset_span_iff (h₀ : L.IsRegularSet κ C (range x₀)) (hx : L.ConjOver C x₀ x) :
    range x ⊆ L.span C x₀ U ↔ ¬ L.ForkIndep C (range x) U := by
  refine ⟨fun h h' => ?_, range_subset_span_of_not_forkIndep hx⟩
  have := h₀.forkIndep_of_subset_span hx h' h
  obtain ⟨σ, hσ, rfl⟩ := hx
  rw [range_comp] at this
  exact (h₀.image hσ).not_forkIndep_self this

omit [SmallerThan κ D] [SmallerThan κ V] in
/-- The span is idempotent. -/
theorem span_subset_span (h₀ : L.IsRegularSet κ C (range x₀)) (h : V ⊆ L.span C x₀ U) :
    L.span C x₀ V ⊆ L.span C x₀ U :=
  span_subset base_subset_span h fun _ hx hV =>
    range_subset_span_of_not_forkIndep hx fun hU => hV (h₀.forkIndep_of_subset_span hx hU h)

end IsRegularSet

/-! ### The pregeometry -/

omit [SmallerThan κ D] [SmallerThan κ V]

/-- The closure operator on the points that is given by the span over `U`. -/
private def clo (h₀ : L.IsRegularSet κ C (range x₀)) (U : Set 𝕄) [SmallerThan κ U] :
    ClosureOperator (Set (Pt L C x₀)) :=
  .mk' (cl U) (fun _ _ hW x ⟨F, hF, h⟩ => ⟨F, hF.trans hW, h⟩)
    (fun W x hx => ⟨{x}, by simpa using hx, by
      refine Subset.trans ?_ subset_span
      refine Subset.trans ?_ subset_union_right
      simp [ent]⟩)
    (fun W x ⟨F, hF, h⟩ => by
      classical
      -- each point of `F` lies in the span of `U` and finitely many points of `W`
      choose G hG hGF using fun y : F => hF y.2
      refine ⟨Finset.univ.biUnion G, ?_, h.trans (h₀.span_subset_span (union_subset ?_ ?_))⟩
      · intro y hy
        obtain ⟨z, -, hz⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
        exact hG z hz
      · exact subset_union_left.trans subset_span
      · refine ent_subset_iff.2 fun y hy => (hGF ⟨y, hy⟩).trans (span_mono ?_)
        refine union_subset_union_right U (ent_mono fun z hz => ?_)
        exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨⟨y, hy⟩, Finset.mem_univ _, hz⟩))

private theorem mem_clo_iff (h₀ : L.IsRegularSet κ C (range x₀)) {W : Set (Pt L C x₀)}
    (hW : W.Finite) {x : Pt L C x₀} :
    x ∈ clo h₀ U W ↔ ¬ L.ForkIndep C (range x.1) (U ∪ ent W) := by
  obtain ⟨F, rfl⟩ := hW.exists_finset_coe
  exact (mem_cl_iff F.finite_toSet).trans (h₀.range_subset_span_iff x.2)

private theorem isPregeometry_clo (h₀ : L.IsRegularSet κ C (range x₀)) :
    (clo h₀ U).IsPregeometry := by
  classical
  refine ⟨fun W x ⟨F, hF, h⟩ => ⟨F, hF, F.finite_toSet, F, Subset.rfl, h⟩, fun W x y hxy => ?_⟩
  obtain ⟨⟨F, hF, h⟩, h'⟩ := hxy
  -- `x` depends on `y` and finitely many points `G` of `W`
  let G := F.erase y
  have hG : (G : Set (Pt L C x₀)) ⊆ W := fun z hz => by
    have := Finset.mem_erase.1 (Finset.mem_coe.1 hz)
    exact (hF this.2).resolve_right this.1
  have h₁ : ¬ L.ForkIndep C (range x.1) (U ∪ (range y.1 ∪ ent (G : Set (Pt L C x₀)))) := by
    rw [← ent_insert, ← Finset.coe_insert, ← h₀.range_subset_span_iff x.2]
    exact h.trans (span_mono (union_subset_union_right U (ent_mono
      (Finset.coe_subset.2 (Finset.insert_erase_subset y F)))))
  have h₂ : L.ForkIndep C (range x.1) (U ∪ ent (G : Set (Pt L C x₀))) := by
    by_contra h₂
    exact h' ⟨G, hG, (h₀.range_subset_span_iff x.2).2 h₂⟩
  refine ⟨insert x G, ?_, (h₀.range_subset_span_iff y.2).2 fun h₃ => h₁ ?_⟩
  · rw [Finset.coe_insert]
    exact insert_subset (.inr rfl) (hG.trans subset_union_left)
  · rw [Finset.coe_insert, ent_insert] at h₃
    indep only [h₂, h₃]

/-! ### Free families -/

/-- The members of a family of points, as points. -/
private def pts (hx : ∀ i, L.ConjOver C x₀ (e i)) (i : ι) : Pt L C x₀ := ⟨e i, hx i⟩

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ C]
  [SmallerThan κ ρ] [SmallerThan κ U] in
private theorem ent_range_pts (hx : ∀ i, L.ConjOver C x₀ (e i)) :
    ent (range (pts hx)) = ⋃ i, range (e i) := biUnion_range

/-- A finite family of points is free over `U` if and only if its members are different and form an
independent set in the pregeometry. -/
private theorem isFree_iff [Finite ι] (h₀ : L.IsRegularSet κ C (range x₀))
    (hx : ∀ i, L.ConjOver C x₀ (e i)) : L.IsFree C U e ↔
      Function.Injective (pts hx) ∧ (clo h₀ U).IsIndependentOver ∅ (range (pts hx)) := by
  have hfin (i : ι) : (∅ ∪ range (pts hx) \ {pts hx i}).Finite :=
    finite_empty.union ((finite_range _).subset sdiff_subset)
  constructor
  · intro h
    have hinj : Function.Injective (pts hx) := by
      intro i j hij
      by_contra hne
      have h₁ : L.ForkIndep C (range (e i)) (range (e i)) := by
        have := h.forkIndep (s := {i}) (t := {j}) (by simpa using hne)
        rw [biUnion_singleton, biUnion_singleton, ← show e i = e j from congrArg Subtype.val hij]
          at this
        exact this.mono_right subset_union_right
      exact (h₀.range_subset_span_iff (hx i)).1 subset_span h₁
    refine ⟨hinj, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [mem_clo_iff h₀ (hfin i), not_not]
    have := h.forkIndep (s := {i}) (t := {i}ᶜ) disjoint_compl_right
    rw [biUnion_singleton] at this
    refine this.mono_right (union_subset_union_right U (ent_subset_iff.2 ?_))
    rintro _ (h | ⟨⟨j, rfl⟩, hj⟩)
    · exact absurd h (notMem_empty _)
    · exact subset_biUnion_of_mem (u := fun j => range (e j))
        (show j ∈ ({i}ᶜ : Set ι) from fun h => hj (h ▸ rfl))
  · rintro ⟨hinj, hind⟩
    refine isFree_of_forall fun i => ?_
    have := hind _ (mem_range_self i)
    rw [mem_clo_iff h₀ (hfin i), not_not] at this
    refine this.mono_right (union_subset_union_right U (iUnion₂_subset fun j hj => ?_))
    exact ent_subset_iff.1 Subset.rfl (pts hx j)
      (.inr ⟨mem_range_self j, fun h => hj (hinj h)⟩)

/-- The hypothesis of the exchange lemmas in terms of the closure operator. -/
private theorem range_pts_subset_clo [Finite ι'] (h₀ : L.IsRegularSet κ C (range x₀))
    (hx : ∀ i, L.ConjOver C x₀ (e i)) (hx' : ∀ i, L.ConjOver C x₀ (e' i))
    (h : ∀ i, range (e i) ⊆ L.span C x₀ (U ∪ ⋃ j, range (e' j))) :
    range (pts hx) ⊆ clo h₀ U (∅ ∪ range (pts hx')) := by
  rw [empty_union]
  rintro _ ⟨i, rfl⟩
  rw [mem_clo_iff h₀ (finite_range _), ent_range_pts]
  exact (h₀.range_subset_span_iff (hx i)).1 (h i)

namespace IsFree

/-- Free points over `U` in the span of `U` and further points: there are at most as many as further
points. -/
theorem card_le [Finite ι] [Finite ι'] (h₀ : L.IsRegularSet κ C (range x₀)) (he : L.IsFree C U e)
    (hx : ∀ i, L.ConjOver C x₀ (e i)) (hx' : ∀ i, L.ConjOver C x₀ (e' i))
    (h : ∀ i, range (e i) ⊆ L.span C x₀ (U ∪ ⋃ j, range (e' j))) : Nat.card ι ≤ Nat.card ι' := by
  obtain ⟨hinj, hind⟩ := (isFree_iff h₀ hx).1 he
  have := (isPregeometry_clo h₀).hasSteinitzExchange
    |>.ncard_le_ncard_of_isIndependentOver_of_subset_closure (finite_range _) (finite_range _) hind
      (range_pts_subset_clo h₀ hx hx' h)
  rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj] at this
  exact this.trans (Finite.card_range_le _)

/-- If free points over `U` lie in the span of `U` and at most as many further points, then the
further points lie in the span of `U` and the free points. -/
theorem subset_span_of_card_le [Finite ι] [Finite ι'] (h₀ : L.IsRegularSet κ C (range x₀))
    (he : L.IsFree C U e) (hx : ∀ i, L.ConjOver C x₀ (e i)) (hx' : ∀ i, L.ConjOver C x₀ (e' i))
    (h : ∀ i, range (e i) ⊆ L.span C x₀ (U ∪ ⋃ j, range (e' j))) (hc : Nat.card ι' ≤ Nat.card ι)
    (j : ι') : range (e' j) ⊆ L.span C x₀ (U ∪ ⋃ i, range (e i)) := by
  obtain ⟨hinj, hind⟩ := (isFree_iff h₀ hx).1 he
  have hexc := (isPregeometry_clo (U := U) h₀).hasSteinitzExchange
  have hsub := range_pts_subset_clo h₀ hx hx' h
  rw [h₀.range_subset_span_iff (hx' j), ← ent_range_pts hx]
  by_contra hj
  -- otherwise there would be too many independent points
  have hj' : pts hx' j ∉ clo h₀ U (∅ ∪ range (pts hx)) := by
    rw [empty_union, mem_clo_iff h₀ (finite_range _), not_not]
    exact hj
  have h₁ := hexc.ncard_le_ncard_of_isIndependentOver_of_subset_closure
    ((finite_range _).insert _) (finite_range _) (hind.insert hexc hj')
      (insert_subset ((clo h₀ U).le_closure _ (.inr (mem_range_self j))) hsub)
  rw [ncard_insert_of_notMem (fun h => hj' ((clo h₀ U).le_closure _ (.inr h))) (finite_range _),
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj] at h₁
  have h₂ := Finite.card_range_le (pts hx')
  omega

/-- If free points over `U` lie in the span of `U` and at most as many further points, then the
further points are free over `U`. -/
theorem exchange [Finite ι] [Finite ι'] (h₀ : L.IsRegularSet κ C (range x₀)) (he : L.IsFree C U e)
    (hx : ∀ i, L.ConjOver C x₀ (e i)) (hx' : ∀ i, L.ConjOver C x₀ (e' i))
    (h : ∀ i, range (e i) ⊆ L.span C x₀ (U ∪ ⋃ j, range (e' j)))
    (hc : Nat.card ι' ≤ Nat.card ι) : L.IsFree C U e' := by
  obtain ⟨hinj, hind⟩ := (isFree_iff h₀ hx).1 he
  have hpre := isPregeometry_clo (U := U) h₀
  have hsub := range_pts_subset_clo h₀ hx hx' h
  -- a basis of the set of the further points
  obtain ⟨J, hJ, hJind, hJcl⟩ := hpre.exists_isBasisOver ∅ (range (pts hx'))
  have h₁ := hpre.hasSteinitzExchange.ncard_le_ncard_of_isIndependentOver_of_subset_closure
    (finite_range _) ((finite_range _).subset hJ) hind (hsub.trans ((clo h₀ U).closure_min
      (union_subset (empty_subset _) hJcl) ((clo h₀ U).isClosed_closure _)))
  have h₂ := Finite.card_range_le (pts hx')
  have h₃ := ncard_le_ncard hJ (finite_range _)
  rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj] at h₁
  rw [← Nat.card_coe_set_eq (range _)] at h₃
  obtain rfl : J = range (pts hx') := eq_of_subset_of_ncard_le hJ
    (by rw [← Nat.card_coe_set_eq (range _)]; omega) (finite_range _)
  refine (isFree_iff h₀ hx').2 ⟨?_, hJind⟩
  have : Function.Bijective (rangeFactorization (pts hx')) :=
    (Nat.bijective_iff_surjective_and_card _).2 ⟨rangeFactorization_surjective, by omega⟩
  exact fun i j hij => this.1 (Subtype.ext hij)

/-- Points that are free over `U` are free over every subset of the span of `U`. -/
theorem of_subset_span [SmallerThan κ V] [Finite ι] (h₀ : L.IsRegularSet κ C (range x₀))
    (he : L.IsFree C U e) (hx : ∀ i, L.ConjOver C x₀ (e i)) (h : V ⊆ L.span C x₀ U) :
    L.IsFree C V e := by
  refine isFree_of_forall fun i => ?_
  have := he.forkIndep (s := {i}) (t := {i}ᶜ) disjoint_compl_right
  rw [biUnion_singleton] at this
  refine h₀.forkIndep_of_subset_span (hx i) this (union_subset ?_ ?_)
  · exact h.trans (span_mono subset_union_left)
  · exact subset_union_right.trans subset_span

end IsFree

end FirstOrder.Language
