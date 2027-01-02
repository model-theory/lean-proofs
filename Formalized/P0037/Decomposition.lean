module

public import Formalized.P0037.Witness
public import Formalized.P0037.Dimension

/-!
# Decomposition of a type of finite weight

We follow the refinement argument of Lemma 6 of *Generic weight and cohomological dimension
of stable fields in characteristic zero*. If a member of a longest family still admits two
independent witnesses, either they can replace that member, increasing the length, or one
of the two can be added to the base, giving a further forking refinement. Both are impossible.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {A B C D E X Y : Set K} {n : ℕ} {b : Fin n → Set K}

private theorem others (hb : Witness L C X b) (i : Fin n) :
    L.ForkIndep C (b i) (⋃ j ∈ ({i}ᶜ : Set (Fin n)), b j) :=
  hb.indep.forkIndep (s := {i}) disjoint_compl_right (by simp) subset_union_right

variable [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K] [SmallerThan κ C]

include κ

/-- One may add parameters to the base of a family when the parameters together with one
member are independent from all other members. -/
private theorem add_base [SmallerThan κ A] (hb : Witness L C X b) (i : Fin n)
    (hi : L.ForkIndep C (b i ∪ A) (⋃ j ∈ ({i}ᶜ : Set (Fin n)), b j)) :
    L.IndepFam (C ∪ A) b := by
  have (j : Fin n) := (hb.finite j).to_subtype
  let b' := Function.update b i (b i ∪ A)
  have h : L.IndepFam C b' := hb.indep.update i hi
  have step (s t : Set (Fin n)) (hst : Disjoint s t) (hs : i ∉ s) :
      L.ForkIndep (C ∪ A) (⋃ j ∈ s, b j) (⋃ j ∈ t, b j) := by
    have hst' : Disjoint s (insert i t) := disjoint_insert_right.2 ⟨hs, hst⟩
    have h₁ : L.ForkIndep C (⋃ j ∈ s, b j) (A ∪ ⋃ j ∈ t, b j) := by
      refine h.forkIndep hst' (iUnion₂_mono fun j hj => ?_)
        ((union_subset ?_ (iUnion₂_subset fun j hj => ?_)).trans subset_union_right)
      · simp [b', Function.update_of_ne (ne_of_mem_of_not_mem hj hs)]
      · rw [biUnion_insert]
        simp only [b', Function.update_self]
        exact subset_union_right.trans subset_union_left
      · refine Subset.trans ?_ (subset_biUnion_of_mem (u := b') (mem_insert_of_mem _ hj))
        by_cases he : j = i
        · subst j
          simp [b']
        simp [b', he]
    indep only [h₁]
  intro s t hst
  by_cases hs : i ∈ s
  · exact (step t s hst.symm (disjoint_left.1 hst hs)).symm
  exact step s t hst hs

variable [SmallerThan κ X]

theorem Refined.extend [SmallerThan κ D] (h : Refined L κ C X b) (hcd : C ⊆ D)
    (hi : L.ForkIndep C X D) : Refined L κ D X b := by
  intro E hE hde hj hb
  have hh := h E hE (hcd.trans hde) (by indep only [hi, hj, hcd, hde]) hb
  exact hh.mono_base hcd (hde.trans subset_union_right)

/-- An independent pair cannot replace one member of a longest family. -/
private theorem no_pair (hw : WeightLE L κ C X n) (hb : Witness L C X b)
    (i : Fin n) (ha : A.Finite) (hd : D.Finite)
    (h : L.ForkIndep C (A ∪ D) (⋃ j ∈ ({i}ᶜ : Set (Fin n)), b j))
    (hi : L.ForkIndep C A D) : L.ForkIndep C X A ∨ L.ForkIndep C X D := by
  have (j : Fin n) := (hb.finite j).to_subtype
  have := ha.to_subtype
  have := hd.to_subtype
  by_cases hx : L.ForkIndep C X A
  · exact .inl hx
  have ht : Witness L C X (Function.update b i A) := by
    refine ⟨fun j => ?_, hb.indep.update i (h.mono_left subset_union_left), fun j => ?_⟩
    · by_cases he : j = i
      · subst j
        simpa using ha
      simpa [he] using hb.finite j
    · by_cases he : j = i
      · subst j
        simpa using hx
      simpa [he] using hb.dep j
  have hs : (⋃ j, Function.update b i A j) ⊆ A ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin n)), b j := by
    refine iUnion_subset fun j => ?_
    by_cases he : j = i
    · subst j
      simp
    rw [Function.update_of_ne he]
    exact (subset_biUnion_of_mem (u := b) (show j ∈ ({i}ᶜ : Set (Fin n)) from he)).trans
      subset_union_right
  have := ht.finite_union.to_subtype
  exact .inr (hw.bound ht D hd (by indep only [hi, h, hs]))

omit [SmallerThan κ X] in
private theorem Refined.indep (h : Refined L κ C X b) (hb : Witness L C X b)
    (i : Fin n) (ha : A.Finite)
    (hi : L.ForkIndep C (b i ∪ A) (⋃ j ∈ ({i}ᶜ : Set (Fin n)), b j))
    (hx : L.ForkIndep C X A) : L.ForkIndep C (b i) A := by
  have := ha.to_subtype
  have h' := h (C ∪ A) inferInstance subset_union_left hx.union_base (add_base hb i hi)
  exact (h'.mono_left (subset_iUnion b i)).mono_right subset_union_right

private theorem alternative (hw : WeightLE L κ C X n) (hb : Witness L C X b)
    (hr : Refined L κ C X b) (i : Fin n) (ha : A.Finite) (hd : D.Finite)
    (h : L.ForkIndep C (b i ∪ (A ∪ D)) (⋃ j ∈ ({i}ᶜ : Set (Fin n)), b j))
    (hi : L.ForkIndep C A D) : L.ForkIndep C (b i) A ∨ L.ForkIndep C (b i) D :=
  (no_pair hw hb i ha hd (h.mono_left subset_union_right) hi).imp
    (hr.indep hb i ha (h.mono_left (union_subset_union_right _ subset_union_left)))
    (hr.indep hb i hd (h.mono_left (union_subset_union_right _ subset_union_right)))

/-- In a longest refined family, every member has weight one. -/
theorem Witness.one (hb : Witness L C X b) (hw : WeightLE L κ C X n)
    (hr : Refined L κ C X b) (i : Fin n) : One L κ C (b i) := by
  have (j : Fin n) := (hb.finite j).to_subtype
  refine ⟨hb.finite i, fun hi => hb.dep i (hi.of_self.symm), ?_⟩
  intro E hE hce hi A D ha hd h
  have := ha.to_subtype
  have := hd.to_subtype
  obtain ⟨σ, hσ, hfree⟩ :=
    exists_fixes_forkIndep L (C ∪ b i) (E ∪ (A ∪ D)) (X ∪ ⋃ j, b j)
  rw [image_union, image_union] at hfree
  have hσc := hσ.mono (subset_union_left (s := C))
  have hσb : σ '' b i = b i := hσ.image_eq_of_subset subset_union_right
  have hs : C ⊆ σ '' E := hσc.image_eq.symm.subset.trans (image_mono hce)
  have hi' : L.ForkIndep C (b i) (σ '' E) := by
    simpa only [hσb] using hi.image_of_fixes forkSmall_isInvariant hσc
  have hmem : b i ⊆ ⋃ j, b j := subset_iUnion b i
  have hx : L.ForkIndep C X (σ '' E) := by indep only [hfree, hi', hmem]
  have hrest := others hb i
  have hv : (⋃ j ∈ ({i}ᶜ : Set (Fin n)), b j) ⊆ ⋃ j, b j :=
    iUnion₂_subset fun j _ => subset_iUnion _ j
  have h' : L.ForkIndep (σ '' E) (b i ∪ (σ '' A ∪ σ '' D))
      (⋃ j ∈ ({i}ᶜ : Set (Fin n)), b j) := by
    indep only [hs, hfree, hrest, hv]
  have hb' : L.IndepFam (σ '' E) b := by
    have hj : L.ForkIndep C (⋃ j, b j) (σ '' E) := by indep only [hfree, hi', hmem]
    simpa only [union_eq_right.2 hs] using hb.indep.ascend hj
  have hor := alternative (hw.extend hs hx) (hb.extend hs hx hb') (hr.extend hs hx)
    i (ha.image σ) (hd.image σ) h' (h.image forkSmall_isInvariant σ)
  rw [← hσb] at hor
  exact hor.imp ((IndepOf.image_iff forkSmall_isInvariant σ).1)
    ((IndepOf.image_iff forkSmall_isInvariant σ).1)

omit [SmallerThan κ X] [SmallerThan κ C] [BigMonster L κ K] [RegularUncountable κ]
  [IsSimpleIn L K] in
theorem pieces_of_indep {P : Set K → Prop} (h : L.IndepFam C b) (hu : ∀ i, One L κ C (b i))
    (hp : ∀ i, P (b i)) : Pieces L κ C P n (⋃ i, b i) := by
  induction n with
  | zero =>
    rw [iUnion_of_empty]
    exact .nil
  | succ n ih =>
    rw [show (⋃ i, b i) = b 0 ∪ ⋃ i : Fin n, b i.succ by
      ext a
      simp [Fin.exists_fin_succ] ]
    refine .cons (hu 0) (hp 0) (ih (h.comp_injective (Fin.succ_injective n))
      (fun i => hu _) (fun i => hp _)) ?_
    refine h.forkIndep (s := {0}) disjoint_compl_right (by simp) ?_
    refine (iUnion_subset fun i => ?_).trans subset_union_right
    exact subset_biUnion_of_mem (u := b) (show i.succ ∈ ({0}ᶜ : Set (Fin (n+1))) from
      Fin.succ_ne_zero i)

/-- The members of a refined family together are dominated by the original tuple.
Move the family over that tuple away from a given test set. The new family dominates
the original tuple, hence each member of the original family forks with the copy. -/
theorem Witness.dim (hb : Witness L C X b) (hw : WeightLE L κ C X n)
    (hr : Refined L κ C X b) : Dim L κ C n X := by
  let Y := ⋃ i, b i
  have := hb.finite_union.to_subtype
  have hdom : L.Dominates C Y X := hw.dominates hb
  have h : Pieces L κ C (fun a => ¬ L.ForkIndep C X a) n Y :=
    pieces_of_indep hb.indep (hb.one hw hr) hb.dep
  refine ⟨Y, h.frame, hdom, fun D hxd => ?_⟩
  refine .of_forall_finite_right fun D₀ hs hf => ?_
  have := hf.to_subtype
  have hi : L.ForkIndep C X D₀ := hxd.mono_right hs
  obtain ⟨σ, hσ, h'⟩ := exists_fixes_forkIndep L (C ∪ X) Y D₀
  have hσc := hσ.mono (subset_union_left (s := C))
  have hdom' := hdom.image hσc
  rw [hσ.image_eq_of_subset subset_union_right] at hdom'
  have hm : L.Dominates C (σ '' Y) Y :=
    ((h.frame.image hσc).compare (h.change fun _ _ _ hd hi => hd (hdom' _ hi))).2.1
  exact hm D₀ (by indep only [hi, h'])

/-- After nonforking extension, a type of finite weight is domination equivalent to a
finite independent family of weight-one tuples. -/
theorem FiniteWeight.decomposition [Nonempty K] (hw : FiniteWeight L κ C X) :
    ∃ (D : Set K) (n : ℕ), SmallerThan κ D ∧ C ⊆ D ∧ L.ForkIndep C X D ∧ Dim L κ D n X := by
  obtain ⟨B, n, b, hB, hcb, hxb, hle, hb⟩ := hw.longest
  obtain ⟨D, hD, hbd, hxd, hb', hr⟩ := hb.refine
  exact ⟨D, n, hD, hcb.trans hbd, by indep only [hcb, hbd, hxb, hxd],
    hb'.dim (hle.extend hbd hxd) hr⟩

end P0037
