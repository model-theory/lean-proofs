module

public import Formalized.Common.SortOver

/-!
# Maps to a sort, and the number of elements of definable subsets of a sort

Let `Y` be a sort of a structure `M` (`FirstOrder.Language.SortOver`). This file has some general
rules for definable maps with values in `Y`.

* `SortOver.definableOver_of_graph`: a map to `Y` is definable if its graph is.
* `SortOver.uniqueOr`: the only element of `Y` with a given property, if there is exactly one, and a
  given element otherwise. If the property and the element depend definably on `x`, then so does the
  value (`SortOver.definableOver_uniqueOr`). So functions that are given by an implicit definition
  are definable.
* `SortOver.definableOver_encard_le`: for a definable family of subsets of `Y` and a number `k`, it
  is a definable condition that a member of the family has at most `k` elements.
* `SortOver.IsStronglyMinimal.eventually_not`: if `Y` is strongly minimal and a definable condition
  does not hold for almost all elements, then its negation does.
* `SortOver.exists_finite_isDefinableSetOver`: a relation between two elements of `Y` that is
  definable with parameters is definable over finitely many elements of `M`, in addition to the
  parameters of the sort.
-/

@[expose] public section

open Set Filter

namespace FirstOrder.Language.SortOver

variable {L : Language} {M : Type*} [L.Structure M] {A B : Set M} {X Y : Type*} [PlotSpace L M X]

/-- A map to a sort is definable if its graph is. -/
theorem definableOver_of_graph (π : SortOver L A Y) {f : X → Y} (h : A ⊆ B)
    (hf : letI := π.plotSpace; L.DefinableOver B fun p : X × Y => f p.1 = p.2) :
    letI := π.plotSpace; L.DefinableOver B f := by
  let _ := π.plotSpace
  intro C hC ι _ p hp
  have hq : L.DefinableOver C fun z : ι ⊕ Fin π.n → M => π.proj (z ∘ Sum.inr) :=
    (π.definableOver_proj (h.trans hC)).comp (by fun_prop)
  exact hf C hC (ι ⊕ Fin π.n) (fun z => (p (z ∘ Sum.inl), π.proj (z ∘ Sum.inr)))
    ⟨PlotSpace.isPlot_comp hp fun _ => DefinableFun.proj L,
      hq C subset_rfl _ (fun z => z) fun _ => DefinableFun.proj L⟩

/-- Every element of a sort is definable with parameters. -/
theorem definableOver_const (π : SortOver L A Y) (y : Y) :
    letI := π.plotSpace; L.DefinableOver (univ : Set M) fun _ : X => y := by
  let _ := π.plotSpace
  obtain ⟨u, rfl⟩ := π.surjective y
  exact (π.definableOver_proj (subset_univ A)).comp
    (DefinableOver.const_tuple fun i => (L.dcl M).le_closure _ (mem_univ (u i)))

/-- For a definable family of subsets of a sort, it is a definable condition that a member of the
family has at most `k` elements. -/
theorem definableOver_encard_le (π : SortOver L A Y) (h : A ⊆ B) {P : X → Y → Prop}
    (hP : letI := π.plotSpace; L.DefinableOver B fun x : X × Y => P x.1 x.2) (k : ℕ) :
    L.DefinableOver B fun x => {y | P x y}.encard ≤ k := by
  let _ := π.plotSpace
  have h₁ : L.DefinableOver B fun x => ¬ ∃ y : Fin (k + 1) → Y,
      (∀ i j, i ≠ j → y i ≠ y j) ∧ ∀ i, P x (y i) := by
    refine (π.definableOver_exists_tuple h (DefinableOver.and ?_ ?_)).not
    · refine DefinableOver.forall_finite fun i => DefinableOver.forall_finite fun j => ?_
      exact (DefinableOver.const_prop _).imp (π.definableOver_eq
        ((DefinableOver.apply i).comp DefinableOver.snd)
        ((DefinableOver.apply j).comp DefinableOver.snd)).not
    · exact DefinableOver.forall_finite fun i =>
        hP.comp (DefinableOver.fst.prodMk ((DefinableOver.apply i).comp DefinableOver.snd))
  refine (congrArg (L.DefinableOver B) ?_).mp h₁
  ext x
  exact not_iff_comm.1 (Set.encard_gt_iff_exists_fin (S := {y | P x y}))

open Classical in
/-- The only element with the property `P`, if there is exactly one, and the element `d` otherwise.
-/
noncomputable def uniqueOr (P : Y → Prop) (d : Y) : Y :=
  if h : ∃ y, P y ∧ ∀ y', P y' → y' = y then h.choose else d

omit [L.Structure M] in
/-- If `y` is the only element with the property `P`, then it is the value of `uniqueOr P d`. -/
theorem uniqueOr_eq {P : Y → Prop} {d y : Y} (hy : P y) (h : ∀ y', P y' → y' = y) :
    uniqueOr P d = y := by
  have h₁ : ∃ y, P y ∧ ∀ y', P y' → y' = y := ⟨y, hy, h⟩
  rw [uniqueOr, dite_eq_left h₁]
  exact h _ h₁.choose_spec.1

omit [L.Structure M] in
/-- The graph of `uniqueOr`. -/
theorem uniqueOr_eq_iff {P : Y → Prop} {d y : Y} :
    uniqueOr P d = y ↔ (P y ∧ ∀ y', P y' → y' = y) ∨
      (¬ (∃ z, P z ∧ ∀ y', P y' → y' = z) ∧ d = y) := by
  by_cases h : ∃ z, P z ∧ ∀ y', P y' → y' = z
  · obtain ⟨z, hz, h'⟩ := h
    rw [uniqueOr_eq hz h']
    constructor
    · rintro rfl
      exact .inl ⟨hz, h'⟩
    · rintro (⟨hy, h''⟩ | ⟨h'', -⟩)
      · exact h'' z hz
      · exact (h'' ⟨z, hz, h'⟩).elim
  · rw [uniqueOr, dite_eq_right h]
    exact ⟨fun e => .inr ⟨h, e⟩, fun h' => h'.elim (fun h' => (h ⟨y, h'⟩).elim) fun h' => h'.2⟩

/-- If the property `P x` and the element `d x` depend definably on `x`, then the only element with
the property `P x`, or `d x` if this does not make sense, depends definably on `x`. -/
theorem definableOver_uniqueOr (π : SortOver L A Y) (h : A ⊆ B) {P : X → Y → Prop} {d : X → Y}
    (hP : letI := π.plotSpace; L.DefinableOver B fun x : X × Y => P x.1 x.2)
    (hd : letI := π.plotSpace; L.DefinableOver B d) :
    letI := π.plotSpace; L.DefinableOver B fun x => uniqueOr (P x) (d x) := by
  let _ := π.plotSpace
  refine π.definableOver_of_graph h ?_
  simp only [uniqueOr_eq_iff]
  -- the condition that `f x` is the only element with the property `P x`
  have key : ∀ {Z : Type _} [PlotSpace L M Z] (e : Z → X) (f : Z → Y), L.DefinableOver B e →
      L.DefinableOver B f →
        L.DefinableOver B fun z => P (e z) (f z) ∧ ∀ y', P (e z) y' → y' = f z := by
    intro Z _ e f he hf
    refine (hP.comp (he.prodMk hf)).and (π.definableOver_forall h (DefinableOver.imp ?_ ?_))
    · exact hP.comp ((he.comp DefinableOver.fst).prodMk DefinableOver.snd)
    · exact π.definableOver_eq DefinableOver.snd (hf.comp DefinableOver.fst)
  refine (key _ _ DefinableOver.fst DefinableOver.snd).or (DefinableOver.and ?_ ?_)
  · exact (π.definableOver_exists h (P := fun (p : X × Y) z => P p.1 z ∧ ∀ y', P p.1 y' → y' = z)
      (key _ _ (DefinableOver.fst.comp DefinableOver.fst) DefinableOver.snd)).not
  · exact π.definableOver_eq (hd.comp DefinableOver.fst) DefinableOver.snd

/-- If a definable condition on the elements of a strongly minimal sort does not hold for almost all
elements, then its negation does. -/
theorem IsStronglyMinimal.eventually_not {π : SortOver L A Y} (hπ : π.IsStronglyMinimal)
    {P : Y → Prop} (hP : letI := π.plotSpace; L.DefinableOver (univ : Set M) P)
    (h : ¬ ∀ᶠ y in cofinite, P y) : ∀ᶠ y in cofinite, ¬ P y :=
  (hπ.eventually_or hP).resolve_left h

/-- A relation on a sort that is definable with parameters is definable over finitely many
parameters, in addition to the parameters of the sort. -/
theorem exists_finite_isDefinableSetOver (π : SortOver L A Y) {E : Set (Y × Y)}
    (hE : letI := π.plotSpace; L.IsDefinableSetOver (univ : Set M) E) :
    ∃ A₀ : Set M, A₀.Finite ∧ (letI := π.plotSpace; L.IsDefinableSetOver (A ∪ A₀) E) := by
  let _ := π.plotSpace
  -- the set of the pairs of tuples that represent the elements of `E`
  have hproj : ∀ {B : Set M}, A ⊆ B → L.DefinableOver B fun z : Fin π.n ⊕ Fin π.n → M =>
      (π.proj (z ∘ Sum.inl), π.proj (z ∘ Sum.inr)) := fun hB =>
    ((π.definableOver_proj hB).comp (by fun_prop)).prodMk
      ((π.definableOver_proj hB).comp (by fun_prop))
  have hE' : L.DefinableOver (univ : Set M) fun z : Fin π.n ⊕ Fin π.n → M =>
      (π.proj (z ∘ Sum.inl), π.proj (z ∘ Sum.inr)) ∈ E :=
    DefinableOver.comp hE (hproj (subset_univ A))
  obtain ⟨s, c, R, -, hR, hRc⟩ := IsDefinableSetOver.exists_family (L := L)
    (S := {z : Fin π.n ⊕ Fin π.n → M | (π.proj (z ∘ Sum.inl), π.proj (z ∘ Sum.inr)) ∈ E}) hE'
  refine ⟨range c, finite_range c, ?_⟩
  have hR' : L.IsDefinableSetOver (A ∪ range c) (R c) :=
    (hR.mono (empty_subset _)).isDefinableSetOver
      (DefinableOver.const_tuple fun i => (L.dcl M).le_closure _ (.inr ⟨i, rfl⟩))
  have hπ := π.definableOver_proj (subset_union_left (s := A) (t := range c))
  refine (congrArg (L.DefinableOver _) ?_).mp (DefinableOver.exists_tuple
    (P := fun (p : Y × Y) (z : Fin π.n ⊕ Fin π.n → M) =>
      (p.1 = π.proj (z ∘ Sum.inl) ∧ p.2 = π.proj (z ∘ Sum.inr)) ∧ z ∈ R c)
    (DefinableOver.and (DefinableOver.and
      (π.definableOver_eq (by fun_prop) (hπ.comp (by fun_prop)))
      (π.definableOver_eq (by fun_prop) (hπ.comp (by fun_prop))))
      (DefinableOver.comp hR' DefinableOver.snd)))
  ext ⟨g, g'⟩
  rw [hRc]
  constructor
  · rintro ⟨z, ⟨rfl, rfl⟩, hz⟩
    exact hz
  · intro hg
    obtain ⟨u, rfl⟩ := π.surjective g
    obtain ⟨u', rfl⟩ := π.surjective g'
    exact ⟨Sum.elim u u', ⟨rfl, rfl⟩, hg⟩

end FirstOrder.Language.SortOver
