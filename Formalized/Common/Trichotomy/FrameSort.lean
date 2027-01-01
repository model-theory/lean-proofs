module

public import Formalized.Common.GenericIsometry
import Formalized.Common.EncardUnion
import Formalized.Common.Trichotomy.Pairs
import Formalized.Common.Trichotomy.StronglyMinimal

/-!
# The sort of a minimal set with finite sets of differences

Let `M` be a strongly minimal structure, let `X` be a minimal set of `n`-tuples of elements of `M`,
and let `δ(u, v)`, for `u` and `v` in `X`, be finite sets of elements of `M`, all of it definable
over a set `A` (`Trichotomy.DifferenceSet`). We think of `δ(u, v)` as the difference of `u` and `v`.
This file constructs a strongly minimal sort of `M` with a finite invariant of pairs.

* Two elements `u` and `v` of `X` are equivalent if `δ(w, u) = δ(w, v)` and `δ(u, w) = δ(v, w)` for
  all but finitely many `w ∈ X`. The classes are finite (`DifferenceSet.exists_cls_le`), and
  together with one more element for the complement of `X` they form a strongly minimal sort
  (`DifferenceSet.sort`, `DifferenceSet.isStronglyMinimal_sort`).
* The invariant of a pair of classes is the pair of the unions of the sets `δ(u, v)` and `δ(v, u)`
  for the elements `u` and `v` of the two classes (`DifferenceSet.inv`). If `u` and `v` are
  independent generic elements of `X`, then these unions are just `δ(u, v)` and `δ(v, u)`
  (`DifferenceSet.dist_cls`).
* A class is determined by its invariants with the classes of two other generic elements
  (`DifferenceSet.eq_cls_of_inv_eq`).

"Almost all elements of `X`" means all but finitely many. A condition that is definable over a set
`E ⊇ A` holds for almost all elements of `X` if and only if it holds for one element that is not
algebraic over `E` (`DifferenceSet.iff_ae`). By this lemma every statement on almost all elements is
proved for one generic element.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u v w

namespace Trichotomy

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {A E : Set M} {n : ℕ}

/-- If an equivalence relation is trivial outside of a finite set, then all but finitely many
elements are equivalent only to themselves. -/
theorem eventually_eq_of_equivalence {Y : Type*} {R : Y → Y → Prop} (hR : Equivalence R)
    (h : ∃ B : Set Y, B.Finite ∧ ∀ y, y ∉ B → ∀ y', y' ∉ B → R y y' → y = y') :
    ∀ᶠ y in cofinite, ∀ y', y' ≠ y → ¬ R y y' := by
  obtain ⟨B, hB, h⟩ := h
  refine (hB.union (hB.biUnion (t := fun y' => {y | y ∉ B ∧ R y y'}) fun y' _ =>
    Set.Subsingleton.finite ?_)).subset ?_
  · exact fun y₁ h₁ y₂ h₂ => h _ h₁.1 _ h₂.1 (hR.trans h₁.2 (hR.symm h₂.2))
  · intro y hy
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hy
    obtain ⟨y', hy', hyy'⟩ := hy
    by_cases h₁ : y ∈ B
    · exact .inl h₁
    · refine .inr (mem_biUnion (x := y') ?_ ⟨h₁, hyy'⟩)
      by_contra h₂
      exact hy' (h y h₁ y' h₂ hyy').symm

/-- A minimal set `X` of `n`-tuples that is definable over `A`, together with finite sets `δ(u, v)`
of elements of `M` for the pairs of elements of `X`, such that for given `z` and `u` there are at
most `N` elements `v` with `z ∈ δ(u, v)`, and such that `δ(u, v)` is not empty for independent
generic elements `u` and `v`. We think of `δ(u, v)` as a representation of the difference of `u` and
`v`. -/
structure DifferenceSet (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
    (n : ℕ) where
  /-- The minimal set. -/
  X : Set (Fin n → M)
  definable_X : L.IsDefinableSetOver A X
  infinite_X : X.Infinite
  /-- The set `X` is minimal: every definable subset is finite or has a finite complement. -/
  minimal : ∀ S ⊆ X, L.IsDefinableSetOver (Set.univ : Set M) S → S.Finite ∨ (X \ S).Finite
  /-- The set that represents the difference of two elements. -/
  δ : (Fin n → M) → (Fin n → M) → Set M
  definable_δ : L.DefinableOver A fun q : ((Fin n → M) × (Fin n → M)) × M => q.2 ∈ δ q.1.1 q.1.2
  finite_δ : ∀ u v, (δ u v).Finite
  /-- The bound for the fibres of `δ`. -/
  N : ℕ
  fibre : ∀ z u, {v ∈ X | z ∈ δ u v}.encard ≤ N
  exists_pair : ∃ u ∈ X, ∃ v ∈ X, ¬ range u ⊆ L.acl M (A ∪ range v) ∧
    ¬ range v ⊆ L.acl M (A ∪ range u) ∧ (δ u v).Nonempty ∧ (δ v u).Nonempty

namespace DifferenceSet

variable (Q : DifferenceSet L A n) {u v : Fin n → M}

/-! ### Almost all elements of the minimal set -/

/-- The filter of the sets that contain all but finitely many elements of `X`. -/
def ae : Filter (Fin n → M) := cofinite ⊓ 𝓟 Q.X

/-- A condition holds for almost all elements of `X` if the set of the exceptions is finite. -/
theorem eventually_iff {P : (Fin n → M) → Prop} :
    (∀ᶠ u in Q.ae, P u) ↔ {u ∈ Q.X | ¬ P u}.Finite := by
  rw [ae, eventually_inf_principal, eventually_cofinite]
  simp only [Classical.not_imp]

/-- A condition that holds for almost all elements of `X` holds for some element. -/
instance : Q.ae.NeBot := by
  refine ⟨fun h => Q.infinite_X ?_⟩
  have h₁ : ∀ᶠ u in Q.ae, False := by rw [h]; exact eventually_bot
  simpa using Q.eventually_iff.1 h₁

/-- Almost all elements of `X` belong to `X`. -/
theorem eventually_mem : ∀ᶠ u in Q.ae, u ∈ Q.X :=
  Q.eventually_iff.2 (by simp)

/-- A definable condition holds for almost all elements of `X`, or its negation does. -/
theorem eventually_or {P : (Fin n → M) → Prop} (hP : L.DefinableOver (Set.univ : Set M) P) :
    (∀ᶠ u in Q.ae, P u) ∨ ∀ᶠ u in Q.ae, ¬ P u := by
  have hX := Q.definable_X.mono (subset_univ A)
  have hP' : L.IsDefinableSetOver (Set.univ : Set M) {u | P u} := hP
  have h := Q.minimal {u ∈ Q.X | P u} (fun u hu => hu.1) (hX.and hP)
  rw [Q.eventually_iff, Q.eventually_iff]
  rcases h with h | h
  · exact .inr (h.subset fun u hu => ⟨hu.1, not_not.1 hu.2⟩)
  · exact .inl (h.subset fun u hu => ⟨hu.1, fun h => hu.2 h.2⟩)

/-- The quantifier "for almost all elements of `X`" is definable. -/
theorem definableOver_ae (hM : L.IsStronglyMinimal M) (hE : A ⊆ E) {Z : Type*} [PlotSpace L M Z]
    {P : Z → (Fin n → M) → Prop} (hP : L.DefinableOver E fun z : Z × (Fin n → M) => P z.1 z.2) :
    L.DefinableOver E fun z => ∀ᶠ u in Q.ae, P z u := by
  have hX := Q.definable_X.mono hE
  have h₁ : L.DefinableOver E fun z => {u ∈ Q.X | ¬ P z u} := by
    refine DefinableOver.ofPred (DefinableOver.and ?_ hP.not)
    exact hX.comp DefinableOver.snd
  refine (congrArg (L.DefinableOver E) ?_).mp (hM.definableOver_infinite h₁).not
  ext z
  rw [Q.eventually_iff, not_infinite]

/-- A condition that is definable over `E` holds at an element of `X` that is not algebraic over `E`
if and only if it holds at almost all elements of `X`. -/
theorem iff_ae (hE : A ⊆ E) {P : (Fin n → M) → Prop} (hP : L.DefinableOver E P) (hu : u ∈ Q.X)
    (hu' : ¬ range u ⊆ L.acl M E) : P u ↔ ∀ᶠ v in Q.ae, P v := by
  have hX := Q.definable_X.mono hE
  have key : ∀ {P : (Fin n → M) → Prop}, L.DefinableOver E P → (∀ᶠ v in Q.ae, P v) → P u := by
    intro P hP h
    by_contra hPu
    exact hu' (range_subset_acl (S := {u ∈ Q.X | ¬ P u}) (hX.and hP.not) (Q.eventually_iff.1 h)
      ⟨hu, hPu⟩)
  refine ⟨fun h => ?_, key hP⟩
  exact (Q.eventually_or (hP.mono (subset_univ E))).resolve_right fun h' => key hP.not h' h

/-- A relation that is definable over `E` holds for one pair of elements of `X` that are generic and
independent over `E` if and only if it holds for almost all `u` and almost all `v` in `X`. -/
theorem iff_ae_ae (hM : L.IsStronglyMinimal M) (hE : A ⊆ E)
    {P : (Fin n → M) → (Fin n → M) → Prop}
    (hP : L.DefinableOver E fun q : (Fin n → M) × (Fin n → M) => P q.1 q.2) (hu : u ∈ Q.X)
    (hv : v ∈ Q.X) (hu' : ¬ range u ⊆ L.acl M E) (hv' : ¬ range v ⊆ L.acl M (E ∪ range u)) :
    P u v ↔ ∀ᶠ u' in Q.ae, ∀ᶠ v' in Q.ae, P u' v' := by
  rw [← Q.iff_ae hE (P := fun u' => ∀ᶠ v' in Q.ae, P u' v') (Q.definableOver_ae hM hE hP) hu hu']
  refine Q.iff_ae (P := P u) (hE.trans subset_union_left) ?_ hv hv'
  have hu₀ : ∀ i, u i ∈ L.dcl M (E ∪ range u) := fun i =>
    (L.dcl M).le_closure _ (.inr (mem_range_self i))
  exact (hP.mono subset_union_left).comp ((DefinableOver.const_tuple hu₀).prodMk DefinableOver.id)

/-! ### The sort -/

/-- Two elements of `X` are equivalent if they have the same differences with almost all elements of
`X`. All tuples that do not belong to `X` are equivalent. -/
def setoid : Setoid (Fin n → M) where
  r u v := (u ∈ Q.X ↔ v ∈ Q.X) ∧ (u ∈ Q.X → ∀ᶠ w in Q.ae, Q.δ w u = Q.δ w v ∧ Q.δ u w = Q.δ v w)
  iseqv := by
    refine ⟨fun u => ⟨Iff.rfl, fun _ => .of_forall fun _ => ⟨rfl, rfl⟩⟩, fun h => ⟨h.1.symm,
      fun hv => ?_⟩, fun h h' => ⟨h.1.trans h'.1, fun hu => ?_⟩⟩
    · filter_upwards [h.2 (h.1.2 hv)] with w hw
      exact ⟨hw.1.symm, hw.2.symm⟩
    · filter_upwards [h.2 hu, h'.2 (h.1.1 hu)] with w hw hw'
      exact ⟨hw.1.trans hw'.1, hw.2.trans hw'.2⟩

/-- The set of the equivalence classes. -/
def Y : Type w := Quotient Q.setoid

/-- The class of a tuple. -/
def cls (u : Fin n → M) : Q.Y := Quotient.mk Q.setoid u

/-- Every element of the sort is the class of a tuple. -/
theorem cls_surjective : Function.Surjective Q.cls := Quotient.mk_surjective

/-- Two tuples have the same class if they are equivalent. -/
theorem cls_eq_iff : Q.cls u = Q.cls v ↔
    (u ∈ Q.X ↔ v ∈ Q.X) ∧ (u ∈ Q.X → ∀ᶠ w in Q.ae, Q.δ w u = Q.δ w v ∧ Q.δ u w = Q.δ v w) :=
  Quotient.eq (r := Q.setoid)

/-- The set `X` is a union of classes. -/
theorem mem_iff_of_cls_eq (h : Q.cls u = Q.cls v) : u ∈ Q.X ↔ v ∈ Q.X :=
  (Q.cls_eq_iff.1 h).1

/-- The equality of two sets that depend definably on `x` is a definable condition on `x`. -/
theorem definableOver_setEq {Z : Type*} [PlotSpace L M Z] {S T : Z → Set M}
    (hS : L.DefinableOver E S) (hT : L.DefinableOver E T) :
    L.DefinableOver E fun x => S x = T x := by
  simp only [Set.ext_iff]
  fun_prop

/-- The set `δ(u, v)` depends definably on `u` and `v`. -/
theorem definableOver_δ {Z : Type*} [PlotSpace L M Z] (hE : A ⊆ E) {f g : Z → Fin n → M}
    (hf : L.DefinableOver E f) (hg : L.DefinableOver E g) :
    L.DefinableOver E fun x => Q.δ (f x) (g x) :=
  DefinableOver.ofPred ((Q.definable_δ.mono hE).comp
    (((hf.comp DefinableOver.fst).prodMk (hg.comp DefinableOver.fst)).prodMk DefinableOver.snd))

/-- It is definable whether two tuples have the same class. -/
theorem definableOver_cls_eq (hM : L.IsStronglyMinimal M) :
    L.DefinableOver A fun q : (Fin n → M) × (Fin n → M) => Q.cls q.1 = Q.cls q.2 := by
  have hX₁ := Q.definable_X.comp (DefinableOver.fst (L := L) (A := A) (X := Fin n → M)
    (Y := Fin n → M))
  have hX₂ := Q.definable_X.comp (DefinableOver.snd (L := L) (A := A) (X := Fin n → M)
    (Y := Fin n → M))
  simp only [cls_eq_iff]
  refine (hX₁.iff hX₂).and (hX₁.imp (Q.definableOver_ae hM subset_rfl ?_))
  exact (definableOver_setEq (Q.definableOver_δ subset_rfl (by fun_prop) (by fun_prop))
    (Q.definableOver_δ subset_rfl (by fun_prop) (by fun_prop))).and
    (definableOver_setEq (Q.definableOver_δ subset_rfl (by fun_prop) (by fun_prop))
    (Q.definableOver_δ subset_rfl (by fun_prop) (by fun_prop)))

/-- The classes of the elements of `X`, and one more element for the complement of `X`, as a sort of
`M`. -/
def sort (hM : L.IsStronglyMinimal M) : SortOver L A Q.Y where
  n := n
  proj := Q.cls
  surjective := Q.cls_surjective
  definable_eq := definableOver_iff_definable.1 ((Q.definableOver_cls_eq hM).comp
    (g := fun z : Fin n ⊕ Fin n → M => (z ∘ Sum.inl, z ∘ Sum.inr)) (by fun_prop))

/-- For almost all pairs of elements the sets `δ(u, v)` and `δ(v, u)` are not empty. -/
theorem ae_ae_nonempty (hM : L.IsStronglyMinimal M) :
    ∀ᶠ u in Q.ae, ∀ᶠ v in Q.ae, (Q.δ u v).Nonempty ∧ (Q.δ v u).Nonempty := by
  obtain ⟨u, hu, v, hv, huv, hvu, h⟩ := Q.exists_pair
  refine (Q.iff_ae_ae hM subset_rfl
    (P := fun u v => (Q.δ u v).Nonempty ∧ (Q.δ v u).Nonempty) ?_ hu hv
    (fun h => huv (h.trans ((L.acl M).monotone subset_union_left))) hvu).1 h
  have h₁ := Q.definableOver_δ subset_rfl (DefinableOver.fst (L := L) (A := A) (X := Fin n → M)
    (Y := Fin n → M)) DefinableOver.snd
  have h₂ := Q.definableOver_δ subset_rfl (DefinableOver.snd (L := L) (A := A) (X := Fin n → M)
    (Y := Fin n → M)) DefinableOver.fst
  simp only [Set.Nonempty]
  fun_prop

/-- The classes of the elements of `X` are finite, of bounded size. -/
theorem exists_cls_le (hM : L.IsStronglyMinimal M) :
    ∃ r : ℕ, ∀ u ∈ Q.X, {v | Q.cls v = Q.cls u}.encard ≤ r := by
  -- the set of the elements for which the bound `N` may be false; it is a union of classes
  let S : Set (Fin n → M) := {u ∈ Q.X | ¬ ∀ᶠ w in Q.ae, (Q.δ w u).Nonempty}
  have hS : S.Finite := Q.eventually_iff.1 ((Q.ae_ae_nonempty hM).mono fun u hu =>
    hu.mono fun w hw => hw.2)
  refine ⟨Q.N + S.ncard, fun u hu => ?_⟩
  by_cases h : ∀ᶠ w in Q.ae, (Q.δ w u).Nonempty
  · refine le_trans ?_ (by exact_mod_cast Nat.le_add_right _ _ : (Q.N : ℕ∞) ≤ _)
    by_contra hN
    obtain ⟨T, hT, hTc⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 hN))
    have hTf : T.Finite := finite_of_encard_eq_coe (k := Q.N + 1) (by exact_mod_cast hTc)
    -- there is `w` such that `δ(w, v)` is the same nonempty set for all `v ∈ T`
    have h₁ : ∀ᶠ w in Q.ae, ∀ v ∈ T, Q.δ w v = Q.δ w u :=
      (eventually_all_finite hTf).2 fun v hv =>
        ((Q.cls_eq_iff.1 (hT hv)).2 ((Q.mem_iff_of_cls_eq (hT hv)).2 hu)).mono fun w hw => hw.1
    obtain ⟨w, hw, z, hz⟩ := (h₁.and h).exists
    have h₂ : T.encard ≤ Q.N := by
      refine (encard_le_encard ?_).trans (Q.fibre z w)
      exact fun v hv => ⟨(Q.mem_iff_of_cls_eq (hT hv)).2 hu, by rw [hw v hv]; exact hz⟩
    rw [hTc] at h₂
    exact absurd h₂ (by exact_mod_cast Nat.not_succ_le_self _)
  · refine (encard_le_encard (t := S) fun v hv => ?_).trans ?_
    · have hvX := (Q.mem_iff_of_cls_eq hv).2 hu
      refine ⟨hvX, fun h' => h ?_⟩
      filter_upwards [h', (Q.cls_eq_iff.1 hv).2 hvX] with w hw hw'
      rwa [← hw'.1]
    · rw [← hS.cast_ncard_eq]
      exact_mod_cast Nat.le_add_left _ _

/-- The class of an element of `X` is finite. -/
theorem finite_cls (hM : L.IsStronglyMinimal M) (hu : u ∈ Q.X) :
    {v | Q.cls v = Q.cls u}.Finite :=
  let ⟨_, hr⟩ := Q.exists_cls_le hM
  finite_of_encard_le_coe (hr u hu)

/-- Two elements of `X` with the same class are algebraic over each other. -/
theorem range_subset_acl_of_cls_eq (hM : L.IsStronglyMinimal M) (hu : u ∈ Q.X)
    (h : Q.cls v = Q.cls u) : range v ⊆ L.acl M (A ∪ range u) := by
  have hu₀ : ∀ i, u i ∈ L.dcl M (A ∪ range u) := fun i =>
    (L.dcl M).le_closure _ (.inr (mem_range_self i))
  refine range_subset_acl (S := {v | Q.cls v = Q.cls u}) ?_ (Q.finite_cls hM hu) h
  exact ((Q.definableOver_cls_eq hM).mono subset_union_left).comp
    (DefinableOver.id.prodMk (DefinableOver.const_tuple hu₀))

/-- All tuples that do not belong to `X` have the same class. -/
theorem finite_compl_image : (Q.cls '' Q.X)ᶜ.Finite := by
  refine Set.Subsingleton.finite fun y hy y' hy' => ?_
  obtain ⟨u, rfl⟩ := Q.cls_surjective y
  obtain ⟨v, rfl⟩ := Q.cls_surjective y'
  have hu : u ∉ Q.X := fun h => hy ⟨u, h, rfl⟩
  have hv : v ∉ Q.X := fun h => hy' ⟨v, h, rfl⟩
  exact Q.cls_eq_iff.2 ⟨iff_of_false hu hv, fun h => absurd h hu⟩

/-- A condition holds for almost all elements of the sort if and only if it holds for the classes of
almost all elements of `X`. -/
theorem eventually_cofinite_iff (hM : L.IsStronglyMinimal M) {P : Q.Y → Prop} :
    (∀ᶠ y in cofinite, P y) ↔ ∀ᶠ u in Q.ae, P (Q.cls u) := by
  rw [Q.eventually_iff, eventually_cofinite]
  constructor
  · intro h
    refine (h.biUnion (t := fun y => {u ∈ Q.X | Q.cls u = y}) fun y _ => ?_).subset
      fun u hu => mem_biUnion (x := Q.cls u) hu.2 ⟨hu.1, rfl⟩
    rcases eq_empty_or_nonempty {u ∈ Q.X | Q.cls u = y} with h₁ | ⟨u, hu, rfl⟩
    · rw [h₁]
      exact finite_empty
    · exact (Q.finite_cls hM hu).subset fun v hv => hv.2
  · intro h
    refine ((h.image Q.cls).union Q.finite_compl_image).subset fun y hy => ?_
    by_cases hy' : y ∈ Q.cls '' Q.X
    · obtain ⟨u, hu, rfl⟩ := hy'
      exact .inl ⟨u, ⟨hu, hy⟩, rfl⟩
    · exact .inr hy'

/-- The sort is strongly minimal. -/
theorem isStronglyMinimal_sort (hM : L.IsStronglyMinimal M) : (Q.sort hM).IsStronglyMinimal :=
  hM.sort_of_minimal (Q.sort hM) (X := Q.X) (Q.definable_X.mono (subset_univ A)) Q.infinite_X
    Q.minimal (fun _ hu => (Q.finite_cls hM hu).subset fun _ hv => hv.2) Q.finite_compl_image

/-! ### The invariant of pairs -/

/-- The union of the sets `δ(u, v)` for the elements `u` and `v` of two classes. -/
def dist (y y' : Q.Y) : Set M :=
  {z | ∃ u, u ∈ Q.X ∧ ∃ v, v ∈ Q.X ∧ Q.cls u = y ∧ Q.cls v = y' ∧ z ∈ Q.δ u v}

/-- If `u` and `v` are independent generic elements of `X`, then `δ(u, v)` depends only on the
classes of `u` and `v`. -/
theorem dist_cls (hM : L.IsStronglyMinimal M) (hu : u ∈ Q.X) (hv : v ∈ Q.X)
    (huv : ¬ range u ⊆ L.acl M (A ∪ range v)) (hvu : ¬ range v ⊆ L.acl M (A ∪ range u)) :
    Q.dist (Q.cls u) (Q.cls v) = Q.δ u v := by
  -- if `u'` is equivalent to `u`, then `δ(u', w) = δ(u, w)` and `δ(w, u') = δ(w, u)` for all `w`
  -- that are not algebraic over `u`
  have key : ∀ {u u' w : Fin n → M}, u ∈ Q.X → Q.cls u' = Q.cls u → w ∈ Q.X →
      ¬ range w ⊆ L.acl M (A ∪ range u) → Q.δ w u' = Q.δ w u ∧ Q.δ u' w = Q.δ u w := by
    intro u u' w hu hu' hw hwu
    have hE : A ⊆ L.acl M (A ∪ range u) := subset_union_left.trans ((L.acl M).le_closure _)
    have h₁ : ∀ i, u i ∈ L.dcl M (L.acl M (A ∪ range u)) := fun i =>
      (L.dcl M).le_closure _ ((L.acl M).le_closure _ (.inr (mem_range_self i)))
    have h₂ : ∀ i, u' i ∈ L.dcl M (L.acl M (A ∪ range u)) := fun i =>
      (L.dcl M).le_closure _ (Q.range_subset_acl_of_cls_eq hM hu hu' (mem_range_self i))
    refine (Q.iff_ae hE (P := fun w => Q.δ w u' = Q.δ w u ∧ Q.δ u' w = Q.δ u w) ?_ hw
      (by rwa [(L.acl M).idempotent])).2
      ((Q.cls_eq_iff.1 hu').2 ((Q.mem_iff_of_cls_eq hu').2 hu))
    have h₃ := DefinableOver.const_tuple (X := Fin n → M) h₁
    have h₄ := DefinableOver.const_tuple (X := Fin n → M) h₂
    exact (definableOver_setEq (Q.definableOver_δ hE DefinableOver.id h₄)
      (Q.definableOver_δ hE DefinableOver.id h₃)).and
      (definableOver_setEq (Q.definableOver_δ hE h₄ DefinableOver.id)
      (Q.definableOver_δ hE h₃ DefinableOver.id))
  ext z
  constructor
  · rintro ⟨u', hu', v', hv', hu'u, hv'v, hz⟩
    have h₁ : ¬ range u' ⊆ L.acl M (A ∪ range v) := by
      intro h
      refine huv ((Q.range_subset_acl_of_cls_eq hM hu' hu'u.symm).trans ?_)
      refine ((L.acl M).monotone (union_subset ?_ h)).trans ((L.acl M).idempotent _).subset
      exact subset_union_left.trans ((L.acl M).le_closure _)
    rwa [(key hv hv'v hu' h₁).1, (key hu hu'u hv hvu).2] at hz
  · exact fun hz => ⟨u, hu, v, hv, rfl, rfl, hz⟩

/-- The set `dist y y'` depends definably on the classes `y` and `y'`. -/
theorem definableOver_dist (hM : L.IsStronglyMinimal M) (hE : A ⊆ E) {Z : Type*} [PlotSpace L M Z]
    {f g : Z → Q.Y} (hf : letI := (Q.sort hM).plotSpace; L.DefinableOver E f)
    (hg : letI := (Q.sort hM).plotSpace; L.DefinableOver E g) :
    L.DefinableOver E fun x => Q.dist (f x) (g x) := by
  let _ := (Q.sort hM).plotSpace
  have hX := Q.definable_X.mono hE
  have hcls : L.DefinableOver E Q.cls := (Q.sort hM).definableOver_proj hE
  have h₁ : L.DefinableOver E fun q : ((Z × M) × (Fin n → M)) × (Fin n → M) =>
      Q.cls q.1.2 = f q.1.1.1 :=
    (Q.sort hM).definableOver_eq (hcls.comp (by fun_prop)) (hf.comp (by fun_prop))
  have h₂ : L.DefinableOver E fun q : ((Z × M) × (Fin n → M)) × (Fin n → M) =>
      Q.cls q.2 = g q.1.1.1 :=
    (Q.sort hM).definableOver_eq (hcls.comp (by fun_prop)) (hg.comp (by fun_prop))
  have h₃ : L.DefinableOver E fun q : ((Z × M) × (Fin n → M)) × (Fin n → M) =>
      q.1.1.2 ∈ Q.δ q.1.2 q.2 :=
    DefinableOver.mem (Q.definableOver_δ hE (by fun_prop) (by fun_prop)) (by fun_prop)
  refine DefinableOver.ofPred (DefinableOver.exists_tuple ?_)
  refine DefinableOver.and (hX.comp (by fun_prop)) (DefinableOver.exists_tuple ?_)
  exact (hX.comp (by fun_prop)).and (h₁.and (h₂.and h₃))

/-- For almost all `u` and `v` the set `dist` of the classes of `u` and `v` is `δ(u, v)`. -/
theorem ae_ae_dist (hM : L.IsStronglyMinimal M) : ∀ᶠ u in Q.ae, ∀ᶠ v in Q.ae,
    Q.dist (Q.cls u) (Q.cls v) = Q.δ u v ∧ Q.dist (Q.cls v) (Q.cls u) = Q.δ v u := by
  obtain ⟨u, hu, v, hv, huv, hvu, -⟩ := Q.exists_pair
  refine (Q.iff_ae_ae hM subset_rfl (P := fun u v => Q.dist (Q.cls u) (Q.cls v) = Q.δ u v ∧
    Q.dist (Q.cls v) (Q.cls u) = Q.δ v u) ?_ hu hv
    (fun h => huv (h.trans ((L.acl M).monotone subset_union_left))) hvu).1
    ⟨Q.dist_cls hM hu hv huv hvu, Q.dist_cls hM hv hu hvu huv⟩
  let _ := (Q.sort hM).plotSpace
  have hcls : L.DefinableOver A Q.cls := (Q.sort hM).definableOver_proj subset_rfl
  exact (definableOver_setEq (Q.definableOver_dist hM subset_rfl (hcls.comp DefinableOver.fst)
      (hcls.comp DefinableOver.snd)) (Q.definableOver_δ subset_rfl (by fun_prop) (by fun_prop))).and
    (definableOver_setEq (Q.definableOver_dist hM subset_rfl (hcls.comp DefinableOver.snd)
      (hcls.comp DefinableOver.fst)) (Q.definableOver_δ subset_rfl (by fun_prop) (by fun_prop)))

/-- For given `y` and `z` there are boundedly many classes `y'` with `z ∈ dist y y'`. -/
theorem exists_dist_le (hM : L.IsStronglyMinimal M) :
    ∃ m₀ : ℕ, ∀ y z, {y' | z ∈ Q.dist y y'}.encard ≤ m₀ := by
  obtain ⟨r, hr⟩ := Q.exists_cls_le hM
  refine ⟨r * Q.N, fun y z => ?_⟩
  rw [Nat.cast_mul]
  have hT : {u ∈ Q.X | Q.cls u = y}.encard ≤ r := by
    rcases eq_empty_or_nonempty {u ∈ Q.X | Q.cls u = y} with h | ⟨u, hu, rfl⟩
    · simp [h]
    · exact (encard_le_encard (sep_subset_ofPred _ _)).trans (hr u hu)
  refine (encard_le_encard ?_).trans (Set.encard_biUnion_le_mul hT
    (t := fun u => Q.cls '' {v ∈ Q.X | z ∈ Q.δ u v}) fun u _ =>
      (encard_image_le _ _).trans (Q.fibre z u))
  rintro y' ⟨u, hu, v, hv, huy, rfl, hz⟩
  exact mem_biUnion (x := u) ⟨hu, huy⟩ ⟨v, ⟨hv, hz⟩, rfl⟩

/-- The invariant of a pair of classes: the pair of the sets `dist y y'` and `dist y' y`. -/
noncomputable def inv (hM : L.IsStronglyMinimal M) :
    FiniteInvariant (Q.sort hM) (Set M × Set M) where
  δ y y' := (Q.dist y y', Q.dist y' y)
  definable := by
    let _ := (Q.sort hM).plotSpace
    simp only [Prod.ext_iff]
    exact (definableOver_setEq (Q.definableOver_dist hM subset_rfl (by fun_prop) (by fun_prop))
      (Q.definableOver_dist hM subset_rfl (by fun_prop) (by fun_prop))).and
      (definableOver_setEq (Q.definableOver_dist hM subset_rfl (by fun_prop) (by fun_prop))
      (Q.definableOver_dist hM subset_rfl (by fun_prop) (by fun_prop)))
  m₀ := (Q.exists_dist_le hM).choose
  finite_fibres := by
    refine (Q.eventually_cofinite_iff hM).2 ?_
    filter_upwards [Q.ae_ae_dist hM, Q.ae_ae_nonempty hM] with u hu hu'
    refine (Q.eventually_cofinite_iff hM).2 ?_
    filter_upwards [hu, hu'] with v hv hv' y
    obtain ⟨z, hz⟩ := hv'.1
    refine (encard_le_encard ?_).trans ((Q.exists_dist_le hM).choose_spec y z)
    intro y' hy'
    have h₁ : Q.dist y y' = Q.dist (Q.cls u) (Q.cls v) := (Prod.ext_iff.1 hy').1
    rw [mem_ofPred_eq, h₁, hv.1]
    exact hz
  separates := by
    have h₁ : ∀ᶠ y in cofinite, ∃ v, v ∈ Q.X ∧ Q.cls v = y ∧ ∀ᶠ u in Q.ae,
        Q.dist (Q.cls v) (Q.cls u) = Q.δ v u ∧ Q.dist (Q.cls u) (Q.cls v) = Q.δ u v :=
      (Q.eventually_cofinite_iff hM).2 ((Q.eventually_mem.and (Q.ae_ae_dist hM)).mono
        fun v hv => ⟨v, hv.1, rfl, hv.2⟩)
    refine (eventually_eq_of_equivalence (R := fun y y' => ∀ᶠ x in cofinite,
      (Q.dist x y, Q.dist y x) = (Q.dist x y', Q.dist y' x)) ?_ ⟨_, h₁, ?_⟩)
    · exact ⟨fun y => .of_forall fun _ => rfl, fun h => h.mono fun _ hx => hx.symm,
        fun h h' => (h.and h').mono fun _ hx => hx.1.trans hx.2⟩
    · intro y hy y' hy' h
      obtain ⟨v, hv, rfl, hvu⟩ := not_not.1 hy
      obtain ⟨v', hv', rfl, hvu'⟩ := not_not.1 hy'
      refine Q.cls_eq_iff.2 ⟨iff_of_true hv hv', fun _ => ?_⟩
      filter_upwards [(Q.eventually_cofinite_iff hM).1 h, hvu, hvu'] with u h₁ h₂ h₃
      rw [Prod.ext_iff] at h₁
      exact ⟨by rw [← h₂.2, ← h₃.2]; exact h₁.1, by rw [← h₂.1, ← h₃.1]; exact h₁.2⟩
  symm _ _ _ _ h := Prod.ext (Prod.ext_iff.1 h).2 (Prod.ext_iff.1 h).1

/-- **A class is determined by two of its invariants.** Let `p₀`, `p₁` and `q` be independent
generic elements of `X`. If an element `y` of the sort has the same invariants with the classes of
`p₀` and `p₁` as the class of `q`, then `y` is the class of `q`. -/
theorem eq_cls_of_inv_eq (hM : L.IsStronglyMinimal M) {p₀ p₁ q : Fin n → M} (hp₀ : p₀ ∈ Q.X)
    (hp₁ : p₁ ∈ Q.X) (hq : q ∈ Q.X) (h₀ : ¬ range p₀ ⊆ L.acl M (A ∪ range q))
    (h₀' : ¬ range q ⊆ L.acl M (A ∪ range p₀)) (hne : (Q.δ p₀ q).Nonempty)
    (h₁ : ¬ range p₁ ⊆ L.acl M (A ∪ range p₀ ∪ range q)) {y : Q.Y}
    (hy₀ : (Q.inv hM).δ (Q.cls p₀) y = (Q.inv hM).δ (Q.cls p₀) (Q.cls q))
    (hy₁ : (Q.inv hM).δ (Q.cls p₁) y = (Q.inv hM).δ (Q.cls p₁) (Q.cls q)) : y = Q.cls q := by
  let _ := (Q.sort hM).plotSpace
  let C := L.acl M (A ∪ range p₀ ∪ range q)
  have hCC : L.acl M C = C := (L.acl M).idempotent _
  have hle : A ∪ range p₀ ∪ range q ⊆ C := (L.acl M).le_closure _
  have hAC : A ⊆ C := (subset_union_left.trans subset_union_left).trans hle
  have hsub : ∀ {S T : Set M}, S ⊆ C → T ⊆ L.acl M S → T ⊆ C := fun hS hT =>
    hT.trans (((L.acl M).monotone hS).trans hCC.subset)
  have hdcl : ∀ {u : Fin n → M}, range u ⊆ C → ∀ i, u i ∈ L.dcl M C := fun hu i =>
    (L.dcl M).le_closure _ (hu (mem_range_self i))
  have hp₀C : range p₀ ⊆ C := (subset_union_right.trans subset_union_left).trans hle
  have hqC : range q ⊆ C := subset_union_right.trans hle
  -- the class `y` is represented by an element `v` that is algebraic over `p₀` and `q`
  obtain ⟨z, hz⟩ := hne
  have hzC : z ∈ C := by
    refine mem_acl_of_finite (S := Q.δ p₀ q) ?_ (Q.finite_δ p₀ q) hz
    exact DefinableOver.mem (Q.definableOver_δ (subset_union_left.trans subset_union_left)
      (DefinableOver.const_tuple fun i => (L.dcl M).le_closure _ (.inl (.inr (mem_range_self i))))
      (DefinableOver.const_tuple fun i => (L.dcl M).le_closure _ (.inr (mem_range_self i))))
      DefinableOver.id
  have hz' : z ∈ Q.dist (Q.cls p₀) y := by
    have h₂ : Q.dist (Q.cls p₀) y = Q.dist (Q.cls p₀) (Q.cls q) := (Prod.ext_iff.1 hy₀).1
    rwa [h₂, Q.dist_cls hM hp₀ hq h₀ h₀']
  obtain ⟨u, hu, v, hv, hup, rfl, hzv⟩ := hz'
  have huC : range u ⊆ C :=
    hsub (union_subset hAC hp₀C) (Q.range_subset_acl_of_cls_eq hM hp₀ hup)
  have hvC : range v ⊆ C := by
    refine hsub (union_subset hAC (union_subset huC (singleton_subset_iff.2 hzC)))
      (range_subset_acl (S := {v ∈ Q.X | z ∈ Q.δ u v}) ?_ (finite_of_encard_le_coe
        (Q.fibre z u)) ⟨hv, hzv⟩)
    have hz₁ : z ∈ L.dcl M (A ∪ (range u ∪ {z})) := (L.dcl M).le_closure _ (.inr (.inr rfl))
    have hu₁ : ∀ i, u i ∈ L.dcl M (A ∪ (range u ∪ {z})) := fun i =>
      (L.dcl M).le_closure _ (.inr (.inl (mem_range_self i)))
    exact (Q.definable_X.mono subset_union_left).and (DefinableOver.mem
      (Q.definableOver_δ subset_union_left (DefinableOver.const_tuple hu₁) DefinableOver.id)
      (DefinableOver.const hz₁))
  -- so the equality of the invariants with `p₁` holds for almost all elements in the place of `p₁`
  have hcls : L.DefinableOver C Q.cls := (Q.sort hM).definableOver_proj hAC
  have hinv := (Q.inv hM).definable.mono hAC
  have h₂ : ∀ᶠ w in Q.ae, (Q.inv hM).δ (Q.cls w) (Q.cls v) = (Q.inv hM).δ (Q.cls w) (Q.cls q) := by
    refine (Q.iff_ae hAC (P := fun w => (Q.inv hM).δ (Q.cls w) (Q.cls v) =
      (Q.inv hM).δ (Q.cls w) (Q.cls q)) ?_ hp₁ (by rwa [hCC])).1 hy₁
    exact hinv.comp ((hcls.prodMk (hcls.comp (DefinableOver.const_tuple (hdcl hvC)))).prodMk
      (hcls.prodMk (hcls.comp (DefinableOver.const_tuple (hdcl hqC)))))
  -- almost all classes are determined by their invariants with almost all other classes
  by_contra hne
  have h₃ := (Q.iff_ae subset_rfl (P := fun u => ∀ y', y' ≠ Q.cls u →
    ¬ ∀ᶠ x in cofinite, (Q.inv hM).δ x (Q.cls u) = (Q.inv hM).δ x y') ?_ hq
    (fun h => h₀' (h.trans ((L.acl M).monotone subset_union_left)))).2
    ((Q.eventually_cofinite_iff hM).1 (Q.inv hM).separates)
  · exact h₃ _ hne ((Q.eventually_cofinite_iff hM).2 (h₂.mono fun _ h => h.symm))
  · have hcls : L.DefinableOver A Q.cls := (Q.sort hM).definableOver_proj subset_rfl
    refine (Q.sort hM).definableOver_forall subset_rfl (DefinableOver.imp
      ((Q.sort hM).definableOver_eq DefinableOver.snd (hcls.comp DefinableOver.fst)).not
      ((Q.isStronglyMinimal_sort hM).definableOver_eventually subset_rfl ?_).not)
    exact (Q.inv hM).definable.comp ((DefinableOver.snd.prodMk
      (hcls.comp (DefinableOver.fst.comp DefinableOver.fst))).prodMk
      (DefinableOver.snd.prodMk (DefinableOver.snd.comp DefinableOver.fst)))

end DifferenceSet

end Trichotomy
