module

public import Formalized.P0021.Subsets.Ball
public import Formalized.P0021.Subsets.Sorts
import Formalized.Common.SortOver
import Formalized.Common.Trichotomy.StronglyMinimal

/-!
# The locus of a curve in a strongly minimal structure

Let `M` be a strongly minimal structure that is a sort of the valued field `K`, such that all
relations of `M` are definable in `K`. Let `e : K → M ^ n` be a map that is definable in `K` and
injective on the open unit ball. A *locus* of `e` (`P0021.IsLocus`) is a subset `X` of `M ^ n` that
is definable in `M`, contains `e x` for almost all points `x` of the ball
(`P0021.ballFilter`), and is minimal: every definable subset of `X` is finite or has a finite
complement in `X`. So a condition that is definable in `M` holds for `e x`, for almost all `x`, if
and only if it holds for all but finitely many elements of `X` (`P0021.IsLocus.eventually_iff`).

* `P0021.exists_isLocus`: a locus exists if almost all points `e x` belong to a definable set in
  which only a bounded number of elements have a given first coordinate.
* `P0021.IsLocus.eventually_eventually`: suppose that for infinitely many curves `u i`, which are
  different from each other almost everywhere, the pair `(u i y, e' y)` satisfies a definable
  condition for almost all `y`. Then for almost all `y` and almost all `x` the pair `(e x, e' y)`
  satisfies this condition. Here we use that the finite sets in a definable family have bounded
  size.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language TauCeti

universe u u' v' w'

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M] [PlotSpace valLang K M] {n m : ℕ}

variable (L') in
/-- The set `X` is a *locus* of the curve `e`: it is definable in `M`, it contains almost all points
`e x`, and every definable subset of `X` is finite or has a finite complement in `X`. -/
structure IsLocus (e : K → Fin n → M) (X : Set (Fin n → M)) : Prop where
  definable_curve : Def[K] e
  injOn : InjOn e {x | v x < 1}
  definable : L'.IsDefinableSetOver (univ : Set M) X
  minimal : ∀ S ⊆ X, L'.IsDefinableSetOver (univ : Set M) S → S.Finite ∨ (X \ S).Finite
  eventually_mem : ∀ᶠ x in ballFilter K, e x ∈ X

variable [IsAlgClosed K] {e : K → Fin n → M} {e' : K → Fin m → M}

omit [IsAlgClosed K] in
/-- An injective curve avoids every finite set, for almost all points of the ball. -/
theorem eventually_notMem_of_finite {T : Type*} {e : K → T} (he : InjOn e {x | v x < 1})
    {S : Set T} (hS : S.Finite) : ∀ᶠ x in ballFilter K, e x ∉ S := by
  have h : {x | v x < 1 ∧ e x ∈ S}.Finite :=
    Set.Finite.of_finite_image (hS.subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.2))
      (he.mono fun x hx => hx.1)
  filter_upwards [eventually_ball, ballFilter_le_cofinite h.compl_mem_cofinite] with x hx hx' hS
  exact hx' ⟨hx, hS⟩

/-- Suppose that a definable subset `E` of a power of a strongly minimal structure has at most `N`
elements with a given `i`-th coordinate. Then there are no `N + 1` disjoint infinite definable
subsets of `E`. -/
theorem not_exists_disjoint_of_fibre (hM : L'.IsStronglyMinimal M) {E : Set (Fin n → M)} {i : Fin n}
    {N : ℕ} (hN : ∀ y, {u ∈ E | u i = y}.encard ≤ N) :
    ¬ ∃ W : Fin (N + 1) → Set (Fin n → M), (∀ j, L'.IsDefinableSetOver (univ : Set M) (W j) ∧
      W j ⊆ E ∧ (W j).Infinite) ∧ Pairwise fun j j' => Disjoint (W j) (W j') := by
  rintro ⟨W, hW, hd⟩
  have _ : Infinite M := hM.1
  -- the projection of every one of these sets is cofinite
  have h₁ (j : Fin (N + 1)) : ∀ᶠ y in cofinite, ∃ u ∈ W j, u i = y := by
    have hj := (hW j).1
    refine (hM.eventually_or (.exists_tuple (.and ?_ ?_))).resolve_right fun h => (hW j).2.2 ?_
    · exact DefinableOver.comp hj .snd
    · fun_prop
    · have h₂ : {y | ∃ u ∈ W j, u i = y}.Finite := by simpa using h
      refine Set.Finite.subset (h₂.biUnion (t := fun y => {u ∈ E | u i = y})
        fun y _ => finite_of_encard_le_coe (hN y)) fun u hu => ?_
      exact mem_biUnion (x := u i) ⟨u, hu, rfl⟩ ⟨(hW j).2.1 hu, rfl⟩
  obtain ⟨y, hy⟩ := (eventually_all.2 h₁).exists
  choose u hu hy using hy
  refine (Set.encard_gt_iff_exists_fin (S := {u ∈ E | u i = y})).2 ⟨u, fun j j' hjj' h => ?_,
    fun j => ⟨(hW j).2.1 (hu j), hy j⟩⟩ (hN y)
  exact disjoint_left.1 (hd hjj') (hu j) (h ▸ hu j')

section Locus

variable [IsInduced K L' M] [IsSort valLang K M]

/-- **Existence of a locus.** Let `e` be an injective curve in `M ^ n`, and suppose that almost all
points `e x` belong to a definable set that has a bounded number of elements with a given `i`-th
coordinate. Then this set contains a locus of `e`. -/
theorem exists_isLocus (hM : L'.IsStronglyMinimal M) (he : Def[K] e) (hinj : InjOn e {x | v x < 1})
    {E : Set (Fin n → M)} (hE : L'.IsDefinableSetOver (univ : Set M) E) {i : Fin n} {N : ℕ}
    (hN : ∀ y, {u ∈ E | u i = y}.encard ≤ N) (h : ∀ᶠ x in ballFilter K, e x ∈ E) :
    ∃ X ⊆ E, IsLocus L' e X := by
  have hinf : E.Infinite := fun hf => by
    obtain ⟨x, hx, hx'⟩ := (h.and (eventually_notMem_of_finite hinj hf)).exists
    exact hx' hx
  obtain ⟨r, W, -, hWE, -, hW⟩ :=
    exists_minimal_partition hE hinf (not_exists_disjoint_of_fibre hM hN)
  -- almost all points belong to one of the minimal sets
  obtain ⟨j, hj⟩ := exists_eventually_ball (P := fun j x => e x ∈ W j)
    (fun j => (def_of_definable (L' := L') (hW j).1).comp he) (h.mono fun x hx => by
      rw [← hWE] at hx
      exact mem_iUnion.1 hx)
  exact ⟨W j, hWE ▸ subset_iUnion W j, he, hinj, (hW j).1, (hW j).2.2, hj⟩

namespace IsLocus

variable {X : Set (Fin n → M)} (h : IsLocus L' e X)

include h

omit [IsAlgClosed K] [IsInduced K L' M] [IsSort valLang K M] in
/-- A definable condition that holds for infinitely many elements of the locus holds for almost all
points of the curve. -/
theorem eventually_of_infinite {S : Set (Fin n → M)}
    (hS : L'.IsDefinableSetOver (univ : Set M) S) (hinf : (X ∩ S).Infinite) :
    ∀ᶠ x in ballFilter K, e x ∈ S := by
  have h₁ := (h.minimal (X ∩ S) inter_subset_left (.and h.definable hS)).resolve_left hinf
  filter_upwards [h.eventually_mem, eventually_notMem_of_finite h.injOn h₁] with x hx hx'
  by_contra hS
  exact hx' ⟨hx, fun h₂ => hS h₂.2⟩

omit [IsInduced K L' M] [IsSort valLang K M] in
/-- A definable condition holds for almost all points of the curve if and only if it holds for all
but finitely many elements of the locus. -/
theorem eventually_iff {S : Set (Fin n → M)} (hS : L'.IsDefinableSetOver (univ : Set M) S) :
    (∀ᶠ x in ballFilter K, e x ∈ S) ↔ (X \ S).Finite := by
  constructor
  · intro h₁
    by_contra hinf
    have h₂ : ∀ᶠ x in ballFilter K, e x ∈ Sᶜ :=
      h.eventually_of_infinite (S := Sᶜ) (DefinableOver.not hS) (by rwa [← sdiff_eq])
    obtain ⟨x, hx, hx'⟩ := (h₁.and h₂).exists
    exact hx' hx
  · intro hfin
    filter_upwards [h.eventually_mem, eventually_notMem_of_finite h.injOn hfin] with x hx hx'
    by_contra hS
    exact hx' ⟨hx, hS⟩

omit [IsInduced K L' M] [IsSort valLang K M] in
/-- A locus is infinite. -/
theorem infinite : X.Infinite := fun hf => by
  obtain ⟨x, hx, hx'⟩ :=
    (h.eventually_mem.and (eventually_notMem_of_finite h.injOn hf)).exists
  exact hx' hx

omit [IsAlgClosed K] [IsInduced K L' M] [IsSort valLang K M] in
/-- Let `S` be a definable relation. Suppose that there are infinitely many curves `u i` in the
locus of `e` that are different from each other almost everywhere, such that `(u i y, e' y) ∈ S` for
almost all `y`. Then for almost all `y`, for almost all `x`, the pair `(e x, e' y)` belongs to `S`.
-/
theorem eventually_eventually (hM : L'.IsStronglyMinimal M) {S : Set ((Fin n → M) × (Fin m → M))}
    (hS : L'.IsDefinableSetOver (univ : Set M) S) {ι : Type*} [Infinite ι]
    {u : ι → K → Fin n → M} (hu : ∀ i j, i ≠ j → ∀ᶠ y in ballFilter K, u i y ≠ u j y)
    (huX : ∀ i, ∀ᶠ y in ballFilter K, u i y ∈ X)
    (huS : ∀ i, ∀ᶠ y in ballFilter K, (u i y, e' y) ∈ S) :
    ∀ᶠ y in ballFilter K, ∀ᶠ x in ballFilter K, (e x, e' y) ∈ S := by
  have hX := h.definable
  obtain ⟨N, hN⟩ := hM.exists_encard_le (S := fun c : Fin m → M => {w | w ∈ X ∧ (w, c) ∈ S})
    (by fun_prop (disch := assumption))
  let f := Infinite.natEmbedding ι
  have h₁ : ∀ᶠ y in ballFilter K, ∀ i j : Fin (N + 1), i ≠ j → u (f i) y ≠ u (f j) y := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun y h => (h hij).elim
    · exact (hu _ _ fun h => hij (Fin.ext (f.injective h))).mono fun y hy _ => hy
  have h₂ : ∀ᶠ y in ballFilter K, ∀ i : Fin (N + 1), u (f i) y ∈ X ∧ (u (f i) y, e' y) ∈ S :=
    eventually_all.2 fun i => (huX _).and (huS _)
  filter_upwards [h₁, h₂] with y hy hy'
  refine h.eventually_of_infinite (S := {w | (w, e' y) ∈ S}) ?_ ?_
  · have hc (i) : e' y i ∈ L'.dcl M (univ : Set M) := (L'.dcl M).le_closure _ (mem_univ _)
    exact DefinableOver.comp hS (g := fun w : Fin n → M => (w, e' y))
      (.prodMk .id (.const_tuple hc))
  · exact (hN (e' y)).resolve_right
      (Set.encard_gt_iff_exists_fin.2 ⟨fun i => u (f i) y, hy, hy'⟩)

end IsLocus

end Locus

end P0021
