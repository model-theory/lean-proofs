module

public import Formalized.P0052.Choice
public import Formalized.P0052.LimitLists
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Countable
import Formalized.Common.EncardUnion
import Formalized.P0052.Balls

/-!
# P0052: the balls at which a finite cover changes

For every point `u` of `X` let `f u` be a list of `q` subsets of a set `I`. The boundary for a
finite set `S ⊆ I` (`P0052.boundary`) consists of the balls that are needed in order to describe how
the numbers of entries of `f u` with a given trace on `S` depend on `u`. The main result of this
file is `P0052.exists_countable_boundary_subset`: if the boundaries for all sets `S` with at most
`2 ^ q` elements are finite and their size is bounded, then there are countable sets `C i` of balls,
one for every element `i` of `I`, such that every ball of the boundary for `S` belongs to `C i` for
a single element `i` of `S`. The sets `C i` are preserved by all symmetries.

The proof uses the limit lists at a component `l` that does not contain the whole set, and the
matchings for finite sets `S`, from `Formalized.P0052.LimitLists`. The boundary for `S` contains a
member of `l` if and only if the matching for `S` is not full. By downward induction on `d` we
choose a full set `Y l` of triples for every such component `l`, such that `Y l` is contained in the
matching for `S` whenever `S` has at most `2 ^ d` elements and shows more than `d` traces at `l`,
with a bounded number of exceptions `l` for every `S` (`P0052.IsGoodFamily`).

In the step from `d + 1` to `d` we would like to replace `Y l` by the matching for `S` if `Y l` is
not contained in it. Two sets `S` and `S'` lead to the same decision, with few exceptions `l`: if
`S ∪ S'` shows more than `d + 1` traces, then `Y l` is contained in the matching for `S ∪ S'`, and
hence in both matchings; otherwise the matchings for `S`, `S ∪ S'` and `S'` are the same
(`P0052.IsGoodFamily.encard_cellLabel_ne_le`). Therefore `P0052.exists_invariant_choice` gives one
choice that agrees with the decision for every `S`, with few exceptions, and that is preserved by
all symmetries. In order to apply it, we divide the components without a member in the boundary for
`S` into a bounded number of cells (`P0052.cell`).

For `d = 0` it follows that `Y l` is contained in the matching for `{i}` for all but finitely many
components `l`. The set `C i` consists of the members of these exceptional components and of the
component of the whole set. If the component `l` contains no member of `C i` for any `i ∈ S`, then
`Y l` is contained in the matching for `S`. So the matching is full, and no member of `l` belongs to
the boundary for `S`.
-/

@[expose] public section

namespace P0052

variable {X I : Type*} {𝓑 : Set (Set X)} {q : ℕ} {f : X → Fin q → Set I}

/-- For every finite set `S`, only countably many balls belong to the boundary. -/
theorem countable_boundary (h𝓑 : IsBallFamily 𝓑) (n : ℕ) (S : Finset I) :
    (boundary 𝓑 f n S).Countable := by
  have h : (⋃ α ∈ S.powerset, ⋃ k ∈ Finset.range q, {B | ∃ R : Finset (Set X),
      (R : Set (Set X)) ⊆ 𝓑 ∧ oddSet R = level f S α k ∧ IsReduced R ∧ B ∈ R}).Countable :=
    S.powerset.countable_toSet.biUnion fun α _ => (Finset.range q).countable_toSet.biUnion
      fun k _ => h𝓑.countable_isReduced _
  refine h.mono ?_
  rintro B ⟨α, hα, -, k, hk, R, hR, hRk, hred, -, hB⟩
  simp only [Set.mem_iUnion]
  exact ⟨α, Finset.mem_powerset.2 hα, k, Finset.mem_range.2 hk, R, hR, hRk, hred, hB⟩

/-! ### Marks and cells -/

/-- The *marks* of a finite set `S`: the balls of the boundary for `S`, and the whole set. -/
def marks (𝓑 : Set (Set X)) (f : X → Fin q → Set I) (n : ℕ) (S : Finset I) : Set (Set X) :=
  insert Set.univ (boundary 𝓑 f n S)

/-- The *cell* of a mark `A` of `S`: the components that contain no mark, and whose members are
contained in `A`, but not in a mark that is properly contained in `A`. -/
def cell (𝓑 : Set (Set X)) (f : X → Fin q → Set I) (n : ℕ) (S : Finset I) (A : Set X) :
    Set (Set (Set X)) :=
  {l ∈ properComponents 𝓑 | (∀ D ∈ marks 𝓑 f n S, D ∉ l) ∧
    ∀ C ∈ l, C ⊆ A ∧ ∀ D ∈ marks 𝓑 f n S, D ⊂ A → ¬ C ⊆ D}

section Cells

variable (h𝓑 : IsBallFamily 𝓑) {n K : ℕ} {S : Finset I} {l l' : Set (Set X)} {A D x : Set X}

theorem encard_marks_le (hK : (boundary 𝓑 f n S).encard ≤ K) :
    (marks 𝓑 f n S).encard ≤ (K + 1 : ℕ) := by
  push_cast
  exact (Set.encard_insert_le _ _).trans (by gcongr)

include h𝓑

theorem marks_subset : marks 𝓑 f n S ⊆ 𝓑 := Set.insert_subset h𝓑.univ_mem boundary_subset

/-- If the component of the ball `x` contains no mark, `x` is contained in the mark `A`, and `x` is
not contained in a mark that is properly contained in `A`, then the component belongs to the cell of
`A`. -/
theorem component_mem_cell (hA : A ∈ marks 𝓑 f n S) (hx : x ∈ 𝓑)
    (hxS : ∀ D ∈ marks 𝓑 f n S, D ∉ component 𝓑 x) (hxA : x ⊆ A)
    (hxD : ∀ D ∈ marks 𝓑 f n S, D ⊂ A → ¬ x ⊆ D) : component 𝓑 x ∈ cell 𝓑 f n S A := by
  have hxx := h𝓑.mem_component_self hx
  refine ⟨⟨hxS _ (Set.mem_insert _ _), x, hx, rfl⟩, hxS, fun C hC => ⟨?_, fun D hD hDA hCD => ?_⟩⟩
  · exact (h𝓑.surrounds_of_subset hxx (marks_subset h𝓑 hA) hxA (hxS A hA)).2 C hC
  · exact hxD D hD hDA
      ((h𝓑.surrounds_of_subset hC (marks_subset h𝓑 hD) hCD (hxS D hD)).2 x hxx)

/-- A component that contains no mark belongs to the cell of a mark. -/
theorem exists_mem_cell (hK : (boundary 𝓑 f n S).encard ≤ K) (hl : l ∈ properComponents 𝓑)
    (hlS : ∀ D ∈ marks 𝓑 f n S, D ∉ l) : ∃ A ∈ marks 𝓑 f n S, l ∈ cell 𝓑 f n S A := by
  obtain ⟨-, x, hx, rfl⟩ := hl
  obtain ⟨A, hA, hmin⟩ := ((Set.finite_of_encard_le_coe (encard_marks_le hK)).subset
    (Set.sep_subset _ fun D => x ⊆ D)).exists_minimal ⟨_, Set.mem_insert _ _, Set.subset_univ x⟩
  exact ⟨A, hA.1, component_mem_cell h𝓑 hA.1 hx hlS hA.2 fun D hD hDA hxD =>
    hDA.2 (hmin ⟨hD, hxD⟩ hDA.1)⟩

/-- At most `K + 1` components contain a mark. -/
theorem encard_marked_le (hK : (boundary 𝓑 f n S).encard ≤ K) :
    {l ∈ properComponents 𝓑 | ∃ D ∈ marks 𝓑 f n S, D ∈ l}.encard ≤ (K + 1 : ℕ) := by
  refine (Set.encard_le_encard ?_).trans
    ((Set.encard_image_le (component 𝓑) _).trans (encard_marks_le hK))
  rintro _ ⟨⟨-, B, -, rfl⟩, D, hD, hDB⟩
  exact ⟨D, hD, h𝓑.component_eq_of_mem hDB⟩

/-- A mark surrounds a component in the cell of `A` if and only if it contains `A`. -/
theorem surrounds_iff_of_mem_cell (hA : A ∈ marks 𝓑 f n S) (hl : l ∈ cell 𝓑 f n S A)
    (hD : D ∈ marks 𝓑 f n S) : Surrounds D l ↔ A ⊆ D := by
  obtain ⟨⟨-, x, hx, rfl⟩, hlS, hlA⟩ := hl
  have hxx := h𝓑.mem_component_self hx
  refine ⟨fun h => ?_, fun h => ⟨hlS D hD, fun C hC => (hlA C hC).1.trans h⟩⟩
  by_contra hAD
  obtain ⟨y, hy⟩ := h𝓑.nonempty x hx
  have hDA := (h𝓑.subset_or_subset (marks_subset h𝓑 hA) (marks_subset h𝓑 hD) ((hlA x hxx).1 hy)
    (h.2 x hxx hy)).resolve_left hAD
  exact (hlA x hxx).2 D hD ⟨hDA, hAD⟩ (h.2 x hxx)

variable (hrep : HasLevelReps 𝓑 f n) {𝒜 : LimitPoints 𝓑}

include hrep

omit h𝓑 in
/-- If a component contains no mark of `S`, then the matching for `S` is full. -/
theorem isFull_matching_of_forall_notMem (hS : S.card ≤ 2 ^ q) (hl : l ∈ properComponents 𝓑)
    (hlS : ∀ D ∈ marks 𝓑 f n S, D ∉ l) : 𝒜.IsFull f l (𝒜.matching f S l) :=
  (LimitPoints.isFull_matching_iff hrep hl hS).2 fun B hB => hlS B (Set.mem_insert_of_mem _ hB)

/-- The number of traces is constant on a cell. -/
theorem numTraces_eq_of_mem_cell (hS : S.card ≤ 2 ^ q) (hA : A ∈ marks 𝓑 f n S)
    (hl : l ∈ cell 𝓑 f n S A) (hl' : l' ∈ cell 𝓑 f n S A) :
    𝒜.numTraces f S l = 𝒜.numTraces f S l' := by
  obtain ⟨π, hπ⟩ := hrep.exists_perm_traceOn_limList hS (𝒰 := 𝒜.outer l) (𝒱 := 𝒜.outer l')
    fun B hB => by
      have hB' : B ∈ marks 𝓑 f n S := Set.mem_insert_of_mem _ hB
      rw [𝒜.isOuter l hl.1 B (boundary_subset hB), 𝒜.isOuter l' hl'.1 B (boundary_subset hB),
        surrounds_iff_of_mem_cell h𝓑 hA hl hB', surrounds_iff_of_mem_cell h𝓑 hA hl' hB']
  have h : traceOn S ∘ limList f (𝒜.outer l) = (traceOn S ∘ limList f (𝒜.outer l')) ∘ π :=
    funext hπ
  rw [LimitPoints.numTraces, LimitPoints.numTraces, LimitPoints.outSet, LimitPoints.outSet,
    ← Set.range_comp, ← Set.range_comp, h, π.surjective.range_comp]

end Cells

namespace IsSymmetry

variable {σ : X ≃ X} {τ : I ≃ I} (h : IsSymmetry 𝓑 f σ τ) {n : ℕ} {S : Finset I}
  {l : Set (Set X)} {A : Set X}

include h

theorem image_mem_marks_iff : σ '' A ∈ marks 𝓑 f n (S.map τ.toEmbedding) ↔ A ∈ marks 𝓑 f n S := by
  rw [marks, marks, Set.mem_insert_iff, Set.mem_insert_iff, h.image_mem_boundary_iff,
    ← Set.image_univ_of_surjective σ.surjective, σ.injective.image_injective.eq_iff,
    Set.image_univ_of_surjective σ.surjective]

theorem forall_mem_marks_iff {P : Set X → Prop} :
    (∀ D ∈ marks 𝓑 f n (S.map τ.toEmbedding), P D) ↔ ∀ D ∈ marks 𝓑 f n S, P (σ '' D) :=
  ⟨fun hP D hD => hP _ (h.image_mem_marks_iff.2 hD), fun hP D hD => by
    obtain ⟨D, rfl⟩ := σ.setCongr.surjective D
    exact hP D (h.image_mem_marks_iff.1 hD)⟩

/-- The cells are preserved by the symmetries. -/
theorem image_mem_cell_iff : (σ '' ·) '' l ∈ cell 𝓑 f n (S.map τ.toEmbedding) (σ '' A) ↔
    l ∈ cell 𝓑 f n S A := by
  refine and_congr h.image_mem_properComponents_iff (and_congr ?_ ?_)
  · rw [h.forall_mem_marks_iff]
    simp only [σ.injective.image_injective.mem_set_image]
  · rw [Set.forall_mem_image]
    refine forall₂_congr fun C _ => and_congr (Set.image_subset_image_iff σ.injective) ?_
    rw [h.forall_mem_marks_iff]
    simp only [Set.image_subset_image_iff σ.injective, ssubset_iff_subset_not_subset]

end IsSymmetry

/-! ### The downward induction -/

/-- The family `Y` consists of full sets of triples and is preserved by all symmetries, and for
every nonempty set `S` with at most `2 ^ d` elements there are at most `M` components `l` with more
than `d` traces on `S` such that `Y l` is not contained in the matching for `S`. -/
structure IsGoodFamily (𝒜 : LimitPoints 𝓑) (f : X → Fin q → Set I) (d M : ℕ)
    (Y : Set (Set X) → Set (X × Set I × Set I)) : Prop where
  isFull : ∀ l ∈ properComponents 𝓑, 𝒜.IsFull f l (Y l)
  encard_le : ∀ S : Finset I, S.Nonempty → S.card ≤ 2 ^ d → {l ∈ properComponents 𝓑 |
    d < 𝒜.numTraces f S l ∧ ¬ Y l ⊆ 𝒜.matching f S l}.encard ≤ M
  image_eq : ∀ (σ : X ≃ X) (τ : I ≃ I), IsSymmetry 𝓑 f σ τ → ∀ l ∈ properComponents 𝓑,
    Y ((σ '' ·) '' l) = tripleEquiv σ τ '' Y l

/-- The set `S` is nonempty and has at most `2 ^ d` elements, `A` is a mark of `S`, and all
components in the cell of `A` have more than `d` traces on `S`. -/
structure IsCellIndex (𝒜 : LimitPoints 𝓑) (f : X → Fin q → Set I) (n d : ℕ) (S : Finset I)
    (A : Set X) : Prop where
  nonempty : S.Nonempty
  card_le : S.card ≤ 2 ^ d
  mem_marks : A ∈ marks 𝓑 f n S
  lt_numTraces : ∀ l ∈ cell 𝓑 f n S A, d < 𝒜.numTraces f S l

open scoped Classical in
/-- The label of the component `l` for the set `S`. It is `none` if `Y l` is contained in the
matching for `S`; otherwise it is the matching. -/
noncomputable def cellLabel (𝒜 : LimitPoints 𝓑) (f : X → Fin q → Set I)
    (Y : Set (Set X) → Set (X × Set I × Set I)) (S : Finset I) (l : Set (Set X)) :
    Option (Set (X × Set I × Set I)) :=
  if Y l ⊆ 𝒜.matching f S l then none else some (𝒜.matching f S l)

theorem getD_cellLabel_subset (𝒜 : LimitPoints 𝓑) (Y : Set (Set X) → Set (X × Set I × Set I))
    (S : Finset I) (l : Set (Set X)) :
    (cellLabel 𝒜 f Y S l).getD (Y l) ⊆ 𝒜.matching f S l := by
  by_cases h : Y l ⊆ 𝒜.matching f S l <;> simp [cellLabel, h]

namespace IsSymmetry

variable {σ : X ≃ X} {τ : I ≃ I} (h : IsSymmetry 𝓑 f σ τ)

/-- The permutation of the family of balls that belongs to a symmetry. -/
def ballIso : ↥𝓑 ≃o ↥𝓑 where
  toEquiv := σ.setCongr.subtypeEquiv fun B => (h.image_mem_iff B).symm
  map_rel_iff' := Set.image_subset_image_iff σ.injective

include h

theorem isCellIndex_iff {n : ℕ} (hrep : HasLevelReps 𝓑 f n) {𝒜 : LimitPoints 𝓑} {d : ℕ}
    {S : Finset I} {A : Set X} : IsCellIndex 𝒜 f n d (S.map τ.toEmbedding) (σ '' A) ↔
      IsCellIndex 𝒜 f n d S A := by
  have h₁ : (∀ l ∈ cell 𝓑 f n (S.map τ.toEmbedding) (σ '' A),
      d < 𝒜.numTraces f (S.map τ.toEmbedding) l) ↔
        ∀ l ∈ cell 𝓑 f n S A, d < 𝒜.numTraces f S l := by
    refine ⟨fun hl l hlA => ?_, fun hl l hlA => ?_⟩
    · rw [← h.numTraces_image hrep 𝒜 S hlA.1]
      exact hl _ (h.image_mem_cell_iff.2 hlA)
    · obtain ⟨l, rfl⟩ := σ.setCongr.setCongr.surjective l
      have hlA' := h.image_mem_cell_iff.1 hlA
      exact (hl l hlA').trans_eq (h.numTraces_image hrep 𝒜 S hlA'.1).symm
  refine ⟨fun hS => ⟨?_, ?_, ?_, h₁.1 hS.4⟩, fun hS => ⟨?_, ?_, ?_, h₁.2 hS.4⟩⟩
  · exact Finset.map_nonempty.1 hS.1
  · simpa using hS.2
  · exact h.image_mem_marks_iff.1 hS.3
  · exact Finset.map_nonempty.2 hS.1
  · simpa using hS.2
  · exact h.image_mem_marks_iff.2 hS.3

/-- The labels are preserved by the symmetries. -/
theorem cellLabel_image {n : ℕ} (hrep : HasLevelReps 𝓑 f n) {𝒜 : LimitPoints 𝓑}
    {Y : Set (Set X) → Set (X × Set I × Set I)} {l : Set (Set X)} (hl : l ∈ properComponents 𝓑)
    (hY : Y ((σ '' ·) '' l) = tripleEquiv σ τ '' Y l) (S : Finset I) :
    cellLabel 𝒜 f Y (S.map τ.toEmbedding) ((σ '' ·) '' l) =
      (cellLabel 𝒜 f Y S l).map (tripleEquiv σ τ '' ·) := by
  classical
  simp only [cellLabel, hY, h.matching_image hrep 𝒜 S hl,
    Set.image_subset_image_iff (tripleEquiv σ τ).injective]
  split_ifs <;> rfl

end IsSymmetry

namespace IsGoodFamily

variable (h𝓑 : IsBallFamily 𝓑) {n K : ℕ} (hrep : HasLevelReps 𝓑 f n)
  (hK : ∀ S : Finset I, S.card ≤ 2 ^ q → (boundary 𝓑 f n S).encard ≤ K) {𝒜 : LimitPoints 𝓑}
  {d M : ℕ} (hd : d < q) {Y : Set (Set X) → Set (X × Set I × Set I)}
  (hY : IsGoodFamily 𝒜 f (d + 1) M Y)

include h𝓑 hrep hK hd hY

/-- The labels for two sets are the same, with a bounded number of exceptions. -/
theorem encard_cellLabel_ne_le {S S' : Finset I} {A A' : Set X}
    (hS : IsCellIndex 𝒜 f n d S A) (hS' : IsCellIndex 𝒜 f n d S' A') :
    {l | l ∈ cell 𝓑 f n S A ∧ l ∈ cell 𝓑 f n S' A' ∧
      cellLabel 𝒜 f Y S l ≠ cellLabel 𝒜 f Y S' l}.encard ≤ (K + 1 + M : ℕ) := by
  classical
  have h₁ : (S ∪ S').card ≤ 2 ^ (d + 1) := by
    have := Finset.card_union_le S S'
    have := hS.card_le
    have := hS'.card_le
    rw [pow_succ]
    omega
  have h₂ : (S ∪ S').card ≤ 2 ^ q := h₁.trans (Nat.pow_le_pow_right two_pos hd)
  rw [Nat.cast_add]
  refine (Set.encard_le_encard ?_).trans ((Set.encard_union_le _ _).trans (add_le_add
    (encard_marked_le h𝓑 (hK _ h₂)) (hY.encard_le (S ∪ S') hS.nonempty.inl h₁)))
  rintro l ⟨hl, hl', hne⟩
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  have hfull : 𝒜.IsFull f l (𝒜.matching f (S ∪ S') l) :=
    isFull_matching_of_forall_notMem hrep h₂ hl.1 fun D hD hDl => hcon.1 ⟨hl.1, D, hD, hDl⟩
  apply hne
  by_cases hν : d + 1 < 𝒜.numTraces f (S ∪ S') l
  · have hYl : Y l ⊆ 𝒜.matching f (S ∪ S') l := by
      by_contra hYl
      exact hcon.2 ⟨hl.1, hν, hYl⟩
    simp only [cellLabel, hYl.trans (LimitPoints.matching_anti Finset.subset_union_left),
      hYl.trans (LimitPoints.matching_anti Finset.subset_union_right), ite_true]
  · have h₃ := LimitPoints.matching_eq_of_numTraces_le Finset.subset_union_left
      ((not_lt.1 hν).trans (hS.lt_numTraces l hl)) hfull
    have h₄ := LimitPoints.matching_eq_of_numTraces_le Finset.subset_union_right
      ((not_lt.1 hν).trans (hS'.lt_numTraces l hl')) hfull
    simp only [cellLabel, h₃, h₄]

/-- A choice of labels for a set `V` of components that is preserved by all symmetries. It agrees
with the labels for every set `S`, with a bounded number of exceptions. -/
theorem exists_label :
    ∃ (V : Set (Set (Set X))) (w : Set (Set X) → Option (Set (X × Set I × Set I))),
      (∀ S A, IsCellIndex 𝒜 f n d S A →
        {l ∈ cell 𝓑 f n S A | ¬ (l ∈ V ∧ w l = cellLabel 𝒜 f Y S l)}.encard ≤
          choiceBound (K + 1) (K + 1 + M)) ∧
      (∀ l ∈ V, ∃ S A, IsCellIndex 𝒜 f n d S A ∧ l ∈ cell 𝓑 f n S A ∧
        w l = cellLabel 𝒜 f Y S l) ∧
      ∀ (σ : X ≃ X) (τ : I ≃ I), IsSymmetry 𝓑 f σ τ → ∀ l, ((σ '' ·) '' l ∈ V ↔ l ∈ V) ∧
        (l ∈ V → w ((σ '' ·) '' l) = (w l).map (tripleEquiv σ τ '' ·)) := by
  let J := {s : Finset I × ↥𝓑 // IsCellIndex 𝒜 f n d s.1 s.2}
  let comp : ↥𝓑 → Set (Set X) := fun B => component 𝓑 (B : Set X)
  let A : J → ↥𝓑 := fun s => s.1.2
  have hmarks (s : J) : (marks 𝓑 f n s.1.1).encard ≤ (K + 1 : ℕ) := encard_marks_le
    (hK s.1.1 (s.2.card_le.trans (Nat.pow_le_pow_right two_pos hd.le)))
  -- the holes are the marks that are properly contained in `A s`
  have hfin (s : J) : {D : ↥𝓑 | (D : Set X) ∈ marks 𝓑 f n s.1.1 ∧ D < A s}.encard ≤
      (K + 1 : ℕ) := by
    refine le_trans ?_ (hmarks s)
    rw [← Subtype.val_injective.encard_image]
    refine Set.encard_le_encard ?_
    rintro _ ⟨D, hD, rfl⟩
    exact hD.1
  let H : J → Finset ↥𝓑 := fun s => (Set.finite_of_encard_le_coe (hfin s)).toFinset
  have hmemH (s : J) (D : ↥𝓑) : D ∈ H s ↔ (D : Set X) ∈ marks 𝓑 f n s.1.1 ∧ D < A s :=
    Set.Finite.mem_toFinset _
  have hregion (s : J) (x : ↥𝓑) : x ∈ region (A s) (H s) ↔
      (x : Set X) ⊆ A s ∧ ∀ D ∈ marks 𝓑 f n s.1.1, D ⊂ A s → ¬ (x : Set X) ⊆ D := by
    refine and_congr Iff.rfl ⟨fun h D hD hDA => ?_, fun h D hD => ?_⟩
    · exact h ⟨D, marks_subset h𝓑 hD⟩ ((hmemH s _).2 ⟨hD, hDA⟩)
    · exact h D ((hmemH s D).1 hD).1 ((hmemH s D).1 hD).2
  have htree : ∀ x y z : ↥𝓑, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y := by
    intro x y z hxy hxz
    obtain ⟨p, hp⟩ := h𝓑.nonempty x x.2
    exact h𝓑.subset_or_subset y.2 z.2 (hxy hp) (hxz hp)
  have hU (s : J) : cell 𝓑 f n s.1.1 s.1.2 ⊆ Set.range comp := by
    intro l hl
    obtain ⟨-, B, hB, rfl⟩ := hl.1
    exact ⟨⟨B, hB⟩, rfl⟩
  -- the components that meet a region, but do not belong to the cell, contain a mark
  have hbad (s : J) : (comp '' region (A s) (H s) \ cell 𝓑 f n s.1.1 s.1.2).encard ≤
      (K + 1 : ℕ) := by
    refine (Set.encard_le_encard ?_).trans
      ((Set.encard_image_le (component 𝓑) _).trans (hmarks s))
    rintro _ ⟨⟨x, hx, rfl⟩, hxU⟩
    by_contra hcon
    exact hxU (component_mem_cell h𝓑 s.2.mem_marks x.2
      (fun D hD hDx => hcon ⟨D, hD, h𝓑.component_eq_of_mem hDx⟩) ((hregion s x).1 hx).1
      ((hregion s x).1 hx).2)
  obtain ⟨V, w, hVw, hwV, hsymm⟩ := exists_invariant_choice htree comp A H
    (fun s : J => cell 𝓑 f n s.1.1 s.1.2) (fun s => cellLabel 𝒜 f Y s.1.1)
    (fun s => Nat.cast_le.1 ((Set.Finite.encard_eq_coe_toFinset_card _).symm.trans_le (hfin s)))
    (fun s D hD => ((hmemH s D).1 hD).2) hU
    (fun s x hx => (hregion s x).2 (hx.2.2 x (h𝓑.mem_component_self x.2))) hbad
    (fun s t => hY.encard_cellLabel_ne_le h𝓑 hrep hK hd s.2 t.2)
  refine ⟨V, w, fun S A hS => hVw ⟨(S, ⟨A, marks_subset h𝓑 hS.mem_marks⟩), hS⟩,
    fun l hl => ?_, fun σ τ h l => ?_⟩
  · obtain ⟨s, hs⟩ := hwV l hl
    exact ⟨_, _, s.2, hs⟩
  · let eJ : J ≃ J := (τ.finsetCongr.prodCongr h.ballIso.toEquiv).subtypeEquiv fun s =>
      (h.isCellIndex_iff hrep).symm
    refine hsymm h.ballIso σ.setCongr.setCongr eJ (tripleEquiv σ τ).setCongr.optionCongr ?_ ?_ ?_
      ?_ ?_ l
    · exact fun x => component_image h.image_mem_iff x
    · exact fun s => rfl
    · intro s x
      rw [hregion, hregion]
      refine and_congr (Set.image_subset_image_iff σ.injective) ?_
      refine h.forall_mem_marks_iff.trans (forall₂_congr fun D _ => ?_)
      exact imp_congr (and_congr (Set.image_subset_image_iff σ.injective)
        (not_congr (Set.image_subset_image_iff σ.injective)))
          (not_congr (Set.image_subset_image_iff σ.injective))
    · exact fun s l => h.image_mem_cell_iff
    · exact fun s l hl => h.cellLabel_image hrep hl.1 (hY.image_eq σ τ h l hl.1) s.1.1

/-- One step of the downward induction. -/
theorem exists_of_succ : ∃ Y', IsGoodFamily 𝒜 f d
    ((K + 1) + (K + 1) * choiceBound (K + 1) (K + 1 + M)) Y' := by
  classical
  obtain ⟨V, w, hVw, hwV, hsymm⟩ := hY.exists_label h𝓑 hrep hK hd
  have hq {S : Finset I} (hS : S.card ≤ 2 ^ d) : S.card ≤ 2 ^ q :=
    hS.trans (Nat.pow_le_pow_right two_pos hd.le)
  let Y' : Set (Set X) → Set (X × Set I × Set I) := fun l =>
    if l ∈ V then (w l).getD (Y l) else Y l
  have hY' {S : Finset I} {l : Set (Set X)} (h : l ∈ V ∧ w l = cellLabel 𝒜 f Y S l) :
      Y' l = (cellLabel 𝒜 f Y S l).getD (Y l) := by
    simp only [Y', h.1, h.2, ite_true]
  refine ⟨Y', fun l hl => ?_, fun S hS hSd => ?_, fun σ τ h l hl => ?_⟩
  · by_cases hlV : l ∈ V
    · obtain ⟨S, A, hS, hlA, hwl⟩ := hwV l hlV
      rw [hY' ⟨hlV, hwl⟩]
      by_cases hYl : Y l ⊆ 𝒜.matching f S l
      · simpa [cellLabel, hYl] using hY.isFull l hl
      · simpa [cellLabel, hYl] using
          isFull_matching_of_forall_notMem hrep (hq hS.card_le) hl hlA.2.1
    · simpa [Y', hlV] using hY.isFull l hl
  · -- the exceptional components in the cell of a mark
    have h₁ : ∀ A ∈ marks 𝓑 f n S, {l ∈ cell 𝓑 f n S A | d < 𝒜.numTraces f S l ∧
        ¬ Y' l ⊆ 𝒜.matching f S l}.encard ≤ (choiceBound (K + 1) (K + 1 + M) : ℕ) := by
      intro A hA
      rcases Set.eq_empty_or_nonempty {l ∈ cell 𝓑 f n S A | d < 𝒜.numTraces f S l ∧
        ¬ Y' l ⊆ 𝒜.matching f S l} with h₀ | ⟨l₀, hl₀, hνl₀, -⟩
      · rw [h₀]
        simp
      · have hSA : IsCellIndex 𝒜 f n d S A := ⟨hS, hSd, hA, fun l hl =>
          hνl₀.trans_eq (numTraces_eq_of_mem_cell h𝓑 hrep (hq hSd) hA hl₀ hl)⟩
        refine (Set.encard_le_encard ?_).trans (hVw S A hSA)
        rintro l ⟨hl, -, hYl⟩
        exact ⟨hl, fun h => hYl ((hY' h).trans_subset (getD_cellLabel_subset 𝒜 Y S l))⟩
    refine (Set.encard_le_encard (t := {l ∈ properComponents 𝓑 | ∃ D ∈ marks 𝓑 f n S, D ∈ l} ∪
      ⋃ A ∈ marks 𝓑 f n S, {l ∈ cell 𝓑 f n S A | d < 𝒜.numTraces f S l ∧
        ¬ Y' l ⊆ 𝒜.matching f S l}) ?_).trans ((Set.encard_union_le _ _).trans ?_)
    · rintro l ⟨hl, hν, hYl⟩
      by_cases hlS : ∃ D ∈ marks 𝓑 f n S, D ∈ l
      · exact Or.inl ⟨hl, hlS⟩
      · obtain ⟨A, hA, hlA⟩ := exists_mem_cell h𝓑 (hK S (hq hSd)) hl
          fun D hD hDl => hlS ⟨D, hD, hDl⟩
        exact Or.inr (Set.mem_biUnion hA ⟨hlA, hν, hYl⟩)
    · rw [Nat.cast_add, Nat.cast_mul]
      exact add_le_add (encard_marked_le h𝓑 (hK S (hq hSd)))
        (Set.encard_biUnion_le_mul (encard_marks_le (hK S (hq hSd))) h₁)
  · simp only [Y', (hsymm σ τ h l).1, hY.image_eq σ τ h l hl]
    split_ifs with hlV
    · rw [(hsymm σ τ h l).2 hlV]
      cases w l <;> rfl
    · rfl

end IsGoodFamily

/-- The result of the downward induction. -/
theorem exists_isGoodFamily (h𝓑 : IsBallFamily 𝓑) {n K : ℕ} (hrep : HasLevelReps 𝓑 f n)
    (hK : ∀ S : Finset I, S.card ≤ 2 ^ q → (boundary 𝓑 f n S).encard ≤ K) (𝒜 : LimitPoints 𝓑)
    {d : ℕ} (hd : d ≤ q) : ∃ M Y, IsGoodFamily 𝒜 f d M Y := by
  induction hd using Nat.decreasingInduction with
  | of_succ d hd ih =>
    obtain ⟨M, Y, hY⟩ := ih
    exact ⟨_, hY.exists_of_succ h𝓑 hrep hK hd⟩
  | self =>
    -- there are at most `q` traces, so every full family is good
    refine ⟨0, fun _ => Set.univ, fun l _ x _ => ⟨1, fun _ => trivial⟩, fun S _ _ => ?_,
      fun σ τ _ l _ => ?_⟩
    · refine (Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem ?_)).trans_le (by simp)
      rintro l ⟨-, hν, -⟩
      exact hν.not_ge LimitPoints.numTraces_le
    · exact (Set.image_univ_of_surjective (tripleEquiv σ τ).surjective).symm

/-! ### The main theorem -/

theorem component_subset {B : Set X} : component 𝓑 B ⊆ 𝓑 := by
  rintro C ⟨D, -, hD⟩
  exact hD.left_mem

/-- **The balls at which a finite cover changes.** For every `u` let `f u` be a list of `q` subsets
of `I`. Suppose that, for all sets `S` with at most `2 ^ q` elements, the sets `level f S α k` have
representations with at most `n` balls, and that there are at most `K` balls in `boundary 𝓑 f n S`.
Then there are countable sets `C i` of balls, for `i ∈ I`, such that every ball in the boundary for
a set `S` belongs to `C i` for a single element `i` of `S`. The sets `C i` can be chosen such that
they are preserved by all symmetries. -/
theorem exists_countable_boundary_subset (h𝓑 : IsBallFamily 𝓑) {n K : ℕ}
    (hrep : ∀ S : Finset I, S.card ≤ 2 ^ q → ∀ α ⊆ S, α.Nonempty → ∀ k < q,
      ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧ oddSet R = level f S α k ∧ R.card ≤ n)
    (hK : ∀ S : Finset I, S.card ≤ 2 ^ q → (boundary 𝓑 f n S).encard ≤ K) :
    ∃ C : I → Set (Set X), (∀ i, C i ⊆ 𝓑) ∧ (∀ i, (C i).Countable) ∧
      (∀ S : Finset I, S.card ≤ 2 ^ q → boundary 𝓑 f n S ⊆ ⋃ i ∈ S, C i) ∧
      ∀ (σ : X ≃ X) (τ : I ≃ I), (∀ B, σ '' B ∈ 𝓑 ↔ B ∈ 𝓑) →
        (∀ u, ∃ π : Equiv.Perm (Fin q), ∀ j, f (σ u) j = τ '' f u (π j)) →
        ∀ i, C (τ i) = (σ '' ·) '' C i := by
  classical
  rcases q.eq_zero_or_pos with rfl | hq
  · refine ⟨fun _ => ∅, by simp, by simp, ?_, by simp⟩
    rintro S - B ⟨α, -, -, k, hk, -⟩
    exact absurd hk (Nat.not_lt_zero k)
  obtain ⟨𝒜⟩ := h𝓑.nonempty_limitPoints
  obtain ⟨M, Y, hY⟩ := exists_isGoodFamily h𝓑 hrep hK 𝒜 (Nat.zero_le q)
  -- the exceptional components for a set with one element
  let Λ : I → Set (Set (Set X)) := fun i =>
    {l ∈ properComponents 𝓑 | ¬ Y l ⊆ 𝒜.matching f {i} l}
  have hΛ (i : I) : (Λ i).Finite := by
    refine (Set.finite_of_encard_le_coe (hY.encard_le {i} (Finset.singleton_nonempty i)
      (by simp))).subset fun l hl => ⟨hl.1, ?_, hl.2⟩
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    exact (Set.ncard_pos (LimitPoints.finite_outSet.image _)).2 ((Set.range_nonempty _).image _)
  let C : I → Set (Set X) := fun i => component 𝓑 Set.univ ∪ ⋃₀ Λ i
  have hC {σ : X ≃ X} {τ : I ≃ I} (h : IsSymmetry 𝓑 f σ τ) (i : I) {B : Set X} (hB : B ∈ C i) :
      σ '' B ∈ C (τ i) := by
    rcases hB with hB | ⟨l, hl, hBl⟩
    · left
      rw [← Set.image_univ_of_surjective σ.surjective, component_image h.image_mem_iff]
      exact Set.mem_image_of_mem _ hB
    · refine Or.inr ⟨(σ '' ·) '' l, ⟨h.image_mem_properComponents hl.1, fun hsub => hl.2 ?_⟩,
        Set.mem_image_of_mem _ hBl⟩
      have h₁ : ({τ i} : Finset I) = ({i} : Finset I).map τ.toEmbedding := by simp
      rwa [hY.image_eq σ τ h l hl.1, h₁, h.matching_image hrep 𝒜 _ hl.1,
        Set.image_subset_image_iff (tripleEquiv σ τ).injective] at hsub
  refine ⟨C, fun i => ?_, fun i => ?_, fun S hS B hB => ?_, fun σ τ hσ hσf i => ?_⟩
  · refine Set.union_subset component_subset (Set.sUnion_subset ?_)
    rintro _ ⟨⟨-, B, -, rfl⟩, -⟩
    exact component_subset
  · refine (h𝓑.countable_component _).union ((hΛ i).countable.sUnion ?_)
    rintro _ ⟨⟨-, B, -, rfl⟩, -⟩
    exact h𝓑.countable_component B
  · have hB𝓑 := boundary_subset hB
    have hBB := h𝓑.mem_component_self hB𝓑
    obtain ⟨i₀, hi₀⟩ : S.Nonempty := by
      obtain ⟨α, hα, hα', -⟩ := hB
      exact hα'.mono hα
    by_cases huniv : Set.univ ∈ component 𝓑 B
    · refine Set.mem_biUnion hi₀ (Or.inl ?_)
      rwa [h𝓑.component_eq_of_mem huniv]
    · have hl : component 𝓑 B ∈ properComponents 𝓑 := ⟨huniv, B, hB𝓑, rfl⟩
      by_contra hcon
      have h₁ : ∀ i ∈ S, Y (component 𝓑 B) ⊆ 𝒜.matching f {i} (component 𝓑 B) := by
        intro i hi
        by_contra hYi
        exact hcon (Set.mem_biUnion hi (Or.inr ⟨_, ⟨hl, hYi⟩, hBB⟩))
      have h₂ : Y (component 𝓑 B) ⊆ 𝒜.matching f S (component 𝓑 B) := fun p hp =>
        ⟨(h₁ i₀ hi₀ hp).1, (h₁ i₀ hi₀ hp).2.1, (h₁ i₀ hi₀ hp).2.2.1, traceOn_eq_traceOn_iff.2
          fun i hi => traceOn_eq_traceOn_iff.1 (h₁ i hi hp).2.2.2 i (Finset.mem_singleton_self i)⟩
      exact (LimitPoints.isFull_matching_iff hrep hl hS).1 ((hY.isFull _ hl).mono h₂) B hB hBB
  · have h : IsSymmetry 𝓑 f σ τ := ⟨hσ, hσf⟩
    refine Set.Subset.antisymm (fun B hB => ⟨σ.symm '' B, ?_, σ.image_symm_image B⟩) ?_
    · simpa using hC h.symm (τ i) hB
    · rintro _ ⟨B, hB, rfl⟩
      exact hC h i hB

end P0052
