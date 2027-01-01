module

public import Formalized.P0052.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Basic
import Formalized.P0052.Balls
import Formalized.P0052.Reconstruct
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# P0052: limit lists at a component

For every point `u` of `X` let `f u` be a list of `q` subsets of a set `I`. The lists have a limit
along every ultrafilter `𝒰` on `X` (`P0052.limList`): an element `i` belongs to the `j`-th entry of
the limit if it belongs to the `j`-th entry of `f u` for almost all `u`.

Suppose that the sets `level f S α k` are represented by at most `n` balls, for all sets `S` with at
most `2 ^ q` elements (`P0052.HasLevelReps`). Then the limit is determined, up to the order of the
entries, by the balls that belong to the ultrafilter (`P0052.HasLevelReps.exists_perm_limList`). Its
traces on such a set `S` are determined by the balls of the boundary for `S` that belong to the
ultrafilter (`P0052.HasLevelReps.exists_perm_traceOn_limList`).

For every component `l` that does not contain the whole set we choose an ultrafilter that stands for
a point just outside of `l`, and for every point `x` of `l` an ultrafilter that stands for a generic
point of `l` near `x` (`P0052.LimitPoints`). The limits along them are the outer limit list and the
inner limit lists of `l`. The *matching* for a finite set `S` (`P0052.LimitPoints.matching`) is the
set of all triples `(x, ρ, ρ')` such that the entry `ρ` of the outer limit list and the entry `ρ'`
of the inner limit list near `x` have the same trace on `S`.

* `P0052.LimitPoints.isFull_matching_iff`: the matching for `S` contains a bijection between the
  two lists for every point `x` of `l` if and only if no ball of the boundary for `S` belongs to
  `l`.
* `P0052.LimitPoints.matching_eq_of_numTraces_le`: suppose that the matching for `S'` contains such
  bijections, and that a subset `S` of `S'` shows as many different traces as `S'`. Then the
  matchings for `S` and `S'` are the same.
* `P0052.IsSymmetry`: a pair of permutations of `X` and `I` that preserves the balls and, up to the
  order of the entries, the lists. The chosen ultrafilters need not be preserved by the symmetries,
  but the matchings are preserved (`P0052.IsSymmetry.matching_image`).
-/

@[expose] public section

namespace P0052

variable {X I : Type*} {𝓑 : Set (Set X)} {q : ℕ} {f : X → Fin q → Set I}

/-! ### Traces of the entries of a list -/

open scoped Classical in
/-- The trace of the set `ρ` on the finite set `S`. -/
noncomputable def traceOn (S : Finset I) (ρ : Set I) : Finset I := S.filter (· ∈ ρ)

theorem mem_traceOn {S : Finset I} {ρ : Set I} {i : I} : i ∈ traceOn S ρ ↔ i ∈ S ∧ i ∈ ρ := by
  simp [traceOn]

theorem traceOn_subset (S : Finset I) (ρ : Set I) : traceOn S ρ ⊆ S := fun _ hi =>
  (mem_traceOn.1 hi).1

theorem traceOn_eq_iff {S α : Finset I} (hα : α ⊆ S) {ρ : Set I} :
    traceOn S ρ = α ↔ ∀ i ∈ S, i ∈ ρ ↔ i ∈ α := by
  simp only [Finset.ext_iff, mem_traceOn]
  exact ⟨fun h i hi => by simpa [hi] using h i, fun h i =>
    ⟨fun hi => (h i hi.1).1 hi.2, fun hi => ⟨hα hi, (h i (hα hi)).2 hi⟩⟩⟩

/-- Two sets have the same trace on `S` if and only if they contain the same elements of `S`. -/
theorem traceOn_eq_traceOn_iff {S : Finset I} {ρ ρ' : Set I} :
    traceOn S ρ = traceOn S ρ' ↔ ∀ i ∈ S, i ∈ ρ ↔ i ∈ ρ' := by
  rw [traceOn_eq_iff (traceOn_subset S ρ')]
  exact forall₂_congr fun i hi => by simp [mem_traceOn, hi]

theorem traceOn_eq_of_subset {S S' : Finset I} (h : S ⊆ S') {ρ ρ' : Set I}
    (hρ : traceOn S' ρ = traceOn S' ρ') : traceOn S ρ = traceOn S ρ' :=
  traceOn_eq_traceOn_iff.2 fun i hi => traceOn_eq_traceOn_iff.1 hρ i (h hi)

open scoped Classical in
/-- The traces on a set `S` are the restrictions of the traces on a larger set. -/
theorem image_traceOn_eq {S S' : Finset I} (h : S ⊆ S') (P : Set (Set I)) :
    traceOn S '' P = (fun α : Finset I => α.filter (· ∈ S)) '' (traceOn S' '' P) := by
  rw [Set.image_image]
  refine Set.image_congr fun ρ _ => ?_
  ext i
  simp only [mem_traceOn, Finset.mem_filter]
  exact ⟨fun hi => ⟨⟨h hi.1, hi.2⟩, hi.1⟩, fun hi => ⟨hi.2, hi.1.2⟩⟩

theorem traceOn_map_image (τ : I ≃ I) (S : Finset I) (ρ : Set I) :
    traceOn (S.map τ.toEmbedding) (τ '' ρ) = (traceOn S ρ).map τ.toEmbedding := by
  ext i
  obtain ⟨i, rfl⟩ := τ.surjective i
  rw [mem_traceOn, τ.injective.mem_set_image, ← τ.coe_toEmbedding, Finset.mem_map',
    Finset.mem_map', mem_traceOn]

open scoped Classical in
theorem traceCount_eq (g : Fin q → Set I) {S α : Finset I} (hα : α ⊆ S) :
    traceCount g S α = (Finset.univ.filter fun j => traceOn S (g j) = α).card := by
  simp only [traceCount, traceOn_eq_iff hα]

theorem traceCount_le (g : Fin q → Set I) (S α : Finset I) : traceCount g S α ≤ q := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- If a permutation of the entries preserves the traces on `S`, then the two lists show every trace
equally often. -/
theorem traceCount_congr {g g' : Fin q → Set I} {S : Finset I} (π : Equiv.Perm (Fin q))
    (h : ∀ j, traceOn S (g j) = traceOn S (g' (π j))) (α : Finset I) :
    traceCount g S α = traceCount g' S α := by
  classical
  refine Finset.card_equiv π fun j => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall₂_congr fun i hi => iff_congr (traceOn_eq_traceOn_iff.1 (h j) i hi) Iff.rfl

/-- The numbers of entries with given traces are preserved by permutations of `I`. -/
theorem traceCount_map (τ : I ≃ I) {g g' : Fin q → Set I} {π : Equiv.Perm (Fin q)}
    (h : ∀ j, g' j = τ '' g (π j)) (S α : Finset I) :
    traceCount g' (S.map τ.toEmbedding) (α.map τ.toEmbedding) = traceCount g S α := by
  classical
  refine Finset.card_equiv π fun j => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, Finset.mem_map_equiv,
    τ.image_eq_preimage_symm, Set.mem_preimage]
  exact τ.symm.forall_congr fun _ => Iff.rfl

/-- If two lists show every nonempty trace on `S` equally often, then they also show the empty trace
equally often, and there is a permutation of the entries that preserves the traces on `S`. -/
theorem exists_perm_traceOn_eq {g g' : Fin q → Set I} {S : Finset I}
    (h : ∀ α ⊆ S, α.Nonempty → traceCount g S α = traceCount g' S α) :
    ∃ π : Equiv.Perm (Fin q), ∀ j, traceOn S (g j) = traceOn S (g' (π j)) := by
  classical
  have hsum (g : Fin q → Set I) : ∑ α ∈ S.powerset, traceCount g S α = q := by
    rw [Finset.sum_congr rfl fun α hα => traceCount_eq g (Finset.mem_powerset.1 hα),
      ← Finset.card_eq_sum_card_fiberwise fun j _ => Finset.mem_powerset.2 (traceOn_subset S (g j))]
    simp
  have h₀ : traceCount g S ∅ = traceCount g' S ∅ := by
    have h₁ := (hsum g).trans (hsum g').symm
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S),
      ← Finset.add_sum_erase (a := ∅) S.powerset (traceCount g' S) (Finset.empty_mem_powerset S),
      Finset.sum_congr rfl fun α hα => h α (Finset.mem_powerset.1 (Finset.mem_of_mem_erase hα))
        (Finset.ne_empty_iff_nonempty.1 (Finset.ne_of_mem_erase hα))] at h₁
    exact Nat.add_right_cancel h₁
  have hcard (α : Finset I) : Fintype.card {j // traceOn S (g j) = α} =
      Fintype.card {j // traceOn S (g' j) = α} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    by_cases hα : α ⊆ S
    · rw [← traceCount_eq g hα, ← traceCount_eq g' hα]
      rcases α.eq_empty_or_nonempty with rfl | hα'
      exacts [h₀, h α hα hα']
    · have h₁ (ρ : Set I) : traceOn S ρ ≠ α := fun h => hα (h ▸ traceOn_subset S ρ)
      simp [h₁]
  refine ⟨Equiv.ofFiberEquiv fun α => Fintype.equivOfCardEq (hcard α), fun j => ?_⟩
  exact (Equiv.ofFiberEquiv_map (f := fun j => traceOn S (g j)) (g := fun j => traceOn S (g' j))
    _ j).symm

/-- If two lists show every nonempty trace on every set with at most `2 * q - 1` elements equally
often, then they are equal up to a permutation of the entries. -/
theorem exists_perm_eq {g g' : Fin q → Set I} (h : ∀ S : Finset I, S.card ≤ 2 * q - 1 →
    ∀ α ⊆ S, α.Nonempty → traceCount g S α = traceCount g' S α) :
    ∃ π : Equiv.Perm (Fin q), ∀ j, g j = g' (π j) := by
  classical
  rcases q.eq_zero_or_pos with rfl | hq
  · exact ⟨1, fun j => j.elim0⟩
  let 𝓩 : Finset (Set I) := Finset.univ.image g ∪ Finset.univ.image g'
  have h𝓩 : 𝓩.card ≤ 2 * q := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ : (Finset.univ.image g).card ≤ q := Finset.card_image_le.trans (by simp)
    have h₂ : (Finset.univ.image g').card ≤ q := Finset.card_image_le.trans (by simp)
    omega
  obtain ⟨S, hS, -, hsep⟩ := exists_separating 𝓩 ⟨g ⟨0, hq⟩, by simp [𝓩]⟩
  obtain ⟨π, hπ⟩ := exists_perm_traceOn_eq (h S (by omega))
  exact ⟨π, fun j => hsep _ (by simp [𝓩]) _ (by simp [𝓩]) (traceOn_eq_traceOn_iff.1 (hπ j))⟩

/-! ### Limits of lists along ultrafilters -/

/-- The limit of the lists `f u` along the ultrafilter `𝒰`. -/
def limList (f : X → Fin q → Set I) (𝒰 : Ultrafilter X) (j : Fin q) : Set I :=
  {i | {u | i ∈ f u j} ∈ 𝒰}

/-- On a finite set `S`, the limit has the same traces as almost all of the lists. -/
theorem eventually_traceOn_eq (f : X → Fin q → Set I) (𝒰 : Ultrafilter X) (S : Finset I) :
    ∀ᶠ u in 𝒰, ∀ j, traceOn S (f u j) = traceOn S (limList f 𝒰 j) := by
  simp only [traceOn_eq_traceOn_iff, Filter.eventually_all, Filter.eventually_all_finset]
  intro j i _
  by_cases hi : i ∈ limList f 𝒰 j
  · filter_upwards [show {u | i ∈ f u j} ∈ 𝒰 from hi] with u hu
    exact iff_of_true hu hi
  · filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 hi] with u hu
    exact iff_of_false hu hi

/-- The set `level f S α k` belongs to the ultrafilter if and only if more than `k` entries of the
limit have the trace `α` on `S`. -/
theorem level_mem_iff {𝒰 : Ultrafilter X} {S α : Finset I} {k : ℕ} :
    level f S α k ∈ 𝒰 ↔ k < traceCount (limList f 𝒰) S α := by
  have h : ∀ᶠ u in 𝒰, (k < traceCount (f u) S α ↔ k < traceCount (limList f 𝒰) S α) := by
    filter_upwards [eventually_traceOn_eq f 𝒰 S] with u hu
    rw [traceCount_congr 1 hu]
  exact (Filter.eventually_congr h).trans Filter.eventually_const

/-- The number of entries of the limit with a given trace is determined by the sets `level f S α k`
that belong to the ultrafilter. -/
theorem traceCount_limList_eq {𝒰 𝒱 : Ultrafilter X} {S α : Finset I}
    (h : ∀ k < q, level f S α k ∈ 𝒰 ↔ level f S α k ∈ 𝒱) :
    traceCount (limList f 𝒰) S α = traceCount (limList f 𝒱) S α := by
  simp only [level_mem_iff] at h
  have h₁ := traceCount_le (limList f 𝒰) S α
  have h₂ := traceCount_le (limList f 𝒱) S α
  by_contra hne
  rcases lt_or_gt_of_ne hne with h₃ | h₃
  · exact lt_irrefl _ ((h _ (h₃.trans_le h₂)).2 h₃)
  · exact lt_irrefl _ ((h _ (h₃.trans_le h₁)).1 h₃)

/-! ### The balls that determine the limits -/

theorem boundary_subset {n : ℕ} {S : Finset I} : boundary 𝓑 f n S ⊆ 𝓑 := by
  rintro B ⟨α, -, -, k, -, R, hR, -, -, -, hB⟩
  exact hR hB

/-- The sets `level f S α k`, for all sets `S` with at most `2 ^ q` elements, are represented by at
most `n` balls. -/
def HasLevelReps (𝓑 : Set (Set X)) (f : X → Fin q → Set I) (n : ℕ) : Prop :=
  ∀ S : Finset I, S.card ≤ 2 ^ q → ∀ α ⊆ S, α.Nonempty → ∀ k < q,
    ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧ oddSet R = level f S α k ∧ R.card ≤ n

theorem two_mul_sub_one_le_two_pow : ∀ q : ℕ, 2 * q - 1 ≤ 2 ^ q
  | 0 => by simp
  | 1 => by simp
  | q + 2 => by
    have h₁ := two_mul_sub_one_le_two_pow (q + 1)
    have h₂ : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    rw [pow_succ] at h₁ ⊢
    rw [pow_succ]
    omega

namespace HasLevelReps

variable {n : ℕ} (hrep : HasLevelReps 𝓑 f n) {𝒰 𝒱 : Ultrafilter X}

include hrep

/-- If two ultrafilters contain the same balls of the boundary for `S`, then the two limits have the
same traces on `S`, up to a permutation of the entries. -/
theorem exists_perm_traceOn_limList {S : Finset I} (hS : S.card ≤ 2 ^ q)
    (h : ∀ B ∈ boundary 𝓑 f n S, B ∈ 𝒰 ↔ B ∈ 𝒱) : ∃ π : Equiv.Perm (Fin q),
      ∀ j, traceOn S (limList f 𝒰 j) = traceOn S (limList f 𝒱 (π j)) := by
  classical
  refine exists_perm_traceOn_eq fun α hα hα' => traceCount_limList_eq fun k hk => ?_
  obtain ⟨R, hR, hRk, hRn⟩ := hrep S hS α hα hα' k hk
  obtain ⟨R', hR', hRR', hred⟩ := exists_isReduced_subset R
  rw [← hRk, ← hRR', oddSet_mem_iff, oddSet_mem_iff, Finset.filter_congr fun B hB => h B ?_]
  exact ⟨α, hα, hα', k, hk, R', (Finset.coe_subset.2 hR').trans hR, hRR'.trans hRk, hred,
    (Finset.card_le_card hR').trans hRn, hB⟩

/-- If two ultrafilters contain the same balls, then the two limits are equal up to a permutation of
the entries. -/
theorem exists_perm_limList (h : ∀ B ∈ 𝓑, B ∈ 𝒰 ↔ B ∈ 𝒱) :
    ∃ π : Equiv.Perm (Fin q), ∀ j, limList f 𝒰 j = limList f 𝒱 (π j) := by
  refine exists_perm_eq fun S hS α _ _ => ?_
  obtain ⟨π, hπ⟩ := hrep.exists_perm_traceOn_limList (hS.trans (two_mul_sub_one_le_two_pow q))
    (𝒰 := 𝒰) (𝒱 := 𝒱) fun B hB => h B (boundary_subset hB)
  exact traceCount_congr π hπ α

end HasLevelReps

/-! ### Limit lists at a component -/

/-- The components that do not contain the whole set. -/
def properComponents (𝓑 : Set (Set X)) : Set (Set (Set X)) :=
  {l | Set.univ ∉ l ∧ ∃ B ∈ 𝓑, component 𝓑 B = l}

/-- A choice of an outer ultrafilter for every component that does not contain the whole set, and of
an inner ultrafilter for every point of such a component. -/
structure LimitPoints (𝓑 : Set (Set X)) where
  /-- The outer ultrafilter of a component. -/
  outer : Set (Set X) → Ultrafilter X
  /-- The inner ultrafilter of a component near a point. -/
  inner : Set (Set X) → X → Ultrafilter X
  isOuter : ∀ l ∈ properComponents 𝓑, IsOuter 𝓑 l (outer l)
  isInner : ∀ l ∈ properComponents 𝓑, ∀ x ∈ ⋃₀ l, IsInner 𝓑 l x (inner l x)

/-- Every family of balls has such a choice of ultrafilters. -/
theorem IsBallFamily.nonempty_limitPoints (h𝓑 : IsBallFamily 𝓑) : Nonempty (LimitPoints 𝓑) := by
  obtain ⟨x₀, -⟩ := h𝓑.nonempty _ h𝓑.univ_mem
  have h₁ (l : Set (Set X)) : ∃ 𝒰, l ∈ properComponents 𝓑 → IsOuter 𝓑 l 𝒰 := by
    by_cases hl : l ∈ properComponents 𝓑
    · obtain ⟨huniv, B, hB, rfl⟩ := hl
      obtain ⟨𝒰, h𝒰⟩ := h𝓑.exists_isOuter hB huniv
      exact ⟨𝒰, fun _ => h𝒰⟩
    · exact ⟨pure x₀, fun h => absurd h hl⟩
  have h₂ (l : Set (Set X)) (x : X) :
      ∃ 𝒰, l ∈ properComponents 𝓑 → x ∈ ⋃₀ l → IsInner 𝓑 l x 𝒰 := by
    by_cases hl : l ∈ properComponents 𝓑 ∧ x ∈ ⋃₀ l
    · obtain ⟨⟨-, B, -, rfl⟩, hx⟩ := hl
      obtain ⟨𝒰, h𝒰⟩ := h𝓑.exists_isInner hx
      exact ⟨𝒰, fun _ _ => h𝒰⟩
    · exact ⟨pure x₀, fun h h' => absurd ⟨h, h'⟩ hl⟩
  choose 𝒰 h𝒰 using h₁
  choose 𝒱 h𝒱 using h₂
  exact ⟨⟨𝒰, 𝒱, h𝒰, fun l hl x hx => h𝒱 l x hl hx⟩⟩

namespace LimitPoints

variable (𝒜 : LimitPoints 𝓑)

/-- The entries of the limit list just outside of the component `l`. -/
def outSet (f : X → Fin q → Set I) (l : Set (Set X)) : Set (Set I) :=
  Set.range (limList f (𝒜.outer l))

/-- The entries of the limit list inside the component `l` near the point `x`. -/
def innSet (f : X → Fin q → Set I) (l : Set (Set X)) (x : X) : Set (Set I) :=
  Set.range (limList f (𝒜.inner l x))

/-- The *matching* for the finite set `S`: the set of all triples `(x, ρ, ρ')` such that `x` is a
point of the component `l`, `ρ` is an entry of the outer limit list, `ρ'` is an entry of the inner
limit list near `x`, and `ρ` and `ρ'` have the same trace on `S`. -/
def matching (f : X → Fin q → Set I) (S : Finset I) (l : Set (Set X)) : Set (X × Set I × Set I) :=
  {p | p.1 ∈ ⋃₀ l ∧ p.2.1 ∈ 𝒜.outSet f l ∧ p.2.2 ∈ 𝒜.innSet f l p.1 ∧
    traceOn S p.2.1 = traceOn S p.2.2}

/-- The set `Y` of triples is *full* for `l` if for every point `x` of `l` it contains a bijection
between the outer limit list and the inner limit list near `x`. -/
def IsFull (f : X → Fin q → Set I) (l : Set (Set X)) (Y : Set (X × Set I × Set I)) : Prop :=
  ∀ x ∈ ⋃₀ l, ∃ π : Equiv.Perm (Fin q),
    ∀ j, (x, limList f (𝒜.outer l) j, limList f (𝒜.inner l x) (π j)) ∈ Y

/-- The number of different traces on `S` of the entries of the outer limit list. -/
noncomputable def numTraces (f : X → Fin q → Set I) (S : Finset I) (l : Set (Set X)) : ℕ :=
  (traceOn S '' 𝒜.outSet f l).ncard

variable {𝒜} {S S' : Finset I} {l : Set (Set X)}

theorem IsFull.mono {Y Y' : Set (X × Set I × Set I)} (h : 𝒜.IsFull f l Y) (hY : Y ⊆ Y') :
    𝒜.IsFull f l Y' := fun x hx => (h x hx).imp fun _ hπ j => hY (hπ j)

theorem finite_outSet : (𝒜.outSet f l).Finite := Set.finite_range _

theorem numTraces_le : 𝒜.numTraces f S l ≤ q := by
  classical
  rw [numTraces, outSet, ← Set.range_comp, ← Set.image_univ, ← Finset.coe_univ,
    ← Finset.coe_image, Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

/-- The matching for a larger set is smaller. -/
theorem matching_anti (h : S ⊆ S') : 𝒜.matching f S' l ⊆ 𝒜.matching f S l :=
  fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, traceOn_eq_of_subset h hp.2.2.2⟩

/-- If a larger set `S'` does not show more traces than `S` and the matching for `S'` is full, then
the matchings for `S` and `S'` are the same. -/
theorem matching_eq_of_numTraces_le (h : S ⊆ S') (hν : 𝒜.numTraces f S' l ≤ 𝒜.numTraces f S l)
    (hfull : 𝒜.IsFull f l (𝒜.matching f S' l)) : 𝒜.matching f S l = 𝒜.matching f S' l := by
  classical
  -- entries with the same trace on `S` have the same trace on `S'`
  have hinj : ∀ ρ ∈ 𝒜.outSet f l, ∀ ρ' ∈ 𝒜.outSet f l, traceOn S ρ = traceOn S ρ' →
      traceOn S' ρ = traceOn S' ρ' := by
    have h₁ := Set.injOn_of_ncard_image_eq (s := traceOn S' '' 𝒜.outSet f l)
      (f := fun α : Finset I => α.filter (· ∈ S)) (le_antisymm (Set.ncard_image_le
        (finite_outSet.image _)) (by rwa [← image_traceOn_eq h])) (finite_outSet.image _)
    intro ρ hρ ρ' hρ' hρρ'
    refine h₁ (Set.mem_image_of_mem _ hρ) (Set.mem_image_of_mem _ hρ') ?_
    ext i
    simpa [mem_traceOn, and_assoc, and_comm, and_left_comm] using fun hi _ =>
      traceOn_eq_traceOn_iff.1 hρρ' i hi
  refine Set.Subset.antisymm ?_ (matching_anti h)
  rintro ⟨x, ρ, ρ'⟩ ⟨hx, hρ, hρ', hρρ'⟩
  dsimp only at hx hρ hρ' hρρ'
  obtain ⟨j', rfl⟩ := hρ'
  obtain ⟨π, hπ⟩ := hfull x hx
  have h₁ : traceOn S' (limList f (𝒜.outer l) (π.symm j')) =
      traceOn S' (limList f (𝒜.inner l x) j') := by
    simpa using (hπ (π.symm j')).2.2.2
  exact ⟨hx, hρ, Set.mem_range_self j', (hinj ρ hρ _ (Set.mem_range_self _)
    (hρρ'.trans (traceOn_eq_of_subset h h₁).symm)).trans h₁⟩

/-- The matching for a set `S` with at most `2 ^ q` elements is full if and only if no ball of the
boundary for `S` belongs to the component. -/
theorem isFull_matching_iff {n : ℕ} (hrep : HasLevelReps 𝓑 f n) (hl : l ∈ properComponents 𝓑)
    (hS : S.card ≤ 2 ^ q) :
    𝒜.IsFull f l (𝒜.matching f S l) ↔ ∀ B ∈ boundary 𝓑 f n S, B ∉ l := by
  constructor
  · rintro hfull B ⟨α, hα, -, k, -, R, hR, hRk, hred, -, hB⟩
    refine notMem_of_isReduced hR hred (fun x hx => ⟨_, _, 𝒜.isOuter l hl,
      𝒜.isInner l hl x hx, ?_⟩) B hB
    obtain ⟨π, hπ⟩ := hfull x hx
    rw [hRk, level_mem_iff, level_mem_iff,
      traceCount_congr (g' := limList f (𝒜.inner l x)) π fun j => (hπ j).2.2.2]
  · intro h x hx
    obtain ⟨π, hπ⟩ := hrep.exists_perm_traceOn_limList hS (𝒰 := 𝒜.outer l) (𝒱 := 𝒜.inner l x)
      fun B hB => by
        rw [𝒜.isOuter l hl B (boundary_subset hB), 𝒜.isInner l hl x hx B (boundary_subset hB)]
        exact ⟨Or.inl, fun h' => h'.resolve_right fun h'' => h B hB h''.1⟩
    exact ⟨π, fun j => ⟨hx, Set.mem_range_self j, Set.mem_range_self (π j), hπ j⟩⟩

end LimitPoints

/-! ### Symmetries -/

/-- The permutations `σ` of `X` and `τ` of `I` form a *symmetry*: they preserve the family of balls
and, up to the order of the entries, the lists. -/
structure IsSymmetry (𝓑 : Set (Set X)) (f : X → Fin q → Set I) (σ : X ≃ X) (τ : I ≃ I) : Prop where
  image_mem_iff : ∀ B, σ '' B ∈ 𝓑 ↔ B ∈ 𝓑
  exists_perm : ∀ u, ∃ π : Equiv.Perm (Fin q), ∀ j, f (σ u) j = τ '' f u (π j)

/-- The action of a pair of permutations on the triples in a matching. -/
def tripleEquiv (σ : X ≃ X) (τ : I ≃ I) : X × Set I × Set I ≃ X × Set I × Set I :=
  σ.prodCongr (τ.setCongr.prodCongr τ.setCongr)

theorem mem_sUnion_image_iff (σ : X ≃ X) {l : Set (Set X)} {x : X} :
    σ x ∈ ⋃₀ ((σ '' ·) '' l) ↔ x ∈ ⋃₀ l := by
  simp [Set.mem_sUnion]

theorem surrounds_image_iff (σ : X ≃ X) {D : Set X} {l : Set (Set X)} :
    Surrounds (σ '' D) ((σ '' ·) '' l) ↔ Surrounds D l := by
  simp only [Surrounds, σ.injective.image_injective.mem_set_image, Set.forall_mem_image,
    Set.image_subset_image_iff σ.injective]

namespace IsSymmetry

variable {σ : X ≃ X} {τ : I ≃ I} (h : IsSymmetry 𝓑 f σ τ) {l : Set (Set X)} {x : X}
  {𝒰 𝒱 : Ultrafilter X}

include h

/-- The inverse permutations form a symmetry. -/
protected theorem symm : IsSymmetry 𝓑 f σ.symm τ.symm where
  image_mem_iff B := by rw [← h.image_mem_iff, σ.image_symm_image]
  exists_perm u := by
    obtain ⟨π, hπ⟩ := h.exists_perm (σ.symm u)
    refine ⟨π.symm, fun j => ?_⟩
    have := hπ (π.symm j)
    rw [σ.apply_symm_apply, π.apply_symm_apply] at this
    rw [this, τ.symm_image_image]

theorem level_map (S α : Finset I) (k : ℕ) :
    level f (S.map τ.toEmbedding) (α.map τ.toEmbedding) k = σ '' level f S α k := by
  ext u
  obtain ⟨v, rfl⟩ := σ.surjective u
  obtain ⟨π, hπ⟩ := h.exists_perm v
  simp only [level, Set.mem_ofPred_eq, σ.injective.mem_set_image, traceCount_map τ hπ]

theorem image_mem_boundary {n : ℕ} {S : Finset I} {B : Set X} (hB : B ∈ boundary 𝓑 f n S) :
    σ '' B ∈ boundary 𝓑 f n (S.map τ.toEmbedding) := by
  classical
  obtain ⟨α, hα, hα', k, hk, R, hR, hRk, hred, hRn, hB⟩ := hB
  refine ⟨α.map τ.toEmbedding, Finset.map_subset_map.2 hα, hα'.map, k, hk, R.image (σ '' ·),
    ?_, ?_, ?_, Finset.card_image_le.trans hRn, Finset.mem_image_of_mem _ hB⟩
  · rw [Finset.coe_image]
    rintro _ ⟨C, hC, rfl⟩
    exact (h.image_mem_iff C).2 (hR hC)
  · rw [oddSet_image, hRk, h.level_map]
  · intro R' hR' hne
    obtain ⟨R'', hR'', rfl⟩ := Finset.subset_image_iff.1 hR'
    rw [oddSet_image]
    exact (hred R'' hR'' (Finset.image_nonempty.1 hne)).image σ

/-- The boundary is preserved by the symmetries. -/
theorem image_mem_boundary_iff {n : ℕ} {S : Finset I} {B : Set X} :
    σ '' B ∈ boundary 𝓑 f n (S.map τ.toEmbedding) ↔ B ∈ boundary 𝓑 f n S := by
  refine ⟨fun hB => ?_, h.image_mem_boundary⟩
  have := h.symm.image_mem_boundary hB
  rwa [σ.symm_image_image, ← τ.finsetCongr_apply, ← τ.symm.finsetCongr_apply, ← τ.finsetCongr_symm,
    Equiv.symm_apply_apply] at this

theorem image_mem_properComponents (hl : l ∈ properComponents 𝓑) :
    (σ '' ·) '' l ∈ properComponents 𝓑 := by
  obtain ⟨huniv, B, hB, rfl⟩ := hl
  refine ⟨?_, σ '' B, (h.image_mem_iff B).2 hB, component_image h.image_mem_iff B⟩
  rwa [← Set.image_univ_of_surjective σ.surjective, σ.injective.image_injective.mem_set_image]

theorem image_mem_properComponents_iff :
    (σ '' ·) '' l ∈ properComponents 𝓑 ↔ l ∈ properComponents 𝓑 := by
  refine ⟨fun hl => ?_, h.image_mem_properComponents⟩
  have := h.symm.image_mem_properComponents hl
  rwa [Set.image_image, Set.image_congr fun B _ => σ.symm_image_image B, Set.image_id'] at this

/-- A description of the balls that belong to the image of an ultrafilter. -/
theorem mem_map_iff {P : Set X → Prop} (hP : ∀ B ∈ 𝓑, B ∈ 𝒰 ↔ P (σ '' B)) :
    ∀ B ∈ 𝓑, B ∈ 𝒰.map σ ↔ P B := by
  intro B hB
  obtain ⟨B, rfl⟩ := σ.setCongr.surjective B
  rw [Ultrafilter.mem_map, σ.setCongr_apply, σ.preimage_image]
  exact hP B ((h.image_mem_iff B).1 hB)

/-- The image of an outer ultrafilter is an outer ultrafilter of the image of the component. -/
theorem isOuter_map (h𝒰 : IsOuter 𝓑 l 𝒰) : IsOuter 𝓑 ((σ '' ·) '' l) (𝒰.map σ) :=
  h.mem_map_iff fun B hB => (h𝒰 B hB).trans (surrounds_image_iff σ).symm

/-- The image of an inner ultrafilter is an inner ultrafilter of the image of the component. -/
theorem isInner_map (h𝒰 : IsInner 𝓑 l x 𝒰) : IsInner 𝓑 ((σ '' ·) '' l) (σ x) (𝒰.map σ) :=
  h.mem_map_iff (P := fun B => Surrounds B ((σ '' ·) '' l) ∨ B ∈ (σ '' ·) '' l ∧ σ x ∈ B)
    fun B hB => (h𝒰 B hB).trans <| by
      rw [surrounds_image_iff, σ.injective.image_injective.mem_set_image,
        σ.injective.mem_set_image]

/-- The limit along the image of an ultrafilter is the image of the limit, up to a permutation of
the entries. -/
theorem exists_perm_limList_map (𝒰 : Ultrafilter X) : ∃ π : Equiv.Perm (Fin q),
    ∀ j, limList f (𝒰.map σ) j = τ '' limList f 𝒰 (π j) := by
  have h₁ : ∀ᶠ u in 𝒰, ∃ π : Equiv.Perm (Fin q), ∀ j, f (σ u) j = τ '' f u (π j) :=
    Filter.Eventually.of_forall h.exists_perm
  obtain ⟨π, hπ⟩ := Ultrafilter.eventually_exists_iff.1 h₁
  refine ⟨π, fun j => Set.ext fun i => ?_⟩
  obtain ⟨i, rfl⟩ := τ.surjective i
  rw [τ.injective.mem_set_image]
  refine Filter.eventually_congr (hπ.mono fun u hu => ?_)
  change τ i ∈ f (σ u) j ↔ _
  rw [hu, τ.injective.mem_set_image]

/-- If `𝒱` contains the same balls as the image of `𝒰`, then the entries of the limit along `𝒱` are
the images of the entries of the limit along `𝒰`. -/
theorem range_limList {n : ℕ} (hrep : HasLevelReps 𝓑 f n)
    (h𝒱 : ∀ B ∈ 𝓑, B ∈ 𝒱 ↔ B ∈ 𝒰.map σ) :
    Set.range (limList f 𝒱) = (τ '' ·) '' Set.range (limList f 𝒰) := by
  obtain ⟨π₁, hπ₁⟩ := hrep.exists_perm_limList h𝒱
  obtain ⟨π₂, hπ₂⟩ := h.exists_perm_limList_map 𝒰
  have h₁ : limList f 𝒱 = ((τ '' ·) ∘ limList f 𝒰) ∘ (π₁.trans π₂) :=
    funext fun j => (hπ₁ j).trans (hπ₂ _)
  rw [h₁, (π₁.trans π₂).surjective.range_comp, Set.range_comp]

variable {n : ℕ} (hrep : HasLevelReps 𝓑 f n) (𝒜 : LimitPoints 𝓑)

include hrep

/-- The outer limit lists are preserved by the symmetries, up to the order of the entries. -/
theorem outSet_image (hl : l ∈ properComponents 𝓑) :
    𝒜.outSet f ((σ '' ·) '' l) = (τ '' ·) '' 𝒜.outSet f l :=
  h.range_limList hrep fun B hB => (𝒜.isOuter _ (h.image_mem_properComponents hl) B hB).trans
    (h.isOuter_map (𝒜.isOuter l hl) B hB).symm

/-- The inner limit lists are preserved by the symmetries, up to the order of the entries. -/
theorem innSet_image (hl : l ∈ properComponents 𝓑) (hx : x ∈ ⋃₀ l) :
    𝒜.innSet f ((σ '' ·) '' l) (σ x) = (τ '' ·) '' 𝒜.innSet f l x :=
  h.range_limList hrep fun B hB => (𝒜.isInner _ (h.image_mem_properComponents hl) _
    ((mem_sUnion_image_iff σ).2 hx) B hB).trans (h.isInner_map (𝒜.isInner l hl x hx) B hB).symm

/-- The matchings are preserved by the symmetries. -/
theorem matching_image (S : Finset I) (hl : l ∈ properComponents 𝓑) :
    𝒜.matching f (S.map τ.toEmbedding) ((σ '' ·) '' l) =
      tripleEquiv σ τ '' 𝒜.matching f S l := by
  ext p
  obtain ⟨⟨x, ρ, ρ'⟩, rfl⟩ := (tripleEquiv σ τ).surjective p
  rw [(tripleEquiv σ τ).injective.mem_set_image]
  change σ x ∈ _ ∧ τ '' ρ ∈ _ ∧ τ '' ρ' ∈ 𝒜.innSet f _ (σ x) ∧ _ = traceOn _ (τ '' ρ') ↔
    x ∈ _ ∧ ρ ∈ _ ∧ ρ' ∈ 𝒜.innSet f l x ∧ _
  rw [mem_sUnion_image_iff]
  refine and_congr_right fun hx => ?_
  rw [h.outSet_image hrep 𝒜 hl, h.innSet_image hrep 𝒜 hl hx,
    τ.injective.image_injective.mem_set_image, τ.injective.image_injective.mem_set_image]
  change _ ∧ _ ∧ traceOn _ (τ '' ρ) = _ ↔ _
  rw [traceOn_map_image, traceOn_map_image, (Finset.map_injective _).eq_iff]

/-- The numbers of traces are preserved by the symmetries. -/
theorem numTraces_image (S : Finset I) (hl : l ∈ properComponents 𝓑) :
    𝒜.numTraces f (S.map τ.toEmbedding) ((σ '' ·) '' l) = 𝒜.numTraces f S l := by
  rw [LimitPoints.numTraces, h.outSet_image hrep 𝒜 hl, Set.image_image]
  simp only [traceOn_map_image]
  rw [← Set.image_image (Finset.map τ.toEmbedding) (traceOn S),
    Set.ncard_image_of_injective _ (Finset.map_injective _), LimitPoints.numTraces]

end IsSymmetry

end P0052
