module

public import Formalized.P0103.Convex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Large families of parameters with a common point

Let `r` be a directed graph without closed walks of length at most `4`. We write `Q_y` for the set
`D (outer r v)` of a parameter `y = (v, D)`. We show that in a long sequence of different parameters
`y₀, y₁, …` whose sets `Q_{y_i}` have a common point there are three parameters from which we can
define a nonempty set that is contained in the sets `Q_{y_i}` for many other indices `i`.

* `P0103.CoverSet`: for parameters `z₀, z₁, z₂` we consider three sets: the hull of `z₀`; the set of
  the points in the hull of `z₁` that lie on all paths from the hull of `z₀` to the hull of `z₁`;
  the set of the points that lie on all paths between the hulls of any two of the three parameters.
* `P0103.exists_cover`: **the theorem on many parameters**, in the case that the common point is
  `1`. Not only the elements of the set, but also all their prefixes belong to `Q_{y_i}`.

If `1` belongs to `Q_y`, then the shortest element `s_y` of the hull of `y` belongs to `D`, and all
prefixes of `s_y` belong to `Q_y`. Among many elements `s_y` there are many that are pairwise
incomparable in the prefix order, or many that form a chain (`P0103.exists_antichain_or_chain`).

* If they are incomparable, then for a suitable choice of three of them the third set consists of
  one point, which is a prefix of many of the other elements (`P0103.exists_choice`,
  `P0103.coverSet_two`).
* Let `s₀ ≤ s₁ ≤ …` be a chain. If the element `s_j` does not belong to the hull of `y_i`, for some
  `i < j`, then the second set for `y_i` and `y_j` consists of `s_j` (`P0103.onPaths_iff_eq`), and
  this is a prefix of all later elements.
* In the last case `s_j` belongs to the hull of `y_i` for all `i ≤ j`. Then for one index `j` the
  hull of `y_j` is contained in `Q_{y_i}` for many other indices `i`
  (`P0103.exists_forall_inLarge_of_chain`). Here we use that there are no short closed walks: for
  different vertices `v` and `w` no generator of `inner r w` is excluded in `outer r v`, or no
  generator of `inner r v` is excluded in `outer r w` (`P0103.inner_le_outer_or`).
-/

@[expose] public section

open FreeGroup

namespace P0103

variable {V : Type*} [DecidableEq V] {r : V → V → Prop} {a b g s t x : FreeGroup V} {y z : Par r}

/-- Three sets that are defined by the parameters `z 0`, `z 1`, `z 2`: the hull of `z 0`; the points
in the hull of `z 1` that lie on all paths from the hull of `z 0` to the hull of `z 1`; the points
that lie on all paths between the hulls of any two of the three parameters. -/
def CoverSet (i : Fin 3) (x : FreeGroup V) (z : Fin 3 → Par r) : Prop :=
  match i with
  | 0 => InHull x (z 0)
  | 1 => InHull x (z 1) ∧ OnPaths x (z 0) (z 1)
  | 2 => OnPaths x (z 0) (z 1) ∧ OnPaths x (z 0) (z 2) ∧ OnPaths x (z 1) (z 2)

/-! ### Comparable parameters -/

/-- **The gate of a hull.** Let `t` and `s` be the shortest elements of the hulls of `y` and `z`,
and let `t` be a prefix of `s`. If `s` does not belong to the hull of `y`, then `s` is the only
element of the hull of `z` that lies on all paths from the hull of `y` to the hull of `z`. -/
theorem onPaths_iff_eq (ht : InHull t y) (hs : InHull s z) (hsz : ∀ b, InHull b z → IsPrefix s b)
    (hts : IsPrefix t s) (hsy : ¬ InHull s y) (hx : InHull x z) : OnPaths x y z ↔ x = s := by
  -- the common prefixes of `s` and the elements of the hull of `y` are shorter than `s`
  have h₁ (a : FreeGroup V) (ha : InHull a y) : lcp a s < s.norm := by
    refine lt_of_le_of_ne (lcp_le_right a s) fun h => hsy (ht.of_isPrefix ha hts ?_)
    rwa [isPrefix_iff, lcp_comm]
  constructor
  · intro h
    have h₂ := between_iff.1 (h t s ht hs)
    have h₃ := isPrefix_iff.1 (hsz x hx)
    have h₄ := isPrefix_iff.1 hts
    have h₅ := isPrefix_iff.1 (hts.trans (hsz x hx))
    rw [lcp_comm] at h₃
    exact (toWord_injective ((hsz x hx).eq_of_length (by
      rw [← norm_eq_length, ← norm_eq_length]
      omega))).symm
  · rintro rfl a b ha hb
    rw [between_iff]
    have h₂ := h₁ a ha
    have h₃ := isPrefix_iff.1 (hsz b hb)
    have h₄ := min_lcp_le a x b
    have h₅ := min_lcp_le a b x
    rw [lcp_comm b x] at h₅
    omega

/-- A parameter is determined by its vertex and one element of its coset. -/
theorem eq_of_inCoset (h : y.1 = z.1) (hy : InCoset s y) (hz : InCoset s z) : y = z := by
  obtain ⟨v, D⟩ := y
  obtain ⟨w, E⟩ := z
  obtain rfl : v = w := h
  obtain rfl : (s : FreeGroup V ⧸ core r v) = D := hy
  obtain rfl : (s : FreeGroup V ⧸ core r v) = E := hz
  rfl

omit [DecidableEq V] in
/-- Let `v` and `w` be different vertices. Then no generator of `inner r w` is excluded in
`outer r v`, or no generator of `inner r v` is excluded in `outer r w`. Otherwise there would be
walks of length at most `2` from `v` to `w` and back. -/
theorem inner_le_outer_or (hr : NoShortCycles r) {v w : V} (hvw : v ≠ w) :
    inner r w ≤ outer r v ∨ inner r v ≤ outer r w := by
  by_contra! h
  have key {v w : V} (h : ¬ inner r w ≤ outer r v) : ∃ u, (r u w ∨ u = w) ∧ (r v u ∨ u = v) := by
    by_contra! H
    exact h (Subgroup.closure_mono (Set.image_mono fun u hu => H u hu))
  obtain ⟨u, hu, hu'⟩ := key h.1
  obtain ⟨u', hu₁, hu₂⟩ := key h.2
  -- a walk from `v` to `w`, and a walk from `w` to `v`
  have h₁ : r v w ∨ ∃ u, r v u ∧ r u w := by
    rcases hu with hu | rfl
    · rcases hu' with hu' | rfl
      · exact .inr ⟨u, hu', hu⟩
      · exact .inl hu
    · exact .inl (hu'.resolve_right hvw.symm)
  have h₂ : r w v ∨ ∃ u, r w u ∧ r u v := by
    rcases hu₁ with hu₁ | rfl
    · rcases hu₂ with hu₂ | rfl
      · exact .inr ⟨u', hu₂, hu₁⟩
      · exact .inl hu₁
    · exact .inl (hu₂.resolve_right hvw)
  rcases h₁ with h₁ | ⟨a, h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨b, h₂, h₂'⟩
  · exact hr.two _ _ h₁ h₂
  · exact hr.three _ _ _ h₁ h₂ h₂'
  · exact hr.three _ _ _ h₁ h₁' h₂
  · exact hr.four _ _ _ _ h₁ h₁' h₂ h₂'

/-- **A choice in a tournament.** Let `R` be a relation on a finite set with at least `2 m + 1`
elements such that `R i j` or `R j i` is true for all `i ≠ j`. Then there is an element `j` such
that `R i j` is true for at least `m` elements `i ≠ j`. -/
theorem exists_many_of_forall_or {κ : Type*} [DecidableEq κ] {G : Finset κ} {R : κ → κ → Prop}
    [DecidableRel R] {m : ℕ} (hG : 2 * m + 1 ≤ G.card)
    (hR : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → R i j ∨ R j i) :
    ∃ j ∈ G, m ≤ (G.filter fun i => i ≠ j ∧ R i j).card := by
  by_contra! h
  have h₁ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := G) (t := G)
    fun i j => i ≠ j ∧ R i j
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h₁
  have h₂ : ∑ j ∈ G, (G.filter fun i => i ≠ j ∧ R i j).card ≤ ∑ _j ∈ G, (m - 1) :=
    Finset.sum_le_sum fun j hj => Nat.le_sub_one_of_lt (h j hj)
  have h₃ : ∑ _j ∈ G, (G.card - 1) ≤ ∑ j ∈ G, ((G.filter fun i => i ≠ j ∧ R i j).card +
      (G.filter fun i => j ≠ i ∧ R j i).card) := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Finset.card_erase_of_mem hj]
    refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨hij, hi⟩ := Finset.mem_erase.1 hi
    simp only [Finset.mem_union, Finset.mem_filter]
    exact (hR i hi j hj hij).imp (fun h => ⟨hi, hij, h⟩) fun h => ⟨hi, hij.symm, h⟩
  rw [Finset.sum_add_distrib, h₁, ← two_mul] at h₃
  have h₄ := h₃.trans (Nat.mul_le_mul_left 2 h₂)
  simp only [Finset.sum_const, smul_eq_mul] at h₄
  rw [mul_left_comm] at h₄
  have h₅ := Nat.le_of_mul_le_mul_left h₄ (by omega)
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < G.card by omega)
  have h₆ := h j hj
  omega

/-- **The chain, last case.** Let `s₀ ≤ s₁ ≤ …` be the shortest elements of the hulls of `2 m + 2`
different parameters, and let `1` belong to the sets `D_y (outer r v)`. Suppose that `s_j` belongs
to the hull of `y_i` for `i ≤ j`. Then there are an index `j` and at least `m` other indices `i`
such that all prefixes of the elements of the hull of `y_j` belong to the set of `y_i`. -/
theorem exists_forall_inLarge_of_chain (hr : NoShortCycles r) {m : ℕ}
    {y : Fin (2 * m + 2) → Par r} (hy : Function.Injective y) {s : Fin (2 * m + 2) → FreeGroup V}
    (hs : ∀ i, InCoset (s i) (y i)) (hso : ∀ i, s i ∈ outer r (y i).1)
    (hsa : ∀ i a, InHull a (y i) → IsPrefix (s i) a)
    (hmono : ∀ i j, i ≤ j → IsPrefix (s i) (s j)) (hhull : ∀ i j, i ≤ j → InHull (s j) (y i)) :
    ∃ (j : Fin (2 * m + 2)) (I : Finset (Fin (2 * m + 2))), j ∉ I ∧ m ≤ I.card ∧
      ∀ i ∈ I, ∀ x, InHull x (y j) → ∀ w, IsPrefix w x → InLarge w (y i) := by
  classical
  let e : Fin (2 * m + 2) := Fin.last _
  -- the parameters belong to different vertices
  have hne : ∀ i j, i < j → (y i).1 ≠ (y j).1 := by
    intro i j hij h
    have h₁ : InHull (s i) (y j) := by
      have := (inHull_iff_of_inHull (hs i).inHull).1 (hhull i j hij.le)
      rw [inHull_iff_of_inHull (hs j).inHull, ← h]
      simpa using inv_mem this
    have h₂ : s i = s j := (hmono i j hij.le).antisymm (hsa j _ h₁)
    exact hij.ne (hy (eq_of_inCoset h (hs i) (h₂ ▸ hs j)))
  -- the letters between the elements `s i` and `s j`
  have hin (i j) (hij : i ≤ j) : letters ((s i)⁻¹ * s j) ⊆ {w | r w (y i).1 ∨ w = (y i).1} :=
    mem_inner_iff.1 ((inHull_iff_of_inHull (hs i).inHull).1 (hhull i j hij))
  -- an index without exception: its vertex does not occur between `s i` and the last element
  let G : Finset (Fin (2 * m + 2)) := {i | (y i).1 ∉ letters ((s i)⁻¹ * s e)}
  have hgood {i} (hi : i ∈ G) {w} (hw : IsPrefix w (s e)) : InLarge w (y i) := by
    have hie := hmono i e (Fin.le_last i)
    rcases le_total w.norm (s i).norm with h | h
    · exact (hs i).inLarge_of_isPrefix (hso i) (hw.of_norm_le hie h)
    · have h₁ := hie.of_norm_le hw h
      have h₂ : letters ((s i)⁻¹ * w) ⊆ letters ((s i)⁻¹ * s e) :=
        h₁.letters_inv_mul hw ▸ Set.subset_union_left
      exact InCoset.inLarge ((inCoset_iff_of_inCoset (hs i)).2
        ⟨mem_inner_iff.2 (h₂.trans (hin i e (Fin.le_last i))),
          expo_eq_one fun h => (Finset.mem_filter.1 hi).2 (h₂ h)⟩)
  -- at most one index is exceptional
  have hG : 2 * m + 1 ≤ G.card := by
    have key {i j} (hi : i ∉ G) (hj : j ∉ G) (hij : i < j) : False := by
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi hj
      have h₃ := (hmono i j hij.le).letters_inv_mul (hmono j e (Fin.le_last j))
      have h₄ : r (y j).1 (y i).1 := (hin i e (Fin.le_last i) (h₃ ▸ .inr hj)).resolve_right
        (hne i j hij).symm
      have h₅ : (y i).1 ∈ letters ((s i)⁻¹ * s j) ∪ letters ((s j)⁻¹ * s e) := h₃ ▸ hi
      rcases h₅ with h₅ | h₅
      · have h₆ : (y i).1 ∈ letters (s j) := (hmono i j hij.le).letters_eq ▸ .inr h₅
        exact (mem_outer_iff.1 (hso j) h₆).1 h₄
      · exact hr.two _ _ h₄ ((hin j e (Fin.le_last j) h₅).resolve_right (hne i j hij))
    have h₁ : Gᶜ.card ≤ 1 := Finset.card_le_one.2 fun i hi j hj => by
      rw [Finset.mem_compl] at hi hj
      rcases lt_trichotomy i j with h | h | h
      exacts [(key hi hj h).elim, h, (key hj hi h).elim]
    rw [Finset.card_compl, Fintype.card_fin] at h₁
    omega
  -- an index `j` such that no generator of `inner r (y j).1` is excluded for many other indices
  obtain ⟨j, hj, hjm⟩ := exists_many_of_forall_or (R := fun i j =>
    inner r (y j).1 ≤ outer r (y i).1) hG fun i _ j _ hij => inner_le_outer_or hr fun h => by
      rcases lt_or_gt_of_ne hij with h' | h'
      exacts [hne i j h' h, hne j i h' h.symm]
  refine ⟨j, _, fun h => (Finset.mem_filter.1 h).2.1 rfl, hjm, fun i hi x hx w hw => ?_⟩
  obtain ⟨hi, -, hij⟩ := Finset.mem_filter.1 hi
  have hje := hmono j e (Fin.le_last j)
  have hjx := hsa j x hx
  rcases le_total w.norm (s j).norm with h | h
  · exact hgood hi ((hw.of_norm_le hjx h).trans hje)
  · have h₁ := (hs j).inHull.of_isPrefix hx (hjx.of_norm_le hw h) hw
    simpa using (hgood hi hje).mul (hij ((inHull_iff_of_inHull (hs j).inHull).1 h₁))

/-! ### Incomparable parameters -/

/-- **The median of three incomparable parameters.** Let `s₀, s₁, s₂` be the shortest elements of
the hulls of three parameters, pairwise incomparable, such that `s₀` and `s₁` have the longest
common prefix. Suppose that this prefix is not longer than the common prefix of `s₀` and `t`. Then
there is a point that lies on all paths between the hulls, and all such points are prefixes of `t`.
-/
theorem coverSet_two {y : Fin 3 → Par r} {s : Fin 3 → FreeGroup V} (hs : ∀ i, InHull (s i) (y i))
    (hsa : ∀ i a, InHull a (y i) → IsPrefix (s i) a)
    (hne : ∀ i j, i ≠ j → ¬ IsPrefix (s i) (s j)) (h₁ : lcp (s 0) (s 2) ≤ lcp (s 0) (s 1))
    (h₂ : lcp (s 1) (s 2) ≤ lcp (s 0) (s 1)) (ht : lcp (s 0) (s 1) ≤ lcp t (s 0)) :
    (∃ x, CoverSet 2 x y) ∧ ∀ x, CoverSet 2 x y → IsPrefix x t := by
  have hlcp {i j} (hij : i ≠ j) {a b} (ha : InHull a (y i)) (hb : InHull b (y j)) :
      lcp a b = lcp (s i) (s j) :=
    lcp_eq_of_isPrefix (hsa i a ha) (hsa j b hb) (hne i j hij) (hne j i hij.symm)
  constructor
  · -- the common prefix `m` of `s₀` and `s₁`
    obtain ⟨m, hm₀, hm₁, hm⟩ := exists_isPrefix_lcp (s 0) (s 1)
    have key {a b : FreeGroup V} (ha : IsPrefix m a) (hab : lcp a b ≤ m.norm) (h : IsPrefix m b ∨
        lcp a b ≤ lcp m b) : Between a m b := by
      rw [between_iff]
      have h₃ := isPrefix_iff.1 ha
      have h₄ := min_lcp_le a m b
      have h₅ := min_lcp_le m a b
      have h₆ := lcp_le_left m b
      rw [lcp_comm a m] at h₄ ⊢
      rcases h with h | h
      · have h₇ := isPrefix_iff.1 h
        omega
      · omega
    refine ⟨m, fun a b ha hb => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_⟩
    · exact key (hm₀.trans (hsa 0 a ha)) (by rw [hlcp (by decide) ha hb, hm])
        (.inl (hm₁.trans (hsa 1 b hb)))
    · have h₃ := hm₀.trans (hsa 0 a ha)
      refine key h₃ (by rw [hlcp (by decide) ha hb, hm]; exact h₁) (.inr ?_)
      have h₄ := min_lcp_le m a b
      rw [isPrefix_iff.1 h₃] at h₄
      have h₅ := hlcp (by decide) ha hb
      omega
    · have h₃ := hm₁.trans (hsa 1 a ha)
      refine key h₃ (by rw [hlcp (by decide) ha hb, hm]; exact h₂) (.inr ?_)
      have h₄ := min_lcp_le m a b
      rw [isPrefix_iff.1 h₃] at h₄
      have h₅ := hlcp (by decide) ha hb
      omega
  · rintro x ⟨hx₁, hx₂, hx₃⟩
    have h₃ := between_iff.1 (hx₁ _ _ (hs 0) (hs 1))
    have h₄ := between_iff.1 (hx₂ _ _ (hs 0) (hs 2))
    have h₅ := between_iff.1 (hx₃ _ _ (hs 1) (hs 2))
    have h₆ := min_lcp_le (s 0) (s 1) (s 2)
    have h₇ := min_lcp_le (s 1) (s 0) (s 2)
    have h₈ := min_lcp_le (s 0) x (s 1)
    have h₉ := min_lcp_le x (s 0) t
    have h₁₀ := lcp_le_left x (s 0)
    have h₁₁ := lcp_le_left x (s 1)
    have h₁₂ := lcp_le_left x t
    rw [lcp_comm (s 0) x] at h₃ h₄ h₈
    rw [lcp_comm (s 1) x] at h₅
    rw [lcp_comm (s 1) (s 0)] at h₇
    rw [lcp_comm (s 0) t] at h₉
    rw [isPrefix_iff]
    omega

/-- **A choice among many points.** Let `δ` be a symmetric function on a set such that `δ a c` is
always at least as large as the smaller one of `δ a b` and `δ b c`. If the set has at least
`2 m + 3` elements, then there are three different points `i`, `j`, `l` and `m` other points `h`
such that `δ i j` is the largest value for the triple, and `δ i j ≤ δ h i`. -/
theorem exists_choice {κ : Type*} [Fintype κ] [DecidableEq κ] {δ : κ → κ → ℕ}
    (hsymm : ∀ a b, δ a b = δ b a) (hδ : ∀ a b c, min (δ a b) (δ b c) ≤ δ a c) {m : ℕ}
    (hκ : 2 * m + 3 ≤ Fintype.card κ) :
    ∃ (i j l : κ) (I : Finset κ), i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ i ∉ I ∧ j ∉ I ∧ l ∉ I ∧ m ≤ I.card ∧
      δ i l ≤ δ i j ∧ δ j l ≤ δ i j ∧ ∀ h ∈ I, δ i j ≤ δ h i := by
  -- a point `a`, and a point `j` with the largest distance to it
  obtain ⟨a⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  let K : Finset κ := Finset.univ.erase a
  have hK : 2 * m + 2 ≤ K.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  have haK {k} (hk : k ∈ K) : a ≠ k := (Finset.ne_of_mem_erase hk).symm
  obtain ⟨j, hj, hjmin⟩ := K.exists_min_image (δ a) (Finset.card_pos.1 (by omega))
  let K₁ := K.filter fun k => δ a j < δ a k
  let E := K.filter fun k => ¬ δ a j < δ a k
  have hKE : K₁.card + E.card = K.card := Finset.card_filter_add_card_filter_not _
  have hE {k} (hk : k ∈ E) : k ∈ K ∧ δ a k = δ a j := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 hk
    exact ⟨h₁, le_antisymm (not_lt.1 h₂) (hjmin k h₁)⟩
  by_cases h : m + 1 ≤ K₁.card
  · -- many points are closer to `a`
    obtain ⟨j', hj', hjmin'⟩ := K₁.exists_min_image (δ a) (Finset.card_pos.1 (by omega))
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 hj'
    have h₃ := hδ a j' j
    refine ⟨a, j', j, K₁.erase j', haK h₁, haK hj, fun h => h₂.ne (h ▸ rfl),
      fun h => haK (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).1 rfl,
      Finset.notMem_erase _ _,
      fun h => lt_irrefl _ (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).2, ?_, h₂.le,
      by omega, fun h hh => hsymm a h ▸ hjmin' h (Finset.mem_of_mem_erase hh)⟩
    rw [Finset.card_erase_of_mem hj']
    omega
  by_cases h' : ∃ k ∈ E, k ≠ j ∧ δ j k ≤ δ a j
  · -- three points with the same distances
    obtain ⟨k, hk, hkj, h₁⟩ := h'
    obtain ⟨hkK, h₂⟩ := hE hk
    refine ⟨a, j, k, (K.erase j).erase k, haK hj, haK hkK, hkj.symm,
      fun h => haK (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) rfl,
      fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h), Finset.notMem_erase _ _, ?_,
      h₂.le, h₁, fun h hh => hsymm a h ▸
        hjmin h (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh))⟩
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hkj, hkK⟩), Finset.card_erase_of_mem hj]
    omega
  · -- many points are closer to `j`
    push Not at h'
    have hjE : j ∈ E := Finset.mem_filter.2 ⟨hj, lt_irrefl _⟩
    have h₁ : m + 1 ≤ (E.erase j).card := by
      rw [Finset.card_erase_of_mem hjE]
      omega
    obtain ⟨k, hk, hkmin⟩ := (E.erase j).exists_min_image (δ j) (Finset.card_pos.1 (by omega))
    obtain ⟨hkj, hkE⟩ := Finset.mem_erase.1 hk
    have h₂ := h' k hkE hkj
    have h₃ := (hE hkE).2
    have h₄ := hsymm j a
    have h₅ := hsymm k a
    refine ⟨j, k, a, (E.erase j).erase k, hkj.symm, (haK hj).symm, (haK (hE hkE).1).symm,
      fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h), Finset.notMem_erase _ _,
      fun h => haK (hE (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).1 rfl, ?_, by omega,
      by omega, fun h hh => hsymm j h ▸ hkmin h (Finset.mem_of_mem_erase hh)⟩
    rw [Finset.card_erase_of_mem hk]
    omega

/-! ### The theorem -/

/-- **A chain or an antichain.** Among more than `a b` elements of a free group there are `a + 1`
that are pairwise incomparable in the prefix order, or `b + 1` that form a chain. The elements are
indexed by a finite type and need not be different. -/
theorem exists_antichain_or_chain {ι : Type*} [Fintype ι] (s : ι → FreeGroup V) {a b : ℕ}
    (h : a * b < Fintype.card ι) :
    (∃ f : Fin (a + 1) → ι, ∀ i j, i ≠ j → ¬ IsPrefix (s (f i)) (s (f j))) ∨
      ∃ g : Fin (b + 1) → ι, Function.Injective g ∧
        ∀ i j, i ≤ j → IsPrefix (s (g i)) (s (g j)) := by
  classical
  -- for every index an index with a maximal element above it
  have hmax (i : ι) : ∃ j, IsPrefix (s i) (s j) ∧ ∀ k, IsPrefix (s j) (s k) → s k = s j := by
    obtain ⟨j, hj, hj'⟩ := Finset.exists_max_image {j | IsPrefix (s i) (s j)} (fun j => (s j).norm)
      ⟨i, by simp [IsPrefix.refl]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    exact ⟨j, hj, fun k hk => ((hk.of_norm_le (IsPrefix.refl _) hk.norm_le).antisymm
      ((IsPrefix.refl _).of_norm_le hk (hj' k (hj.trans hk)))).symm⟩
  choose μ hμ hμ' using hmax
  let M : Finset (FreeGroup V) := Finset.univ.image fun i => s (μ i)
  rcases lt_or_ge a M.card with hM | hM
  · left
    obtain ⟨M', hM', hM'c⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hM)
    let e := M'.equivFinOfCardEq hM'c
    have he (m : Fin (a + 1)) : ∃ i, s (μ i) = (e.symm m).1 := by
      simpa [M] using hM' (e.symm m).2
    choose f hf using he
    refine ⟨fun m => μ (f m), fun i j hij h => hij (e.symm.injective (Subtype.ext ?_))⟩
    rw [← hf, ← hf]
    exact (hμ' _ _ h).symm
  · right
    obtain ⟨w, -, hw⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := (Finset.univ : Finset ι)) (t := M) (f := fun i => s (μ i)) (n := b)
      (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))
      ((Nat.mul_le_mul_right b hM).trans_lt h)
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hw)
    let e := S.equivFinOfCardEq hSc
    have he (m : Fin (b + 1)) : IsPrefix (s (e.symm m)) w :=
      (Finset.mem_filter.1 (hS (e.symm m).2)).2 ▸ hμ _
    let σ := Tuple.sort fun m => (s (e.symm m)).norm
    have hσ : Monotone ((fun m => (s (e.symm m)).norm) ∘ σ) := Tuple.monotone_sort _
    exact ⟨fun m => (e.symm (σ m)).1,
      Subtype.val_injective.comp (e.symm.injective.comp σ.injective),
      fun i j hij => (he _).of_norm_le (he _) (hσ hij)⟩

/-- **The theorem on many parameters.** Let `r` be a directed graph without closed walks of length
at most `4`. Let `y_i`, for more than `(2 m + 2) (3 m + 1)` indices `i`, be different parameters
such that `1` belongs to the sets `D_y (outer r v)` of all of them. Then there are three indices and
`m` other indices `i` with the following property. One of the three sets in `P0103.CoverSet` for the
parameters with the first three indices is not empty, and all prefixes of its elements belong to the
sets of the parameters `y_i` with the other indices `i`. -/
theorem exists_cover (hr : NoShortCycles r) (m : ℕ) {ι : Type*} [Fintype ι]
    (hι : (2 * m + 2) * (3 * m + 1) < Fintype.card ι) {y : ι → Par r} (hy : Function.Injective y)
    (hp : ∀ i, InLarge 1 (y i)) :
    ∃ (t : Fin 3) (k : Fin 3 → ι) (I : Finset ι), (∀ l, k l ∉ I) ∧ m ≤ I.card ∧
      (∃ x, CoverSet t x fun l => y (k l)) ∧
        ∀ i ∈ I, ∀ x, CoverSet t x (fun l => y (k l)) → ∀ w, IsPrefix w x → InLarge w (y i) := by
  classical
  choose s hs hso hsa using fun i => exists_nearest (hp i)
  rcases exists_antichain_or_chain s hι with ⟨f, hf⟩ | ⟨g, hg, hmono⟩
  · -- incomparable elements
    have hfi : Function.Injective f := fun i j h => by
      by_contra hij
      exact hf i j hij (h ▸ .refl _)
    obtain ⟨i, j, l, I, hij, hil, hjl, hiI, hjI, hlI, hI, h₁, h₂, h₃⟩ :=
      exists_choice (δ := fun i j => lcp (s (f i)) (s (f j))) (fun _ _ => lcp_comm _ _)
        (fun _ _ _ => min_lcp_le _ _ _) (m := m) (by rw [Fintype.card_fin])
    let k : Fin 3 → Fin (2 * m + 2 + 1) := ![i, j, l]
    have hkI (a) : k a ∉ I := by
      fin_cases a
      exacts [hiI, hjI, hlI]
    have hk : ∀ a b, a ≠ b → ¬ IsPrefix (s (f (k a))) (s (f (k b))) := by
      intro a b hab
      refine hf _ _ ?_
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab
        | exact hij
        | exact hij.symm
        | exact hil
        | exact hil.symm
        | exact hjl
        | exact hjl.symm
    have key {t} := coverSet_two (y := fun a => y (f (k a))) (s := fun a => s (f (k a))) (t := t)
      (fun a => (hs _).inHull) (fun a => hsa _) hk h₁ h₂
    refine ⟨2, fun a => f (k a), I.map ⟨f, hfi⟩, fun a h => ?_, by rwa [Finset.card_map],
      (key (t := s (f j)) (lcp_comm _ _).le).1, fun h hh x hx w hw => ?_⟩
    · obtain ⟨b, hb, hb'⟩ := Finset.mem_map.1 h
      exact hkI a (hfi hb' ▸ hb)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hh
      exact (hs _).inLarge_of_isPrefix (hso _) (hw.trans ((key (h₃ b hb)).2 x hx))
  · -- a chain
    let c : Fin (2 * m + 2) → Fin (3 * m + 1 + 1) := Fin.castLE (by omega)
    by_cases hhull : ∀ i j, i ≤ j → InHull (s (g (c j))) (y (g (c i)))
    · obtain ⟨j, I, hj, hI, h⟩ := exists_forall_inLarge_of_chain hr (y := fun i => y (g (c i)))
        (s := fun i => s (g (c i))) (hy.comp (hg.comp (Fin.castLE_injective _))) (fun i => hs _)
        (fun i => hso _) (fun i => hsa _) (fun i j hij => hmono _ _ hij) hhull
      refine ⟨0, fun _ => g (c j), I.map ⟨fun i => g (c i), hg.comp (Fin.castLE_injective _)⟩,
        fun _ h => ?_, by rwa [Finset.card_map], ⟨_, (hs _).inHull⟩, fun i hi => ?_⟩
      · obtain ⟨b, hb, hb'⟩ := Finset.mem_map.1 h
        exact hj (Fin.castLE_injective _ (hg hb') ▸ hb)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hi
        exact h b hb
    · push Not at hhull
      obtain ⟨i, j, hij, h⟩ := hhull
      have key {x} (hx : InHull x (y (g (c j)))) := onPaths_iff_eq (hs _).inHull
        (hs (g (c j))).inHull (hsa _) (hmono _ _ (show c i ≤ c j from hij)) h hx
      -- the other indices are the last `m` ones
      let d : Fin m ↪ ι := ⟨fun a => g ⟨2 * m + 2 + a, by omega⟩, fun a b hab => by
        have := congrArg Fin.val (hg hab)
        exact Fin.ext (by simpa using this)⟩
      refine ⟨1, ![g (c i), g (c j), g (c i)], Finset.univ.map d, fun a h => ?_, by simp,
        ⟨s (g (c j)), (hs _).inHull, (key (hs _).inHull).2 rfl⟩, fun h hh x hx w hw => ?_⟩
      · obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h
        have h₁ (l : Fin (2 * m + 2)) : d b ≠ g (c l) := fun h => by
          have := congrArg Fin.val (hg h)
          have := l.2
          simp [c] at *
          omega
        fin_cases a
        exacts [h₁ i hb, h₁ j hb, h₁ i hb]
      · obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hh
        obtain rfl := (key hx.1).1 hx.2
        refine (hs _).inLarge_of_isPrefix (hso _) (hw.trans (hmono _ _ ?_))
        exact Fin.mk_le_mk.2 (by have := j.2; simp; omega)

end P0103
