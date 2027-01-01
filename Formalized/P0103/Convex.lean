module

public import Formalized.P0103.Hulls
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Lattice.Nat

/-!
# Subtrees of the Cayley graph of a free group

A set `A` of elements of a free group is *convex* (`P0103.IsConvex`) if it contains the path
between any two of its elements. So the nonempty convex sets are the subtrees of the Cayley graph.

* `P0103.Between.or`: a path from `a` to `x` is contained in the union of the paths from `a` to `b`
  and from `b` to `x`.
* `P0103.IsConvex.exists_forall_isPrefix`: a nonempty convex set contains an element that is a
  prefix of all its elements.
* `P0103.exists_forall_mem_of_isConvex`: finitely many convex sets have a common element if any two
  of them have one.
* `P0103.IsConvex.exists_bridge`: if `A` and `B` are disjoint nonempty convex sets, then there is a
  point `q` that lies on all paths from `A` to `B` and is a prefix of an element of `A` and of an
  element of `B`.
* `P0103.isConvex_hull`, `P0103.isConvex_hull_union`: the hull of a parameter `y = (v, D)` is
  convex, and also its union with the set `D (outer r v)`.
-/

@[expose] public section

open FreeGroup

namespace P0103

variable {V : Type*} [DecidableEq V] {a b s t w x : FreeGroup V} {A B : Set (FreeGroup V)}

/-! ### Paths -/

theorem Between.symm (h : Between a w x) : Between x w a := by
  rw [between_iff] at h ⊢
  rw [lcp_comm x a, lcp_comm x w, lcp_comm w a]
  omega

theorem isPrefix_iff_between : IsPrefix x a ↔ Between 1 x a := by
  have h₁ (b : FreeGroup V) : lcp 1 b = 0 := Nat.eq_zero_of_le_zero (lcp_le_left 1 b)
  rw [isPrefix_iff, between_iff, h₁, h₁]
  omega

theorem between_iff_isPrefix : Between a w x ↔ IsPrefix (a⁻¹ * w) (a⁻¹ * x) := by
  rw [isPrefix_iff_between, ← between_mul_left a⁻¹, inv_mul_cancel]

/-- A path from `a` to `x` is contained in the union of a path from `a` to `b` and a path from `b`
to `x`. -/
theorem Between.or (h : Between a w x) (b : FreeGroup V) : Between a w b ∨ Between b w x := by
  -- we may assume that `w = 1`
  have key (a x : FreeGroup V) : Between a w x ↔ lcp (w⁻¹ * a) (w⁻¹ * x) = 0 := by
    have h₁ (b : FreeGroup V) : lcp 1 b = 0 := Nat.eq_zero_of_le_zero (lcp_le_left 1 b)
    rw [← between_mul_left w⁻¹, inv_mul_cancel, between_iff, lcp_comm _ 1, h₁, h₁, norm_one]
    omega
  rw [key] at h ⊢
  rw [key]
  have := min_lcp_le (w⁻¹ * a) (w⁻¹ * b) (w⁻¹ * x)
  omega

/-- The letters between `a` and `w` occur between `a` and `x` if `w` is on the path from `a` to
`x`. -/
theorem Between.letters_subset (h : Between a w x) : letters (a⁻¹ * w) ⊆ letters (a⁻¹ * x) :=
  (between_iff_isPrefix.1 h).letters_eq ▸ Set.subset_union_left

theorem IsPrefix.between (h : IsPrefix s x) (h' : IsPrefix x a) : Between s x a := by
  rw [between_iff, isPrefix_iff.1 h, isPrefix_iff.1 h', isPrefix_iff.1 (h.trans h')]
  omega

/-- The common prefix of two elements is on the path between them. -/
theorem between_of_norm_eq_lcp (h₁ : IsPrefix w a) (h₂ : IsPrefix w b) (h : w.norm = lcp a b) :
    Between a w b := by
  rw [between_iff, lcp_comm a w, isPrefix_iff.1 h₁, isPrefix_iff.1 h₂]
  omega

/-- Let `s` and `t` be incomparable prefixes of `a` and `b`. Then the common prefix of `a` and `b`
is that of `s` and `t`. -/
theorem lcp_eq_of_isPrefix (hs : IsPrefix s a) (ht : IsPrefix t b) (hst : ¬ IsPrefix s t)
    (hts : ¬ IsPrefix t s) : lcp a b = lcp s t := by
  rw [isPrefix_iff] at hs ht hst hts
  have h₁ := lcp_le_left s t
  have h₂ := lcp_le_right s t
  have h₃ := min_lcp_le a s t
  have h₄ := min_lcp_le s a t
  have h₅ := min_lcp_le a t b
  have h₆ := min_lcp_le a b t
  rw [lcp_comm t s] at hts
  rw [lcp_comm a s] at h₃
  rw [lcp_comm b t] at h₆
  omega

/-! ### Convex sets -/

/-- The set `A` contains the path between any two of its elements. -/
def IsConvex (A : Set (FreeGroup V)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ w, Between a w b → w ∈ A

theorem IsConvex.inter (hA : IsConvex A) (hB : IsConvex B) : IsConvex (A ∩ B) :=
  fun a ha b hb w h => ⟨hA a ha.1 b hb.1 w h, hB a ha.2 b hb.2 w h⟩

/-- Every nonempty convex set contains an element that is a prefix of all its elements. -/
theorem IsConvex.exists_forall_isPrefix (hA : IsConvex A) (hne : A.Nonempty) :
    ∃ s ∈ A, ∀ a ∈ A, IsPrefix s a := by
  obtain ⟨s, hs, hmin⟩ := (measure (norm : FreeGroup V → ℕ)).wf.has_min A hne
  refine ⟨s, hs, fun a ha => ?_⟩
  obtain ⟨m, hms, hma, hm⟩ := exists_isPrefix_lcp s a
  have h₁ := hmin m (hA s hs a ha m (between_of_norm_eq_lcp hms hma hm))
  have h₂ : ¬ m.norm < s.norm := h₁
  have h₃ : m = s := hms.antisymm ((IsPrefix.refl s).of_norm_le hms (not_lt.1 h₂))
  exact h₃ ▸ hma

/-- **Convex sets have the Helly property.** If any two of finitely many convex sets have a common
element, then all of them have a common element. -/
theorem exists_forall_mem_of_isConvex {K : Type*} [Finite K] {A : K → Set (FreeGroup V)}
    (hA : ∀ k, IsConvex (A k)) (h : ∀ k l, (A k ∩ A l).Nonempty) : ∃ q, ∀ k, q ∈ A k := by
  cases isEmpty_or_nonempty K
  · exact ⟨1, fun k => isEmptyElim k⟩
  choose s hs hsa using fun k =>
    (hA k).exists_forall_isPrefix ((h k k).mono Set.inter_subset_left)
  obtain ⟨l, hl⟩ := Finite.exists_max fun k => (s k).norm
  refine ⟨s l, fun k => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h k l
  exact hA k _ (hs k) _ hx _
    (((hsa k x hx).of_norm_le (hsa l x hx') (hl k)).between (hsa l x hx'))

/-- One case of `P0103.IsConvex.exists_bridge`: the shortest element of `A` is a prefix of the
shortest element of `B`. Then the point is the longest prefix of the second one that belongs to
`A`. -/
theorem IsConvex.exists_bridge_of_isPrefix (hA : IsConvex A) (hAB : ∀ x ∈ A, x ∉ B) (hs : s ∈ A)
    (hsa : ∀ a ∈ A, IsPrefix s a) (ht : t ∈ B) (htb : ∀ b ∈ B, IsPrefix t b)
    (hst : IsPrefix s t) :
    ∃ q ∈ A, IsPrefix q t ∧ ∀ a ∈ A, ∀ b ∈ B, Between a q b := by
  let S : Set ℕ := {n | ∃ x ∈ A, IsPrefix x t ∧ x.norm = n}
  have hS : BddAbove S := ⟨t.norm, fun n ⟨x, _, hx, hn⟩ => hn ▸ hx.norm_le⟩
  obtain ⟨q, hq, hqt, hqn⟩ := Nat.sSup_mem (s := S) ⟨_, s, hs, hst, rfl⟩ hS
  refine ⟨q, hq, hqt, fun a ha b hb => ?_⟩
  -- the common prefix `e` of `a` and `t` belongs to `A`
  obtain ⟨e, hea, het, he⟩ := exists_isPrefix_lcp a t
  have hse : IsPrefix s e := (hsa a ha).of_norm_le hea (by
    have h₁ := min_lcp_le s a t
    have h₂ := min_lcp_le a s t
    have h₃ := isPrefix_iff.1 (hsa a ha)
    have h₄ := isPrefix_iff.1 hst
    rw [lcp_comm a s] at h₂
    omega)
  have heq : e.norm ≤ q.norm := hqn ▸ le_csSup hS ⟨e, hA s hs a ha e (hse.between hea), het, rfl⟩
  have hta : lcp a t < t.norm := by
    refine lt_of_le_of_ne (lcp_le_right a t) fun h => ?_
    have h₁ : IsPrefix t a := by rwa [isPrefix_iff, lcp_comm]
    exact hAB t (hA s hs a ha t (hst.between h₁)) ht
  have h₁ := isPrefix_iff.1 (htb b hb)
  have h₂ := isPrefix_iff.1 hqt
  have h₃ := isPrefix_iff.1 (hqt.trans (htb b hb))
  have h₄ := min_lcp_le a t b
  have h₅ := min_lcp_le a b t
  have h₆ := min_lcp_le a t q
  have h₇ := min_lcp_le a q t
  have h₈ := lcp_le_right a q
  rw [lcp_comm b t] at h₅
  rw [lcp_comm t q] at h₆
  rw [between_iff]
  omega

/-- **The bridge between two disjoint subtrees.** Let `A` and `B` be nonempty convex sets without a
common element. Then there is a point `q` that lies on all paths from elements of `A` to elements of
`B`, and that is a prefix of an element of `A` and of an element of `B`. -/
theorem IsConvex.exists_bridge (hA : IsConvex A) (hB : IsConvex B) (hAne : A.Nonempty)
    (hBne : B.Nonempty) (hAB : ∀ x ∈ A, x ∉ B) :
    ∃ q, (∀ a ∈ A, ∀ b ∈ B, Between a q b) ∧ (∃ a ∈ A, IsPrefix q a) ∧ ∃ b ∈ B, IsPrefix q b := by
  obtain ⟨s, hs, hsa⟩ := hA.exists_forall_isPrefix hAne
  obtain ⟨t, ht, htb⟩ := hB.exists_forall_isPrefix hBne
  by_cases hst : IsPrefix s t
  · obtain ⟨q, hq, hqt, h⟩ := hA.exists_bridge_of_isPrefix hAB hs hsa ht htb hst
    exact ⟨q, h, ⟨q, hq, .refl q⟩, t, ht, hqt⟩
  by_cases hts : IsPrefix t s
  · obtain ⟨q, hq, hqs, h⟩ := hB.exists_bridge_of_isPrefix (fun x hx hx' => hAB x hx' hx) ht htb hs
      hsa hts
    exact ⟨q, fun a ha b hb => (h b hb a ha).symm, ⟨s, hs, hqs⟩, q, hq, .refl q⟩
  · obtain ⟨q, hqs, hqt, hq⟩ := exists_isPrefix_lcp s t
    refine ⟨q, fun a ha b hb => between_of_norm_eq_lcp (hqs.trans (hsa a ha))
      (hqt.trans (htb b hb)) ?_, ⟨s, hs, hqs⟩, t, ht, hqt⟩
    rw [hq, lcp_eq_of_isPrefix (hsa a ha) (htb b hb) hst hts]

/-! ### Convex sets of parameters -/

variable {r : V → V → Prop} {y : Par r}

/-- Hulls are convex. -/
theorem isConvex_hull (y : Par r) : IsConvex {x | InHull x y} := by
  intro a ha b hb w h
  have h₁ := (inHull_iff_of_inHull ha).1 hb
  rw [mem_inner_iff] at h₁
  exact (inHull_iff_of_inHull ha).2 (mem_inner_iff.2 (h.letters_subset.trans h₁))

/-- For every point of the set `D (outer r v)` of a parameter `y = (v, D)` there is a point of `D`
such that the path between them lies in this set. -/
theorem InLarge.exists_forall_between (h : InLarge x y) :
    ∃ d, InCoset d y ∧ ∀ w, Between d w x → InLarge w y := by
  obtain ⟨d, hd, h⟩ := h
  refine ⟨d, hd, fun w hw => ⟨d, hd, ?_⟩⟩
  rw [mem_outer_iff] at h ⊢
  exact hw.letters_subset.trans h

/-- The union of the hull of a parameter `y = (v, D)` and the set `D (outer r v)` is convex. -/
theorem isConvex_hull_union (y : Par r) : IsConvex {x | InHull x y ∨ InLarge x y} := by
  -- every point is joined to a point of the hull by a path in the union
  have key {x} (hx : InHull x y ∨ InLarge x y) :
      ∃ d, InHull d y ∧ ∀ w, Between d w x → InHull w y ∨ InLarge w y := by
    rcases hx with hx | hx
    · exact ⟨x, hx, fun w hw => .inl (isConvex_hull y x hx x hx w hw)⟩
    · obtain ⟨d, hd, h⟩ := hx.exists_forall_between
      exact ⟨d, hd.inHull, fun w hw => .inr (h w hw)⟩
  intro a ha b hb w h
  obtain ⟨d, hd, hda⟩ := key ha
  obtain ⟨e, he, heb⟩ := key hb
  rcases h.or d with h | h
  · exact hda w h.symm
  · rcases h.or e with h | h
    · exact .inl (isConvex_hull y d hd e he w h)
    · exact heb w h

end P0103
