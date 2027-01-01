module

public import Formalized.P0050.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Ring

/-!
# P0050: potential, strong sets and paths

Let `G` be a graph with the properties `P0050.IsFamily`. So `G` is a disjoint union of finite
graphs, and the piece with the number `d` has no cycle of length at most `d`. Hence a small set of
vertices of high index does not contain a cycle: it induces a forest. This file contains the
combinatorics of finite sets of vertices of `G` that is needed to describe the types over a finite
set. The file `Formalized.P0050.Game` uses it for an Ehrenfeucht–Fraïssé game.

## Definitions

* `P0050.pot`: the *potential* `2|C| - 2e(C)` of a finite set `C` of vertices, where `e(C)` is the
  number of the edges between elements of `C`. For a forest this is twice the number of its trees.
* `P0050.Strong`: a finite set `A` is `r`-*strong* if the potential does not become smaller when at
  most `r` vertices are added to `A`.
* `P0050.Reach`: the paths that start at an element of `A` and then consist of new vertices.

## Main results

* `P0050.IsFamily.two_le_pot`: a small nonempty set of vertices of high index has potential at least
  `2`.
* `P0050.Strong.attach`: a new vertex `x` that is adjacent to an element `y` of a strong set `A` has
  no other neighbour in `A`, and `A ∪ {x}` is still strong, with a slightly smaller degree of
  strength.
* `P0050.IsFamily.free`: a vertex that is not reached from the strong set `A` by a short path has no
  neighbour in `A`, and adding it to `A` does not cost any strength.
* `P0050.IsFamily.exists_strong`: every finite set `B` lies in an `r`-strong set that contains all
  vertices of small index and at most `(2r + 1)|B|` other vertices.
-/

@[expose] public section

namespace P0050

noncomputable section

open scoped Classical

variable {M : Type*} {G : SimpleGraph M} {idx : M → ℕ} {A C J K Z : Finset M} {x y z : M}
  {D r s t : ℕ}

/-! ### The potential -/

/-- The number of neighbours of `x` in the finite set `C`. -/
def deg (G : SimpleGraph M) (C : Finset M) (x : M) : ℕ := (C.filter fun y => G.Adj x y).card

/-- The potential of a finite set of vertices: twice the number of vertices minus twice the number
of edges between them. (The sum of the degrees counts every edge at both of its ends.) -/
def pot (G : SimpleGraph M) (C : Finset M) : ℤ := 2 * C.card - ∑ x ∈ C, (deg G C x : ℤ)

/-- The empty set has potential `0`. -/
theorem pot_empty : pot G ∅ = 0 := by simp [pot]

/-- A vertex is not its own neighbour. -/
theorem deg_insert_self : deg G (insert x C) x = deg G C x := by
  simp [deg, Finset.filter_insert]

/-- The number of neighbours of `y` in a set to which the vertex `x` is added. -/
theorem deg_insert (hx : x ∉ C) :
    deg G (insert x C) y = deg G C y + if G.Adj y x then 1 else 0 := by
  rw [deg, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem fun hx' => hx (Finset.mem_of_mem_filter x hx'), deg]
  · rfl

/-- A vertex has at least as many neighbours in a larger set. -/
theorem deg_mono (h : C ⊆ Z) (x : M) : deg G C x ≤ deg G Z x :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- The potential of a set to which one vertex is added. -/
theorem pot_insert (hx : x ∉ C) : pot G (insert x C) = pot G C + 2 - 2 * deg G C x := by
  have h₁ : (deg G C x : ℤ) = ∑ y ∈ C, if G.Adj y x then (1 : ℤ) else 0 := by
    simp only [Finset.sum_boole, deg, G.adj_comm]
  have h₂ : ∑ y ∈ C, (deg G (insert x C) y : ℤ) = ∑ y ∈ C, (deg G C y : ℤ) + deg G C x := by
    rw [h₁, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [deg_insert hx]
    push_cast
    rfl
  rw [pot, pot, Finset.sum_insert hx, h₂, deg_insert_self, Finset.card_insert_of_notMem hx]
  push_cast
  ring

/-- If there are no edges between two disjoint sets, then the potential of their union is the sum of
their potentials. -/
theorem pot_union (hd : Disjoint C Z) (h : ∀ x ∈ C, ∀ y ∈ Z, ¬ G.Adj x y) :
    pot G (C ∪ Z) = pot G C + pot G Z := by
  have h₁ : ∀ x ∈ C, (deg G (C ∪ Z) x : ℤ) = deg G C x := fun x hx => by
    rw [deg, Finset.filter_union, Finset.filter_eq_empty_iff.2 (h x hx), Finset.union_empty, deg]
  have h₂ : ∀ x ∈ Z, (deg G (C ∪ Z) x : ℤ) = deg G Z x := fun x hx => by
    rw [deg, Finset.filter_union, Finset.filter_eq_empty_iff.2 fun y hy hxy =>
      h y hy x hx hxy.symm, Finset.empty_union, deg]
  rw [pot, pot, pot, Finset.sum_union hd, Finset.card_union_of_disjoint hd,
    Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂]
  push_cast
  ring

/-- The potential is at most twice the number of vertices. -/
theorem pot_le (C : Finset M) : pot G C ≤ 2 * C.card :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _)

/-! ### Small sets of high index have potential at least `2` -/

/-- A small nonempty set of vertices of high index contains a vertex with at most one neighbour in
the set. Otherwise there would be a walk in the set that never turns back at once, and by the
pigeonhole principle it would come back to one of its vertices after a small number of steps. -/
theorem IsFamily.exists_deg_le_one (h : IsFamily G idx) (hJ : J.Nonempty)
    (hD : ∀ x ∈ J, D ≤ idx x) (hc : J.card ≤ D) : ∃ x ∈ J, deg G J x ≤ 1 := by
  by_contra! hdeg
  have key : ∀ a b, b ∈ J → ∃ c ∈ J, G.Adj b c ∧ c ≠ a := fun a b hb => by
    obtain ⟨c, hcb, hca⟩ := Finset.exists_mem_ne (hdeg b hb) a
    rw [Finset.mem_filter] at hcb
    exact ⟨c, hcb.1, hcb.2, hca⟩
  choose! f hfJ hfadj hfne using key
  obtain ⟨x₀, hx₀⟩ := hJ
  -- the pairs of consecutive vertices of the walk
  let q : ℕ → M × M := fun n => Nat.rec (x₀, f x₀ x₀) (fun _ p => (p.2, f p.1 p.2)) n
  have hq : ∀ n, (q n).1 ∈ J ∧ (q n).2 ∈ J ∧ G.Adj (q n).1 (q n).2 := fun n => by
    induction n with
    | zero => exact ⟨hx₀, hfJ _ _ hx₀, hfadj _ _ hx₀⟩
    | succ n ih => exact ⟨ih.2.1, hfJ _ _ ih.2.1, hfadj _ _ ih.2.1⟩
  let w : ℕ → M := fun n => (q n).1
  have hwadj : ∀ n, G.Adj (w n) (w (n + 1)) := fun n => (hq n).2.2
  have hwne : ∀ n, w n ≠ w (n + 2) := fun n => (hfne (q n).1 (q n).2 (hq n).2.1).symm
  obtain ⟨i, j, hij, hj, hw⟩ : ∃ i j, i < j ∧ j ≤ J.card ∧ w i = w j := by
    obtain ⟨i, hi, j, hj, hne, hw⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (J.card + 1)) (t := J) (f := w) (by simp) fun n _ => (hq n).1
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i, j, hlt, by omega, hw⟩
    · exact ⟨j, i, hlt, by omega, hw.symm⟩
  have hidx : D ≤ idx (w i) := hD _ (hq i).1
  refine h.ne_of_walk (fun k => w (i + k)) (j - i) (by omega) ?_ (fun k _ => hwadj (i + k))
    (fun k _ => hwne (i + k)) ?_
  · change j - i ≤ idx (w i)
    omega
  · change w (i + (j - i)) = w i
    rw [Nat.add_sub_cancel' hij.le, hw]

/-- A small nonempty set of vertices of high index has potential at least `2`. -/
theorem IsFamily.two_le_pot (h : IsFamily G idx) (hJ : J.Nonempty) (hD : ∀ x ∈ J, D ≤ idx x)
    (hc : J.card ≤ D) : 2 ≤ pot G J := by
  induction J using Finset.strongInduction with
  | H J ih =>
    obtain ⟨x, hx, hdeg⟩ := h.exists_deg_le_one hJ hD hc
    have hle : deg G (J.erase x) x ≤ 1 := (deg_mono (Finset.erase_subset x J) x).trans hdeg
    rw [← Finset.insert_erase hx, pot_insert (Finset.notMem_erase x J)]
    rcases (J.erase x).eq_empty_or_nonempty with he | hne
    · rw [he, pot_empty]
      simp [deg]
    · have := ih _ (Finset.erase_ssubset hx) hne (fun y hy => hD y (Finset.mem_of_mem_erase hy))
        ((Finset.card_le_card (Finset.erase_subset x J)).trans hc)
      omega

/-- The potential of a small set of vertices of high index is not negative. -/
theorem IsFamily.pot_nonneg (h : IsFamily G idx) (hD : ∀ x ∈ J, D ≤ idx x) (hc : J.card ≤ D) :
    0 ≤ pot G J := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · exact pot_empty.ge
  · exact le_trans (by decide) (h.two_le_pot hJ hD hc)

/-! ### Strong sets -/

/-- The finite set `A` is `r`-*strong*: adding at most `r` vertices does not make the potential
smaller. -/
def Strong (G : SimpleGraph M) (r : ℕ) (A : Finset M) : Prop :=
  ∀ C : Finset M, A ⊆ C → (C \ A).card ≤ r → pot G A ≤ pot G C

/-- An `r`-strong set is `s`-strong for every `s ≤ r`. -/
theorem Strong.mono (h : Strong G r A) (hs : s ≤ r) : Strong G s A :=
  fun C hC hc => h C hC (hc.trans hs)

/-- If one vertex is added to `A`, then at most one vertex less is missing in `C`. -/
theorem card_sdiff_le_card_sdiff_insert (C A : Finset M) (x : M) :
    (C \ A).card ≤ (C \ insert x A).card + 1 := by
  refine (Finset.card_le_card fun z hz => ?_).trans (Finset.card_insert_le x (C \ insert x A))
  simp only [Finset.mem_sdiff, Finset.mem_insert] at hz ⊢
  tauto

/-- A new vertex that is adjacent to an element of a strong set has no other neighbour in the set,
and adding it costs only one degree of strength. -/
theorem Strong.attach (hA : Strong G (r + 1) A) (hx : x ∉ A) (hy : y ∈ A) (hyx : G.Adj y x) :
    (∀ z ∈ A, G.Adj z x → z = y) ∧ Strong G r (insert x A) := by
  have hsd : insert x A \ A = {x} := by
    rw [Finset.insert_sdiff_of_notMem _ hx, Finset.sdiff_self, insert_empty_eq]
  have h₁ : pot G A ≤ pot G (insert x A) :=
    hA _ (Finset.subset_insert x A) (by rw [hsd, Finset.card_singleton]; omega)
  have hym : y ∈ A.filter fun z => G.Adj x z := Finset.mem_filter.2 ⟨hy, hyx.symm⟩
  have hpos : 0 < deg G A x := Finset.card_pos.2 ⟨y, hym⟩
  rw [pot_insert hx] at h₁
  have hle : deg G A x ≤ 1 := by omega
  refine ⟨fun z hz hzx => Finset.card_le_one.1 hle z (Finset.mem_filter.2 ⟨hz, hzx.symm⟩) y hym,
    fun C hC hcard => ?_⟩
  have hpot : pot G (insert x A) = pot G A := by
    rw [pot_insert hx]
    omega
  rw [hpot]
  exact hA C ((Finset.subset_insert x A).trans hC)
    ((card_sdiff_le_card_sdiff_insert C A x).trans (by omega))

/-! ### Paths out of a finite set -/

/-- `Reach G A y t x C`: starting from `y`, one can add one after the other `t` new vertices to `A`,
each of them adjacent to the one before (the first one to `y`). The last one is `x`, and the set
that arises is `C`. (For `t = 0` we have `x = y` and `C = A`.) -/
inductive Reach (G : SimpleGraph M) (A : Finset M) (y : M) : ℕ → M → Finset M → Prop
  | zero : Reach G A y 0 y A
  | succ {t : ℕ} {x x' : M} {C : Finset M} (h : Reach G A y t x C) (hadj : G.Adj x x')
      (hx' : x' ∉ C) : Reach G A y (t + 1) x' (insert x' C)

/-- The set that arises from `A` contains `A`. -/
theorem Reach.subset (h : Reach G A y t x C) : A ⊆ C := by
  induction h with
  | zero => exact Finset.Subset.refl A
  | succ _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

/-- The end of a path that starts in `A` belongs to the set that arises. -/
theorem Reach.mem (h : Reach G A y t x C) (hy : y ∈ A) : x ∈ C := by
  cases h with
  | zero => exact hy
  | succ _ _ _ => exact Finset.mem_insert_self _ _

/-- The set that arises has `t` more elements than `A`. -/
theorem Reach.card (h : Reach G A y t x C) : C.card = A.card + t := by
  induction h with
  | zero => rfl
  | succ _ _ hx' ih => rw [Finset.card_insert_of_notMem hx', ih, Nat.add_assoc]

/-- Every new vertex on a path is itself reached. -/
theorem Reach.exists_of_mem (h : Reach G A y t x C) (hz : z ∈ C) (hzA : z ∉ A) :
    ∃ t' C', Reach G A y t' z C' ∧ C' ⊆ C := by
  induction h with
  | zero => exact absurd hz hzA
  | succ h hadj hx' ih =>
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ⟨_, _, h.succ hadj hx', Finset.Subset.refl _⟩
    · obtain ⟨t', C', hr, hC'⟩ := ih hz
      exact ⟨t', C', hr, hC'.trans (Finset.subset_insert _ _)⟩

/-- A path does not leave the piece of the graph in which it starts. -/
theorem IsFamily.idx_eq_of_reach (h : IsFamily G idx) (hr : Reach G A y t x C) :
    idx x = idx y := by
  induction hr with
  | zero => rfl
  | succ _ hadj _ ih => rw [← h.idx_eq hadj, ih]

/-! ### A vertex that is not reached is free -/

/-- Let `A` be `s`-strong and contain all vertices of index less than `D`. If `x` is not reached
from `A` by at most `s + 1` new vertices, then `x` has no neighbour in `A`, and `insert x A` is
`s`-strong.

For the second part, let `C` contain `insert x A` and at most `s` other vertices. Let `Z` be the set
of the elements of `C` outside `A` that are not reached from `A` inside `C`. Then `x` belongs to
`Z`, and there are no edges between `C \ Z` and `Z`. The set `C \ Z` arises from `A` by adding at
most `s` vertices, and `Z` is a small nonempty set of vertices of high index. So the potential of
`C` is at least the potential of `A` plus `2`, and this is the potential of `insert x A`. -/
theorem IsFamily.free (h : IsFamily G idx) (hA : Strong G s A) (hK : ∀ z, idx z < D → z ∈ A)
    (hsD : s + 1 ≤ D) (hx : x ∉ A) (hfree : ∀ y ∈ A, ∀ t ≤ s + 1, ∀ C, ¬ Reach G A y t x C) :
    (∀ y ∈ A, ¬ G.Adj y x) ∧ Strong G s (insert x A) := by
  have hadj : ∀ y ∈ A, ¬ G.Adj y x := fun y hy hyx =>
    hfree y hy 1 (by omega) _ (Reach.zero.succ hyx hx)
  refine ⟨hadj, fun C hC hcard => ?_⟩
  have hdeg : deg G A x = 0 := Finset.card_eq_zero.2
    (Finset.filter_eq_empty_iff.2 fun y hy hxy => hadj y hy hxy.symm)
  have hAC : A ⊆ C := (Finset.subset_insert x A).trans hC
  have hW : (C \ A).card ≤ s + 1 :=
    (card_sdiff_le_card_sdiff_insert C A x).trans (by omega)
  have hCcard : (C \ A).card + A.card = C.card := Finset.card_sdiff_add_card_eq_card hAC
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset M, ∀ z, z ∈ Z ↔
      (z ∈ C ∧ z ∉ A) ∧ ¬ ∃ y ∈ A, ∃ t C', Reach G A y t z C' ∧ C' ⊆ C :=
    ⟨(C \ A).filter fun z => ¬ ∃ y ∈ A, ∃ t C', Reach G A y t z C' ∧ C' ⊆ C, fun z => by
      rw [Finset.mem_filter, Finset.mem_sdiff]⟩
  have hZC : Z ⊆ C := fun z hz => ((hZ z).1 hz).1.1
  have hxZ : x ∈ Z := by
    refine (hZ x).2 ⟨⟨hC (Finset.mem_insert_self x A), hx⟩, ?_⟩
    rintro ⟨y, hy, t, C', hr, hC'⟩
    have h₁ := hr.card
    have h₂ := Finset.card_le_card hC'
    exact hfree y hy t (by omega) C' hr
  -- there are no edges between `C \ Z` and `Z`
  have hno : ∀ v ∈ C \ Z, ∀ z ∈ Z, ¬ G.Adj v z := by
    intro v hv z hz hvz
    obtain ⟨hvC, hvZ⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨⟨hzC, hzA⟩, hzr⟩ := (hZ z).1 hz
    by_cases hvA : v ∈ A
    · exact hzr ⟨v, hvA, _, _, Reach.zero.succ hvz hzA, Finset.insert_subset hzC hAC⟩
    · obtain ⟨y, hy, t, C', hr, hC'⟩ : ∃ y ∈ A, ∃ t C', Reach G A y t v C' ∧ C' ⊆ C := by
        by_contra hvr
        exact hvZ ((hZ v).2 ⟨⟨hvC, hvA⟩, hvr⟩)
      by_cases hzC' : z ∈ C'
      · obtain ⟨t', C'', hr', hC''⟩ := hr.exists_of_mem hzC' hzA
        exact hzr ⟨y, hy, t', C'', hr', hC''.trans hC'⟩
      · exact hzr ⟨y, hy, _, _, hr.succ hvz hzC', Finset.insert_subset hzC hC'⟩
  have hpot : pot G C = pot G (C \ Z) + pot G Z := by
    rw [← pot_union Finset.sdiff_disjoint hno, Finset.sdiff_union_of_subset hZC]
  -- `C \ Z` arises from `A` by adding at most `s` vertices
  have h₁ : pot G A ≤ pot G (C \ Z) := by
    refine hA _ (fun a ha => Finset.mem_sdiff.2 ⟨hAC ha, fun haZ => ((hZ a).1 haZ).1.2 ha⟩) ?_
    refine (Finset.card_le_card fun z hz => ?_).trans hcard
    obtain ⟨hzCZ, hzA⟩ := Finset.mem_sdiff.1 hz
    obtain ⟨hzC, hzZ⟩ := Finset.mem_sdiff.1 hzCZ
    refine Finset.mem_sdiff.2 ⟨hzC, fun hz' => ?_⟩
    rcases Finset.mem_insert.1 hz' with rfl | hz'
    · exact hzZ hxZ
    · exact hzA hz'
  -- `Z` is a small nonempty set of vertices of high index
  have h₂ : 2 ≤ pot G Z := by
    refine h.two_le_pot ⟨x, hxZ⟩ (D := D) (fun z hz => ?_) ?_
    · by_contra hlt
      exact ((hZ z).1 hz).1.2 (hK z (not_le.1 hlt))
    · refine le_trans (Finset.card_le_card fun z hz => ?_) (hW.trans hsD)
      exact Finset.mem_sdiff.2 ((hZ z).1 hz).1
  rw [pot_insert hx, hdeg, hpot]
  push_cast
  omega

/-! ### Every finite set lies in a strong set that is not much larger -/

/-- There are only finitely many vertices of index less than `D`. -/
theorem IsFamily.exists_finset_idx_lt (h : IsFamily G idx) (D : ℕ) :
    ∃ K : Finset M, ∀ x, x ∈ K ↔ idx x < D := by
  have hfin : {x | idx x < D}.Finite := by
    refine ((Set.finite_lt_nat D).biUnion fun d _ => h.finite_idx d).subset fun x hx => ?_
    exact Set.mem_biUnion (x := idx x) hx rfl
  exact ⟨hfin.toFinset, fun x => hfin.mem_toFinset⟩

/-- There are no edges between the vertices of index less than `D` and the other vertices. So the
potential of a set is the sum of the potentials of these two parts. -/
theorem IsFamily.pot_union_of_disjoint (h : IsFamily G idx) (hK : ∀ x, x ∈ K ↔ idx x < D)
    (hd : Disjoint K J) : pot G (K ∪ J) = pot G K + pot G J :=
  pot_union hd fun x hx y hy hxy =>
    Finset.disjoint_left.1 hd ((hK y).2 (h.idx_eq hxy ▸ (hK x).1 hx)) hy

/-- One step towards a strong set. Let `K` be the set of all vertices of index less than `D`. If
`K ∪ J` is not `r`-strong, then `J` can be enlarged by at most `r` vertices of index at least `D`
such that its potential becomes smaller, but not negative. -/
theorem IsFamily.strong_or_exists (h : IsFamily G idx) (hK : ∀ x, x ∈ K ↔ idx x < D)
    (hd : Disjoint K J) (hJ : J.card + r ≤ D) : Strong G r (K ∪ J) ∨
      ∃ J₁, J ⊆ J₁ ∧ Disjoint K J₁ ∧ J₁.card ≤ J.card + r ∧ 0 ≤ pot G J₁ ∧ pot G J₁ < pot G J := by
  refine or_iff_not_imp_left.2 fun hs => ?_
  obtain ⟨C, hC, hcard, hlt⟩ : ∃ C, K ∪ J ⊆ C ∧ (C \ (K ∪ J)).card ≤ r ∧
      pot G C < pot G (K ∪ J) := by
    by_contra! hs'
    exact hs hs'
  have hU : K ∪ C \ K = C := Finset.union_sdiff_of_subset (Finset.union_subset_left hC)
  have hd₁ : Disjoint K (C \ K) := Finset.disjoint_sdiff
  have hc₁ : (C \ K).card ≤ J.card + r := by
    have hsub : C \ K ⊆ J ∪ C \ (K ∪ J) := fun z hz => by
      simp only [Finset.mem_sdiff, Finset.mem_union] at hz ⊢
      tauto
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  refine ⟨C \ K, fun z hz => ?_, hd₁, hc₁, h.pot_nonneg (D := D) (fun z hz => ?_)
    (hc₁.trans hJ), ?_⟩
  · exact Finset.mem_sdiff.2 ⟨hC (Finset.mem_union_right K hz), Finset.disjoint_right.1 hd hz⟩
  · exact not_lt.1 fun hzD => (Finset.mem_sdiff.1 hz).2 ((hK z).2 hzD)
  · have h₁ := h.pot_union_of_disjoint hK hd
    have h₂ := h.pot_union_of_disjoint hK hd₁
    rw [hU] at h₂
    omega

/-- The induction for `IsFamily.exists_strong`. Let `K` be the set of all vertices of index less
than `D`. If the potential of `J` is at most `n`, then after at most `n` steps in which at most `r`
vertices are added, `J` has become a set `J'` such that `K ∪ J'` is `r`-strong. -/
theorem IsFamily.exists_strong_aux (h : IsFamily G idx) (hK : ∀ x, x ∈ K ↔ idx x < D) (r : ℕ) :
    ∀ (n : ℕ) (J : Finset M), Disjoint K J → pot G J ≤ n → J.card + r * n + r ≤ D →
      ∃ J', J ⊆ J' ∧ Disjoint K J' ∧ Strong G r (K ∪ J') ∧ J'.card ≤ J.card + r * n := by
  intro n
  induction n with
  | zero =>
    intro J hd hpot hD
    rcases h.strong_or_exists hK hd (r := r) (by omega) with hs | ⟨J₁, -, -, -, h₀, hlt⟩
    · exact ⟨J, Finset.Subset.refl J, hd, hs, Nat.le_add_right _ _⟩
    · push_cast at hpot
      omega
  | succ n ih =>
    intro J hd hpot hD
    rw [Nat.mul_succ] at hD ⊢
    rcases h.strong_or_exists hK hd (r := r) (by omega) with hs | ⟨J₁, hJ₁, hd₁, hc₁, h₀, hlt⟩
    · exact ⟨J, Finset.Subset.refl J, hd, hs, Nat.le_add_right _ _⟩
    · push_cast at hpot
      obtain ⟨J', hJ', hd', hs', hc'⟩ := ih J₁ hd₁ (by omega) (by omega)
      exact ⟨J', hJ₁.trans hJ', hd', hs', by omega⟩

/-- Let `K` be the set of all vertices of index less than `D`, where `D` is large enough. Every
finite set `B` with at most `β` elements outside `K` lies in an `r`-strong set `A` that contains `K`
and at most `(2r + 1)β` other vertices. -/
theorem IsFamily.exists_strong (h : IsFamily G idx) (hK : ∀ x, x ∈ K ↔ idx x < D) (r β : ℕ)
    (B : Finset M) (hB : (B \ K).card ≤ β) (hD : (2 * r + 1) * β + r ≤ D) :
    ∃ A, K ⊆ A ∧ B ⊆ A ∧ Strong G r A ∧ (A \ K).card ≤ (2 * r + 1) * β := by
  have hβ : (2 * r + 1) * β = β + r * (2 * β) := by ring
  have hpot : pot G (B \ K) ≤ (2 * β : ℕ) := (pot_le _).trans (by push_cast; omega)
  obtain ⟨J', hJ', hd, hs, hc⟩ :=
    h.exists_strong_aux hK r (2 * β) (B \ K) Finset.disjoint_sdiff hpot (by omega)
  refine ⟨K ∪ J', Finset.subset_union_left, fun z hz => ?_, hs, ?_⟩
  · by_cases hzK : z ∈ K
    · exact Finset.mem_union_left _ hzK
    · exact Finset.mem_union_right _ (hJ' (Finset.mem_sdiff.2 ⟨hz, hzK⟩))
  · rw [Finset.union_sdiff_cancel_left hd]
    omega

end

end P0050
