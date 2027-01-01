module

public import Formalized.Common.VCMinimal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# P0077: directed families of sets

A family of subsets of a set `X` is *directed* (`P0077.IsDirected`) if any two of its members are
nested or disjoint. The *atoms* of a family `𝓛` are the classes of the equivalence relation
`P0077.SameAtom 𝓛`: two points are equivalent if no member of `𝓛` separates them. A set is a Boolean
combination of members of a finite family if and only if it is a union of atoms of the family
(`P0077.IsUnionOfAtoms`). Only one direction is needed here
(`P0077.exists_isUnionOfAtoms_of_mem_closure`).

A set `D` *cuts* an atom if the atom contains a point of `D` and a point outside of `D`. The main
result of this file is that a member of a directed family can cut only boundedly many pairwise
disjoint atoms that belong to small subsets of the family.

* `P0077.card_le_two_pow_of_cover`: suppose that for every point `p` of a finite set, all the other
  points of the set are covered by at most `q` members of a directed family that do not contain `p`.
  Then the set has at most `2 ^ q` points.
* `P0077.card_le_of_cut`: a member of a directed family cuts at most `2 ^ q` pairwise disjoint atoms
  that belong to subsets of the family with at most `q` members.
* `P0077.card_le_of_not_crosses`: a version for families in which no two members are independent
  (`Set.Crosses`). Such a family becomes directed if the members that contain a fixed point are
  replaced by their complements (`P0077.isDirected_image_separatedFrom`), and this does not change
  the atoms (`P0077.sameAtom_image_separatedFrom`).
-/

@[expose] public section

namespace P0077

variable {X : Type*}

/-- A family of sets is *directed* if any two members are nested or disjoint. -/
def IsDirected (𝓘 : Set (Set X)) : Prop :=
  ∀ A ∈ 𝓘, ∀ B ∈ 𝓘, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- No member of the family `𝓛` separates the points `x` and `y`. The classes of this equivalence
relation are the *atoms* of `𝓛`. -/
def SameAtom (𝓛 : Set (Set X)) (x y : X) : Prop := ∀ A ∈ 𝓛, x ∈ A ↔ y ∈ A

/-- The set `B` is a union of atoms of the family `𝓛`. -/
def IsUnionOfAtoms (𝓛 : Set (Set X)) (B : Set X) : Prop :=
  ∀ ⦃x y⦄, SameAtom 𝓛 x y → x ∈ B → y ∈ B

theorem SameAtom.refl (𝓛 : Set (Set X)) (x : X) : SameAtom 𝓛 x x := fun _ _ => Iff.rfl

theorem SameAtom.symm {𝓛 : Set (Set X)} {x y : X} (h : SameAtom 𝓛 x y) : SameAtom 𝓛 y x :=
  fun A hA => (h A hA).symm

theorem SameAtom.trans {𝓛 : Set (Set X)} {x y z : X} (h : SameAtom 𝓛 x y) (h' : SameAtom 𝓛 y z) :
    SameAtom 𝓛 x z := fun A hA => (h A hA).trans (h' A hA)

theorem SameAtom.mono {𝓛 𝓛' : Set (Set X)} {x y : X} (h : SameAtom 𝓛' x y) (h𝓛 : 𝓛 ⊆ 𝓛') :
    SameAtom 𝓛 x y := fun A hA => h A (h𝓛 hA)

theorem sameAtom_range {J : Type*} {A : J → Set X} {x y : X} :
    SameAtom (Set.range A) x y ↔ ∀ j, x ∈ A j ↔ y ∈ A j := Set.forall_mem_range

theorem IsUnionOfAtoms.mono {𝓛 𝓛' : Set (Set X)} {B : Set X} (h : IsUnionOfAtoms 𝓛 B)
    (h𝓛 : 𝓛 ⊆ 𝓛') : IsUnionOfAtoms 𝓛' B := fun _ _ hxy hx => h (hxy.mono h𝓛) hx

/-- A Boolean combination of members of a family is a union of atoms of a finite subset of the
family. -/
theorem exists_isUnionOfAtoms_of_mem_closure {𝓢 : Set (Set X)} {B : Set X}
    (hB : B ∈ BooleanSubalgebra.closure 𝓢) :
    ∃ 𝓛 : Finset (Set X), (𝓛 : Set (Set X)) ⊆ 𝓢 ∧ IsUnionOfAtoms (𝓛 : Set (Set X)) B := by
  classical
  induction hB using BooleanSubalgebra.closure_bot_sup_induction with
  | mem A hA =>
    exact ⟨{A}, by simpa using hA, fun x y hxy hx => (hxy A (by simp)).1 hx⟩
  | bot => exact ⟨∅, by simp, fun x y _ hx => hx.elim⟩
  | sup A _ A' _ h h' =>
    obtain ⟨𝓛, h𝓛, h⟩ := h
    obtain ⟨𝓛', h𝓛', h'⟩ := h'
    refine ⟨𝓛 ∪ 𝓛', by simp [h𝓛, h𝓛'], fun x y hxy hx => ?_⟩
    exact hx.imp (h (hxy.mono (by simp))) (h' (hxy.mono (by simp)))
  | compl A _ h =>
    obtain ⟨𝓛, h𝓛, h⟩ := h
    exact ⟨𝓛, h𝓛, fun x y hxy hx hy => hx (h hxy.symm hy)⟩

/-- A family of `|J|` sets has at most `2 ^ 2 ^ |J|` unions of atoms. -/
theorem card_le_of_isUnionOfAtoms {J : Type*} [Finite J] {A : J → Set X} (t : Finset (Set X))
    (ht : ∀ S ∈ t, IsUnionOfAtoms (Set.range A) S) : t.card ≤ 2 ^ 2 ^ Nat.card J := by
  classical
  have := Fintype.ofFinite J
  -- The atom of `x` is determined by the set `τ x` of the indices of the sets that contain `x`.
  let τ : X → Set J := fun x => {j | x ∈ A j}
  have hτ : ∀ {x y}, τ x = τ y → SameAtom (Set.range A) x y := fun h =>
    sameAtom_range.2 fun j => Set.ext_iff.1 h j
  have hsub : ∀ S, ∀ S' ∈ t, τ '' S = τ '' S' → S ⊆ S' := fun S S' hS' h x hx => by
    obtain ⟨y, hy, hyx⟩ : τ x ∈ τ '' S' := h ▸ Set.mem_image_of_mem τ hx
    exact ht S' hS' (hτ hyx) hy
  have hinj : Set.InjOn (τ '' ·) (t : Set (Set X)) := fun S hS S' hS' h =>
    (hsub S S' hS' h).antisymm (hsub S' S hS h.symm)
  calc t.card = (t.image (τ '' ·)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Set (Set J)) := Finset.card_le_univ _
    _ = 2 ^ 2 ^ Nat.card J := by rw [Fintype.card_set, Fintype.card_set, Nat.card_eq_fintype_card]

/-- Let `x k` be a point for every `k` in the finite set `s`. Suppose that for every `k` there are
at most `q` members of the directed family `𝓘` that do not contain `x k` and that together contain
all the points `x l` with `l ≠ k`. Then `s` has at most `2 ^ q` elements. The proof is by induction
on `q`: if `A` is one of the given sets that contains as many of the points as possible, then for
the points in `A`, and also for the points outside of `A`, one set can be omitted for each `k`. -/
theorem card_le_two_pow_of_cover {𝓘 : Set (Set X)} (h𝓘 : IsDirected 𝓘) {ι : Type*} (x : ι → X)
    (q : ℕ) (s : Finset ι) (𝓖 : ι → Finset (Set X)) (h𝓖 : ∀ k ∈ s, (𝓖 k : Set (Set X)) ⊆ 𝓘)
    (hq : ∀ k ∈ s, (𝓖 k).card ≤ q) (hnot : ∀ k ∈ s, ∀ A ∈ 𝓖 k, x k ∉ A)
    (hcover : ∀ k ∈ s, ∀ l ∈ s, l ≠ k → ∃ A ∈ 𝓖 k, x l ∈ A) : s.card ≤ 2 ^ q := by
  classical
  induction q generalizing s 𝓖 with
  | zero =>
    rw [pow_zero, Finset.card_le_one]
    intro k hk l hl
    by_contra hkl
    obtain ⟨A, hA, -⟩ := hcover k hk l hl (Ne.symm hkl)
    exact Finset.card_ne_zero_of_mem hA (Nat.le_zero.1 (hq k hk))
  | succ q ih =>
    -- One set can be omitted for a part of `s` if it contains no points of this part.
    have key : ∀ t ⊆ s, (∀ k ∈ t, ∃ B ∈ 𝓖 k, ∀ l ∈ t, x l ∉ B) → t.card ≤ 2 ^ q := by
      intro t ht h
      choose! B hB hB' using h
      refine ih t (fun k => (𝓖 k).erase (B k)) (fun k hk A hA => ?_) (fun k hk => ?_)
        (fun k hk A hA => ?_) (fun k hk l hl hlk => ?_)
      · exact h𝓖 k (ht hk) (Finset.mem_of_mem_erase hA)
      · rw [Finset.card_erase_of_mem (hB k hk)]
        exact Nat.sub_le_of_le_add (hq k (ht hk))
      · exact hnot k (ht hk) A (Finset.mem_of_mem_erase hA)
      · obtain ⟨A, hA, hlA⟩ := hcover k (ht hk) l (ht hl) hlk
        exact ⟨A, Finset.mem_erase.2 ⟨fun h => hB' k hk l hl (h ▸ hlA), hA⟩, hlA⟩
    rcases Nat.lt_or_ge 1 s.card with hs | hs
    swap
    · exact hs.trans Nat.one_le_two_pow
    -- Among the given sets, let `A` be one that contains as many of the points as possible.
    obtain ⟨k₀, hk₀, l₀, hl₀, hkl⟩ := Finset.one_lt_card.1 hs
    obtain ⟨A₀, hA₀, hlA₀⟩ := hcover k₀ hk₀ l₀ hl₀ (Ne.symm hkl)
    obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image (s.biUnion 𝓖)
      (fun A => (s.filter fun l => x l ∈ A).card) ⟨A₀, Finset.mem_biUnion.2 ⟨k₀, hk₀, hA₀⟩⟩
    obtain ⟨p, hp, hpA⟩ := Finset.mem_biUnion.1 hA
    obtain ⟨r, hr⟩ : (s.filter fun l => x l ∈ A).Nonempty := by
      rw [← Finset.card_pos]
      refine lt_of_lt_of_le ?_ (hmax A₀ (Finset.mem_biUnion.2 ⟨k₀, hk₀, hA₀⟩))
      exact Finset.card_pos.2 ⟨l₀, Finset.mem_filter.2 ⟨hl₀, hlA₀⟩⟩
    obtain ⟨hr, hrA⟩ := Finset.mem_filter.1 hr
    have hpx : x p ∉ A := hnot p hp A hpA
    -- The points inside `A` and the points outside of `A` are at most `2 ^ q` each.
    have h₁ : (s.filter fun l => x l ∈ A).card ≤ 2 ^ q := by
      refine key _ (Finset.filter_subset _ _) fun k hk => ?_
      obtain ⟨hk, hkA⟩ := Finset.mem_filter.1 hk
      obtain ⟨B, hB, hpB⟩ := hcover k hk p hp fun h => hpx (h ▸ hkA)
      refine ⟨B, hB, fun l hl hlB => ?_⟩
      rcases h𝓘 A (h𝓖 p hp hpA) B (h𝓖 k hk hB) with h | h | h
      · exact hnot k hk B hB (h hkA)
      · exact hpx (h hpB)
      · exact Set.disjoint_left.1 h (Finset.mem_filter.1 hl).2 hlB
    have h₂ : (s.filter fun l => x l ∉ A).card ≤ 2 ^ q := by
      refine key _ (Finset.filter_subset _ _) fun k hk => ?_
      obtain ⟨hk, hkA⟩ := Finset.mem_filter.1 hk
      obtain ⟨B, hB, hrB⟩ := hcover k hk r hr fun h => hkA (h ▸ hrA)
      refine ⟨B, hB, fun l hl hlB => ?_⟩
      obtain ⟨hl, hlA⟩ := Finset.mem_filter.1 hl
      rcases h𝓘 A (h𝓖 p hp hpA) B (h𝓖 k hk hB) with h | h | h
      · have heq : (s.filter fun l => x l ∈ A) = s.filter fun l => x l ∈ B :=
          Finset.eq_of_subset_of_card_le
            (Finset.monotone_filter_right s fun l _ (hl : x l ∈ A) => h hl)
            (hmax B (Finset.mem_biUnion.2 ⟨k, hk, hB⟩))
        have hl' : l ∈ s.filter fun l => x l ∈ A := heq ▸ Finset.mem_filter.2 ⟨hl, hlB⟩
        exact hlA (Finset.mem_filter.1 hl').2
      · exact hlA (h hlB)
      · exact Set.disjoint_left.1 h hrA hrB
    calc s.card = (s.filter fun l => x l ∈ A).card + (s.filter fun l => x l ∉ A).card :=
          (Finset.card_filter_add_card_filter_not _).symm
      _ ≤ 2 ^ q + 2 ^ q := add_le_add h₁ h₂
      _ = 2 ^ (q + 1) := by rw [pow_succ, mul_two]

/-- A member `D` of a directed family cuts at most `2 ^ q` pairwise disjoint atoms that belong to
subsets of the family with at most `q` members. Here the atoms are given by a point in `D` and a
point outside of `D`, and the atom with the index `k` is contained in the set `B k`. -/
theorem card_le_of_cut {𝓘 : Set (Set X)} (h𝓘 : IsDirected 𝓘) {D : Set X} (hD : D ∈ 𝓘) {q : ℕ}
    {ι : Type*} (s : Finset ι) (B : ι → Set X) (hB : (s : Set ι).PairwiseDisjoint B)
    (𝓛 : ι → Finset (Set X)) (h𝓛 : ∀ k ∈ s, (𝓛 k : Set (Set X)) ⊆ 𝓘) (hq : ∀ k ∈ s, (𝓛 k).card ≤ q)
    (hcut : ∀ k ∈ s, ∃ x ∈ D, ∃ y ∉ D, SameAtom (𝓛 k : Set (Set X)) x y ∧
      ∀ z, SameAtom (𝓛 k : Set (Set X)) x z → z ∈ B k) :
    s.card ≤ 2 ^ q := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · simp
  have : Nonempty X := ⟨(hcut k₀ hk₀).choose⟩
  choose! x hxD y hyD hxy hxB using hcut
  refine card_le_two_pow_of_cover h𝓘 x q s (fun k => (𝓛 k).filter fun A => x k ∉ A)
    (fun k hk A hA => h𝓛 k hk (Finset.mem_filter.1 hA).1)
    (fun k hk => (Finset.card_filter_le _ _).trans (hq k hk))
    (fun k _ A hA => (Finset.mem_filter.1 hA).2) fun k hk l hl hlk => ?_
  -- The point `x l` is not in the same atom as `x k`, because it lies in `B l`.
  have hne : ¬ SameAtom (𝓛 k : Set (Set X)) (x k) (x l) := fun h =>
    Set.disjoint_left.1 (hB hl hk hlk) (hxB l hl _ (SameAtom.refl _ _)) (hxB k hk _ h)
  obtain ⟨A, hA, hkl⟩ : ∃ A ∈ 𝓛 k, ¬ (x k ∈ A ↔ x l ∈ A) := by
    simpa [SameAtom] using hne
  by_cases hkA : x k ∈ A
  · -- In this case `A` contains the whole atom, and so it contains `D`.
    have hlA : x l ∉ A := fun h => hkl (iff_of_true hkA h)
    have hyA : y k ∈ A := (hxy k hk A hA).1 hkA
    rcases h𝓘 A (h𝓛 k hk hA) D hD with h | h | h
    · exact absurd (h hyA) (hyD k hk)
    · exact absurd (h (hxD l hl)) hlA
    · exact absurd (hxD k hk) (Set.disjoint_left.1 h hkA)
  · exact ⟨A, Finset.mem_filter.2 ⟨hA, hkA⟩, not_not.1 fun h => hkl (iff_of_false hkA h)⟩

/-- Let `𝓓` be a finite subset of a directed family. There are at most `|𝓓| * 2 ^ q` pairwise
disjoint atoms that are cut by a member of `𝓓` and that belong to subsets of the family with at most
`q` members. -/
theorem card_le_mul_of_cut {𝓘 : Set (Set X)} (h𝓘 : IsDirected 𝓘) (𝓓 : Finset (Set X))
    (h𝓓 : (𝓓 : Set (Set X)) ⊆ 𝓘) {q : ℕ} {ι : Type*} (s : Finset ι) (B : ι → Set X)
    (hB : (s : Set ι).PairwiseDisjoint B) (𝓛 : ι → Finset (Set X))
    (h𝓛 : ∀ k ∈ s, (𝓛 k : Set (Set X)) ⊆ 𝓘) (hq : ∀ k ∈ s, (𝓛 k).card ≤ q)
    (hcut : ∀ k ∈ s, ∃ x y, ¬ SameAtom (𝓓 : Set (Set X)) x y ∧ SameAtom (𝓛 k : Set (Set X)) x y ∧
      ∀ z, SameAtom (𝓛 k : Set (Set X)) x z → z ∈ B k) :
    s.card ≤ 𝓓.card * 2 ^ q := by
  classical
  have hcut' : ∀ k ∈ s, ∃ D ∈ 𝓓, ∃ x ∈ D, ∃ y ∉ D, SameAtom (𝓛 k : Set (Set X)) x y ∧
      ∀ z, SameAtom (𝓛 k : Set (Set X)) x z → z ∈ B k := by
    intro k hk
    obtain ⟨x, y, hne, hxy, hx⟩ := hcut k hk
    obtain ⟨D, hD, hD'⟩ : ∃ D ∈ 𝓓, ¬ (x ∈ D ↔ y ∈ D) := by simpa [SameAtom] using hne
    by_cases hxD : x ∈ D
    · exact ⟨D, hD, x, hxD, y, fun h => hD' (iff_of_true hxD h), hxy, hx⟩
    · exact ⟨D, hD, y, not_not.1 fun h => hD' (iff_of_false hxD h), x, hxD, hxy.symm,
        fun z hz => hx z (hxy.trans hz)⟩
  choose! D hD hcut' using hcut'
  rw [mul_comm]
  refine Finset.card_le_mul_card_image_of_maps_to hD _ fun E hE => ?_
  have hsub : ∀ {k}, k ∈ s.filter (fun k => D k = E) → k ∈ s := fun h => (Finset.mem_filter.1 h).1
  refine card_le_of_cut h𝓘 (h𝓓 hE) _ B (hB.subset fun k hk => hsub hk) 𝓛
    (fun k hk => h𝓛 k (hsub hk)) (fun k hk => hq k (hsub hk)) fun k hk => ?_
  obtain ⟨hk', rfl⟩ := Finset.mem_filter.1 hk
  exact hcut' k hk'

/-! ### Families in which no two members are independent -/

/-- The set of all points that the set `A` separates from the point `e`. It is equal to `A` if `A`
does not contain `e`, and to the complement of `A` otherwise. -/
def separatedFrom (e : X) (A : Set X) : Set X := {x | ¬ (x ∈ A ↔ e ∈ A)}

theorem mem_separatedFrom {e x : X} {A : Set X} : x ∈ separatedFrom e A ↔ ¬ (x ∈ A ↔ e ∈ A) :=
  Iff.rfl

/-- The passage from `A` to `separatedFrom e A` does not change the atoms. -/
theorem sameAtom_image_separatedFrom {𝓛 : Set (Set X)} {e x y : X} :
    SameAtom (separatedFrom e '' 𝓛) x y ↔ SameAtom 𝓛 x y := by
  rw [SameAtom, Set.forall_mem_image]
  refine forall₂_congr fun A _ => ?_
  rw [mem_separatedFrom, mem_separatedFrom]
  tauto

/-- If no two members of a family are independent, then the sets `separatedFrom e A` form a directed
family. -/
theorem isDirected_image_separatedFrom {𝓢 : Set (Set X)}
    (h𝓢 : ∀ A ∈ 𝓢, ∀ B ∈ 𝓢, ¬ A.Crosses B) (e : X) : IsDirected (separatedFrom e '' 𝓢) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  by_contra! h
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨x, hxA, hxB⟩ := Set.not_subset.1 h₁
  obtain ⟨y, hyB, hyA⟩ := Set.not_subset.1 h₂
  obtain ⟨z, hzA, hzB⟩ := Set.not_disjoint_iff.1 h₃
  refine h𝓢 A hA B hB ?_
  rw [mem_separatedFrom] at hxA hxB hyA hyB hzA hzB
  by_cases heA : e ∈ A <;> by_cases heB : e ∈ B <;>
    simp only [heA, heB, iff_true, iff_false, not_not] at hxA hxB hyA hyB hzA hzB
  · exact ⟨⟨e, heA, heB⟩, ⟨y, hyA, hyB⟩, ⟨x, hxB, hxA⟩, ⟨z, fun h => h.elim hzA hzB⟩⟩
  · exact ⟨⟨y, hyA, hyB⟩, ⟨e, heA, heB⟩, ⟨z, hzB, hzA⟩, ⟨x, fun h => h.elim hxA hxB⟩⟩
  · exact ⟨⟨x, hxA, hxB⟩, ⟨z, hzA, hzB⟩, ⟨e, heB, heA⟩, ⟨y, fun h => h.elim hyA hyB⟩⟩
  · exact ⟨⟨z, hzA, hzB⟩, ⟨x, hxA, hxB⟩, ⟨y, hyB, hyA⟩, ⟨e, fun h => h.elim heA heB⟩⟩

/-- Let `𝓢` be a family in which no two members are independent, let `𝓓` be a finite subset of `𝓢`,
and let `B k` be pairwise disjoint sets. Suppose that every set `B k` is a union of atoms of members
`A k j` of `𝓢`, where `j` ranges over a finite set `J`. Then for at most `|𝓓| * 2 ^ |J|` of the sets
`B k`, one of the atoms in `B k` is cut by a member of `𝓓`. -/
theorem card_le_of_not_crosses {𝓢 : Set (Set X)} (h𝓢 : ∀ A ∈ 𝓢, ∀ B ∈ 𝓢, ¬ A.Crosses B)
    (𝓓 : Finset (Set X)) (h𝓓 : (𝓓 : Set (Set X)) ⊆ 𝓢) {ι J : Type*} [Finite J] (s : Finset ι)
    (B : ι → Set X) (hB : (s : Set ι).PairwiseDisjoint B) (A : ι → J → Set X)
    (hA : ∀ k ∈ s, ∀ j, A k j ∈ 𝓢) (hBA : ∀ k ∈ s, IsUnionOfAtoms (Set.range (A k)) (B k))
    (hcut : ∀ k ∈ s, ∃ x ∈ B k, ∃ y, SameAtom (Set.range (A k)) x y ∧
      ¬ SameAtom (𝓓 : Set (Set X)) x y) :
    s.card ≤ 𝓓.card * 2 ^ Nat.card J := by
  classical
  have := Fintype.ofFinite J
  rcases s.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · simp
  obtain ⟨e, -⟩ := hcut k₀ hk₀
  -- Replace every set in the family by the set of the points that it separates from `e`.
  have hrange : ∀ k, ((Finset.univ.image fun j => separatedFrom e (A k j) : Finset (Set X)) :
      Set (Set X)) = separatedFrom e '' Set.range (A k) := fun k => by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    rfl
  refine (card_le_mul_of_cut (isDirected_image_separatedFrom h𝓢 e) (𝓓.image (separatedFrom e)) ?_ s
    B hB (fun k => Finset.univ.image fun j => separatedFrom e (A k j)) (fun k hk => ?_)
    (fun k _ => ?_) fun k hk => ?_).trans (Nat.mul_le_mul_right _ Finset.card_image_le)
  · rw [Finset.coe_image]
    exact Set.image_mono h𝓓
  · rw [hrange]
    exact Set.image_mono (Set.range_subset_iff.2 (hA k hk))
  · rw [Nat.card_eq_fintype_card]
    exact Finset.card_image_le
  · obtain ⟨x, hx, y, hxy, hne⟩ := hcut k hk
    refine ⟨x, y, ?_, ?_, fun z hz => ?_⟩
    · rwa [Finset.coe_image, sameAtom_image_separatedFrom]
    · rwa [hrange, sameAtom_image_separatedFrom]
    · rw [hrange, sameAtom_image_separatedFrom] at hz
      exact hBA k hk hz hx

end P0077
