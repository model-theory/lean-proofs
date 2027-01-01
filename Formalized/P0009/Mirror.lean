module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Powerset

/-!
# Chains in the binary tree with a second copy of every end piece

The nodes of the binary tree are the finite sequences of zeros and ones, and `s <+: t` says that the
node `t` lies above the node `s`. Let `F C S` be an arbitrary relation between sets `C` and `S` of
nodes. We construct a chain `h 0, h 1, …, h N` of nodes, each of them above the earlier ones, and
for every `j < N` nodes `r j (j + 1), …, r j N` that are not comparable with any of the nodes
`h (j + 1), …, h N`, but behave in the same way as these over the nodes `h 0, …, h j`: if `C`
consists of some of the nodes `h 0, …, h j`, then `F C` has the same truth value for a set of some
of the nodes `h (j + 1), …, h N` and for the corresponding set of the nodes `r j (j + 1), …, r j N`.

* `P0009.exists_chain`: the chain and its copies.

The proof is an induction on `N`. Above the first node `s` there are infinitely many nodes
`s 0ⁱ 1`, `i = 0, 1, 2, …`, and no two of them are comparable. We choose a chain that is shorter by
one above each of them. By the pigeonhole principle two of these chains behave in the same way over
`s`. One of them continues the chain that begins with `s`, and the other one is its copy.
-/

@[expose] public section

open Set

namespace P0009

/-- If `s` and `t` are not comparable, then no nodes above `s` and `t` are comparable. -/
theorem not_prefix_of_prefix {s t s' t' : List Bool} (h : ¬ s <+: t) (h' : ¬ t <+: s)
    (hs : s <+: s') (ht : t <+: t') : ¬ s' <+: t' := fun H =>
  (List.prefix_or_prefix_of_prefix (hs.trans H) ht).elim h h'

/-- The nodes `s 0ⁱ 1` and `s 0ʲ 1` are not comparable if `i ≠ j`. -/
theorem not_prefix_child (s : List Bool) {i j : ℕ} (hij : i ≠ j) :
    ¬ s ++ List.replicate i false ++ [true] <+: s ++ List.replicate j false ++ [true] := by
  rw [List.append_assoc, List.append_assoc, List.prefix_append_right_inj]
  induction i generalizing j with
  | zero => cases j with
    | zero => exact absurd rfl hij
    | succ j => simp [List.replicate_succ]
  | succ i ih => cases j with
    | zero => simp [List.replicate_succ]
    | succ j => simpa [List.replicate_succ] using ih (by omega)

/-- **Chains with copies.** Let `F` be a relation between sets of nodes, `P` a finite set of nodes
and `s` a node. For every `N` there are nodes `h 0 = s, h 1, …, h N` and `r j l`, for
`j < l ≤ N`, such that
* `h j` lies above `h i` for all `i ≤ j`;
* `r j l` and `h i` are not comparable for `j < i ≤ N`;
* if `C` is a subset of `P ∪ {h 0, …, h j}`, then for all sets `S` of numbers `l` with `j < l ≤ N`
  the relation `F` holds for `C` and the nodes `h l`, `l ∈ S`, if and only if it holds for `C` and
  the nodes `r j l`, `l ∈ S`. -/
theorem exists_chain (F : Set (List Bool) → Set (List Bool) → Prop) (N : ℕ) :
    ∀ (P : Set (List Bool)) (_ : P.Finite) (s : List Bool),
      ∃ (h : ℕ → List Bool) (r : ℕ → ℕ → List Bool), h 0 = s ∧ (∀ i j, i ≤ j → h i <+: h j) ∧
        (∀ j, ∀ l ∈ Ioc j N, ∀ i ∈ Ioc j N, ¬ r j l <+: h i ∧ ¬ h i <+: r j l) ∧
        ∀ j, ∀ C ⊆ P ∪ h '' Iic j, ∀ S ⊆ Ioc j N, F C (h '' S) ↔ F C (r j '' S) := by
  induction N with
  | zero =>
    refine fun P _ s => ⟨fun _ => s, fun _ _ => s, rfl, fun _ _ _ => List.prefix_rfl,
      fun j l hl => ?_, fun j C _ S _ => Iff.rfl⟩
    exact absurd (hl.1.trans_le hl.2) j.not_lt_zero
  | succ N ih =>
    intro P hP s
    choose h r h0 hmono hinc hF using fun i : ℕ =>
      ih (insert s P) (hP.insert s) (s ++ List.replicate i false ++ [true])
    -- the colour of `i` is the behaviour of the chain above `s 0ⁱ 1` over `P ∪ {s}`
    have : Finite (𝒫 (insert s P)) := (hP.insert s).powerset.to_subtype
    have : Finite (𝒫 (Iic N)) := (finite_Iic_nat N).powerset.to_subtype
    obtain ⟨i, i', hne, hχ⟩ := Finite.exists_ne_map_eq_of_infinite
      fun i => {p : 𝒫 (insert s P) × 𝒫 (Iic N) | F p.1 (h i '' p.2)}
    have hs (i l : ℕ) : s ++ List.replicate i false ++ [true] <+: h i l :=
      h0 i ▸ hmono i 0 l l.zero_le
    refine ⟨fun l => l.casesOn s (h i), fun j l => j.casesOn (h i' (l - 1)) fun j => r i j (l - 1),
      rfl, fun a b hab => ?_, fun j l hl a ha => ?_, fun j C hC S hS => ?_⟩
    · cases a with
      | zero => cases b with
        | zero => exact List.prefix_rfl
        | succ b => exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).trans (hs i b)
      | succ a => cases b with
        | zero => exact absurd hab (by omega)
        | succ b => exact hmono i a b (by omega)
    · obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by have := hl.1; omega⟩
      obtain ⟨a, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by have := ha.1; omega⟩
      cases j with
      | zero => exact ⟨not_prefix_of_prefix (not_prefix_child s hne.symm) (not_prefix_child s hne)
          (hs i' l) (hs i a), not_prefix_of_prefix (not_prefix_child s hne)
          (not_prefix_child s hne.symm) (hs i a) (hs i' l)⟩
      | succ j =>
        have hl : j + 1 < l + 1 ∧ l + 1 ≤ N + 1 := hl
        have ha : j + 1 < a + 1 ∧ a + 1 ≤ N + 1 := ha
        exact hinc i j l ⟨by omega, by omega⟩ a ⟨by omega, by omega⟩
    · -- `S` consists of the numbers `l + 1` for `l ∈ S'`
      obtain ⟨S, rfl⟩ : ∃ S' : Set ℕ, S = Nat.succ '' S' := ⟨Nat.succ ⁻¹' S,
        (image_preimage_eq_of_subset fun l hl => ⟨l - 1, by have := (hS hl).1; omega⟩).symm⟩
      rw [image_subset_iff] at hS
      rw [image_image, image_image]
      cases j with
      | zero =>
        have hC : C ⊆ insert s P := by
          refine hC.trans (union_subset (subset_insert _ _) ?_)
          rintro _ ⟨l, hl, rfl⟩
          obtain rfl : l = 0 := Nat.le_zero.1 hl
          exact mem_insert _ _
        have hS : S ⊆ Iic N := fun l hl => Nat.le_of_succ_le_succ (hS hl).2
        exact Set.ext_iff.1 hχ (⟨C, hC⟩, ⟨S, hS⟩)
      | succ j =>
        refine hF i j C (hC.trans ?_) S fun l hl => ?_
        · refine union_subset ((subset_insert _ _).trans subset_union_left) ?_
          rintro _ ⟨l, hl, rfl⟩
          cases l with
          | zero => exact .inl (mem_insert _ _)
          | succ l => exact .inr ⟨l, Nat.le_of_succ_le_succ hl, rfl⟩
        · exact ⟨Nat.lt_of_succ_lt_succ (hS hl).1, Nat.le_of_succ_le_succ (hS hl).2⟩

end P0009
