module

public import Formalized.Common.DividingLines
public import Formalized.Common.Forking
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Stable theories are simple

A formula with the tree property has the order property, so a stable theory is simple.

The proof is finite combinatorics for a relation `R` between two sets, with binary trees in between.
In a binary tree the nodes are elements `c` and the leaves are elements `a`, and `R a c` tells
whether the leaf `a` lies to one or to the other side of the node `c`.

1. The tree property gives binary trees of every height. The `k`-inconsistent formulas at the
   successors of one node provide the next branching: finitely many leaves that belong to one
   successor satisfy only finitely many of the formulas at the other successors.
2. Binary trees of large height give long half-graphs. This is a lemma of W. Hodges, *Model Theory*,
   Cambridge University Press (1993), Lemma 6.7.9. We follow the proof there, but a tree is
   described by a recursion on the sets of its leaves, and the half-graph grows at its two ends.

## Main definitions

* `FirstOrder.Language.HasBinaryTree R C n S`: there is a binary tree of height `n` for the relation
  `R` with nodes in `C` and leaves in `S`.

## Main statements

* `FirstOrder.Language.exists_halfGraph_of_hasBinaryTree`: the second step.
* `FirstOrder.Language.Theory.HasTreeProperty.hasOrderProperty`.
* `FirstOrder.Language.Theory.IsStable.isSimple`.
-/

@[expose] public section

universe u v u₁ u₂ w

namespace FirstOrder.Language

/-! ### Binary trees -/

section Combinatorics

variable {X Y : Type*} (R : X → Y → Prop)

/-- There is a complete binary tree of height `n` for the relation `R` with nodes in `C` and leaves
in `S`. For `n = 0` this is a single leaf. Otherwise the root is an element `c` of `C`, and there
are trees of height `n - 1` whose leaves `a` satisfy `R a c`, and others whose leaves do not. -/
def HasBinaryTree (C : Set Y) : ℕ → Set X → Prop
  | 0, S => S.Nonempty
  | n + 1, S => ∃ c ∈ C, HasBinaryTree C n {a ∈ S | R a c} ∧ HasBinaryTree C n {a ∈ S | ¬ R a c}

variable {R} {C C₁ C₂ : Set Y}

theorem HasBinaryTree.mono {n : ℕ} : ∀ {S S' : Set X}, HasBinaryTree R C n S → S ⊆ S' →
    HasBinaryTree R C n S' := by
  induction n with
  | zero => exact fun h hS ↦ Set.Nonempty.mono hS h
  | succ n ih =>
    rintro S S' ⟨c, hc, h₁, h₂⟩ hS
    exact ⟨c, hc, ih h₁ fun a ha ↦ ⟨hS ha.1, ha.2⟩, ih h₂ fun a ha ↦ ⟨hS ha.1, ha.2⟩⟩

theorem HasBinaryTree.nonempty {n : ℕ} : ∀ {S : Set X}, HasBinaryTree R C n S → S.Nonempty := by
  induction n with
  | zero => exact fun h ↦ h
  | succ n ih =>
    rintro S ⟨c, -, h, -⟩
    exact (ih h).mono (Set.sep_subset S _)

/-- Finitely many leaves are enough. -/
theorem HasBinaryTree.exists_finite {n : ℕ} : ∀ {S : Set X}, HasBinaryTree R C n S →
    ∃ T ⊆ S, T.Finite ∧ HasBinaryTree R C n T := by
  induction n with
  | zero =>
    rintro S ⟨a, ha⟩
    exact ⟨{a}, by simpa using ha, Set.finite_singleton a, Set.singleton_nonempty a⟩
  | succ n ih =>
    rintro S ⟨c, hc, h₁, h₂⟩
    obtain ⟨T₁, hT₁, hf₁, h₁⟩ := ih h₁
    obtain ⟨T₂, hT₂, hf₂, h₂⟩ := ih h₂
    have h₃ : T₁ ⊆ S := hT₁.trans (Set.sep_subset S _)
    have h₄ : T₂ ⊆ S := hT₂.trans (Set.sep_subset S _)
    exact ⟨T₁ ∪ T₂, Set.union_subset h₃ h₄, Set.Finite.union hf₁ hf₂, c, hc,
      h₁.mono fun a ha ↦ ⟨Or.inl ha, (hT₁ ha).2⟩, h₂.mono fun a ha ↦ ⟨Or.inr ha, (hT₂ ha).2⟩⟩

/-- If the nodes of a tree are divided into two classes, then one class contains a tree, and the
heights add up. -/
theorem HasBinaryTree.or {m : ℕ} (hC : C ⊆ C₁ ∪ C₂) : ∀ {n k : ℕ} {S : Set X}, m = n + k →
    HasBinaryTree R C m S → HasBinaryTree R C₁ n S ∨ HasBinaryTree R C₂ k S := by
  induction m with
  | zero =>
    intro n k S hm h
    obtain rfl : n = 0 := by omega
    exact Or.inl h
  | succ m ih =>
    intro n k S hm h
    have hne := h.nonempty
    rcases n with _ | n
    · exact Or.inl hne
    rcases k with _ | k
    · exact Or.inr hne
    obtain ⟨c, hc, h₁, h₂⟩ := h
    rcases hC hc with hc | hc
    · rcases ih (n := n) (k := k + 1) (by omega) h₁ with h₁ | h₁
      swap
      · exact Or.inr (h₁.mono fun a ha ↦ ha.1)
      rcases ih (n := n) (k := k + 1) (by omega) h₂ with h₂ | h₂
      swap
      · exact Or.inr (h₂.mono fun a ha ↦ ha.1)
      exact Or.inl ⟨c, hc, h₁, h₂⟩
    · rcases ih (n := n + 1) (k := k) (by omega) h₁ with h₁ | h₁
      · exact Or.inl (h₁.mono fun a ha ↦ ha.1)
      rcases ih (n := n + 1) (k := k) (by omega) h₂ with h₂ | h₂
      · exact Or.inl (h₂.mono fun a ha ↦ ha.1)
      exact Or.inr ⟨c, hc, h₁, h₂⟩

/-- **Hodges' lemma.** A binary tree of large height contains a long half-graph. -/
theorem exists_halfGraph_of_hasBinaryTree (R : X → Y → Prop) (k : ℕ) : ∃ n, ∀ (C : Set Y)
    (S : Set X), HasBinaryTree R C n S → ∃ (a : Fin k → X) (c : Fin k → Y), (∀ i, a i ∈ S) ∧
      (∀ i, c i ∈ C) ∧ ∀ i j, R (a i) (c j) ↔ i ≤ j := by
  induction k with
  | zero => exact ⟨0, fun _ _ _ ↦ ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨(n + 1 + n) + 1, ?_⟩
    rintro C S ⟨c₀, hc₀, h, -⟩
    by_cases hb : ∃ b ∈ {a ∈ S | R a c₀}, HasBinaryTree R {c ∈ C | R b c} (n + 1) {a ∈ S | R a c₀}
    · -- a new first pair
      obtain ⟨b, hbS, c, ⟨hc, hbc⟩, -, h⟩ := hb
      obtain ⟨a, d, ha, hd, had⟩ := hn _ _ h
      refine ⟨Fin.cons b a, Fin.cons c d, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
      · refine Fin.cases hbS.1 (fun i ↦ ?_) i
        exact (ha i).1.1
      · refine Fin.cases hc (fun i ↦ ?_) i
        exact (hd i).1
      · refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
        · simpa using hbc
        · simpa using (hd j).2
        · simpa using (ha i).2
        · simpa using had i j
    · -- a new last pair
      push Not at hb
      obtain ⟨b, hbS⟩ := h.nonempty
      have h' := (h.or (C₁ := {c ∈ C | R b c}) (C₂ := {c ∈ C | ¬ R b c}) (fun c hc ↦ by
        by_cases hbc : R b c
        · exact Or.inl ⟨hc, hbc⟩
        · exact Or.inr ⟨hc, hbc⟩) rfl).resolve_left (hb b hbS)
      obtain ⟨a, d, ha, hd, had⟩ := hn _ _ h'
      refine ⟨Fin.snoc a b, Fin.snoc d c₀, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · simpa using hbS.1
        · simpa using (ha i).1
      · refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · simpa using hc₀
        · simpa using (hd i).1
      · refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · simpa using hbS.2
        · rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact iff_of_false (hd j).2 (not_le.2 (Fin.castSucc_lt_last j))
        · rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact iff_of_true (ha i).2 (Fin.castSucc_lt_last i).le
        · simpa using had i j

/-- A tree of elements `b s` such that no element is related to `k` successors of a node, but for
every node some element is related to all nodes below it, gives binary trees of every height. -/
theorem hasBinaryTree_of_tree {k : ℕ} {b : List ℕ → Y}
    (h₁ : ∀ (s : List ℕ) (I : Finset ℕ), I.card = k → ¬ ∃ a, ∀ i ∈ I, R a (b (s ++ [i])))
    (h₂ : ∀ s : List ℕ, ∃ a, ∀ t, t <+: s → t ≠ [] → R a (b t)) (n : ℕ) :
    ∀ s : List ℕ, HasBinaryTree R Set.univ n {a | ∀ t, t <+: s → t ≠ [] → R a (b t)} := by
  induction n with
  | zero => exact h₂
  | succ n ih =>
    intro s
    obtain ⟨T, hT, hTf, hTn⟩ := (ih (s ++ [0])).exists_finite
    -- an index `j` such that no leaf in `T` is related to the successor with the number `j`
    have hfin : (⋃ a ∈ T, {i | R a (b (s ++ [i]))}).Finite := by
      refine Set.Finite.biUnion hTf fun a _ ↦ ?_
      by_contra hinf
      obtain ⟨I, hI, hIk⟩ := Set.Infinite.exists_subset_card_eq hinf k
      exact h₁ s I hIk ⟨a, fun i hi ↦ hI hi⟩
    obtain ⟨j, hj⟩ := hfin.exists_notMem
    refine ⟨b (s ++ [j]), Set.mem_univ _, (ih (s ++ [j])).mono fun a ha ↦ ⟨fun t ht ↦ ?_, ?_⟩,
      hTn.mono fun a ha ↦ ⟨fun t ht ↦ ?_, fun h ↦ hj ?_⟩⟩
    · exact ha t (ht.trans (List.prefix_append s [j]))
    · exact ha _ List.prefix_rfl (by simp)
    · exact hT ha t (ht.trans (List.prefix_append s [0]))
    · exact Set.mem_biUnion ha h

end Combinatorics

/-! ### Formulas and theories -/

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- A formula with the tree property has half-graphs of every length. -/
theorem Formula.HasTreePropertyIn.hasOrderPropertyAt {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] (h : φ.HasTreePropertyIn M) (k : ℕ) : φ.HasOrderPropertyAt M k := by
  obtain ⟨l, b, h₁, h₂⟩ := h
  let R : (α → M) → (β → M) → Prop := fun a c ↦ φ.Realize (Sum.elim a c)
  obtain ⟨n, hn⟩ := exists_halfGraph_of_hasBinaryTree R (k + 1)
  obtain ⟨a, c, -, -, hac⟩ := hn _ _ (hasBinaryTree_of_tree (R := R) h₁ h₂ n [])
  refine ⟨fun i ↦ a i.succ, fun j ↦ c j.castSucc, fun i j ↦ (hac _ _).trans ?_⟩
  rw [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Nat.succ_le_iff]

namespace Theory

variable {T : L.Theory}

/-- A formula with the tree property has the order property. -/
theorem HasTreeProperty.hasOrderProperty {φ : L.Formula (α ⊕ β)} (h : T.HasTreeProperty φ) :
    T.HasOrderProperty φ :=
  let ⟨M, h₁, h₂, h₃, h₄⟩ := h
  hasOrderProperty_iff_forall_nat.2 fun k ↦ ⟨M, h₁, h₂, h₃, h₄.hasOrderPropertyAt k⟩

/-- **Stable theories are simple.** -/
theorem IsStable.isSimple (h : T.IsStable) : T.IsSimple :=
  fun m n φ hφ ↦ h m n φ hφ.hasOrderProperty

end Theory

end FirstOrder.Language
