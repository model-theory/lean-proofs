module

public import Formalized.Common.NSOP1.Basic
public import Formalized.Common.OmegaStable
public import Formalized.Common.Simple.Basic
public import Formalized.Common.Supersimple
import Formalized.Common.NSOP1.Transfer

/-!
# ω-stable theories are supersimple

* `FirstOrder.Language.Theory.IsOmegaStable.isSimple`: no formula has the tree property in an
  ω-stable theory.
* `FirstOrder.Language.Theory.IsOmegaStable.isSupersimple`: ω-stable theories are supersimple.

Both follow from `FirstOrder.Language.Theory.IsOmegaStable.false_of_branches`. Consider formulas
`φ₀(x; y₀), φ₁(x; y₁), …` and, for all infinite branches `η` of the tree of finite sequences of
numbers, parameters `b(η, j)` that depend only on the first `j + 1` entries of `η`. Suppose that the
formulas `φⱼ(x; b(η, j))` for one branch are consistent, and that for each node the formulas for its
immediate successors are `kⱼ`-inconsistent. All parameters lie in a countable set. Let
`p₀, p₁, …` be the types over this set. Since `pⱼ` contains fewer than `kⱼ` of the formulas at the
successors of a node, we can choose a branch `η` such that `pⱼ` does not contain `φⱼ(x; b(η, j))`,
for all `j`. But the formulas on this branch belong to one of the types.
-/

@[expose] public section

universe u v w

open Set

namespace FirstOrder.Language.Theory.IsOmegaStable

variable {L : Language.{u, v}} {T : L.Theory}

/-- The types of the `n`-tuples of a model over a countable set can be enumerated. -/
theorem exists_seq (hT : T.IsOmegaStable) {M : Type (max u v)} [L.Structure M] [Nonempty M] [M ⊨ T]
    {A : Set M} (hA : A.Countable) (n : ℕ) :
    ∃ g : ℕ → Fin n → M, ∀ a, ∃ i, L.SameTypeOver A a (g i) := by
  have := hT M A hA n
  obtain ⟨t, ht⟩ := (range fun a : Fin n → M =>
    (L[[A]].completeTheory M).typeOf a).to_countable.exists_eq_range (range_nonempty _)
  have h (i : ℕ) : ∃ a : Fin n → M, (L[[A]].completeTheory M).typeOf a = t i := by
    have : t i ∈ range t := mem_range_self i
    rwa [← ht] at this
  choose g hg using h
  refine ⟨g, fun a => ?_⟩
  obtain ⟨i, hi⟩ : (L[[A]].completeTheory M).typeOf a ∈ range t := ht ▸ mem_range_self a
  refine ⟨i, sameTypeOver_iff_withConstants.2 fun φ => ?_⟩
  rw [← CompleteType.formula_mem_typeOf (T := L[[A]].completeTheory M),
    ← CompleteType.formula_mem_typeOf (T := L[[A]].completeTheory M), hg, hi]

/-- In a monster model of an ω-stable theory there is no tree of parameters such that the formulas
on each branch are consistent and the formulas at the immediate successors of each node are
inconsistent. -/
theorem false_of_branches (hT : T.IsOmegaStable) {κ : Cardinal.{max u v}} {𝕄 : Type (max u v)}
    [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T] [BigMonster L κ 𝕄] [RegularUncountable κ] {n : ℕ}
    {m : ℕ → ℕ} (φ : ∀ j, L.Formula (Fin n ⊕ Fin (m j))) (k : ℕ → ℕ)
    (b : (ℕ → ℕ) → ∀ j, Fin (m j) → 𝕄)
    (hb : ∀ η η' j, (∀ i ≤ j, η i = η' i) → b η j = b η' j)
    (hk : ∀ η j, ∀ I : Finset ℕ, I.card = k j →
      ¬ ∃ a, ∀ i ∈ I, (φ j).Realize (Sum.elim a (b (Function.update η j i) j)))
    (hcon : ∀ η N, ∃ a, ∀ j < N, (φ j).Realize (Sum.elim a (b η j))) : False := by
  -- the parameters form a countable set
  let A : Set 𝕄 := ⋃ (s : List ℕ) (j : ℕ), range (b (fun i => s.getD i 0) j)
  have hA : A.Countable := countable_iUnion fun s => countable_iUnion fun j => countable_range _
  have hbA (η : ℕ → ℕ) (j : ℕ) (i) : b η j i ∈ A := by
    refine mem_iUnion₂.2 ⟨(List.range (j + 1)).map η, j, i, ?_⟩
    rw [hb _ η j fun i hi => ?_]
    simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hi]
  obtain ⟨g, hg⟩ := hT.exists_seq hA n
  -- the branch `η` such that the type of `g j` does not contain the formula at level `j`
  have hstep (ζ : ℕ → ℕ) (j : ℕ) :
      ∃ l, ¬ (φ j).Realize (Sum.elim (g j) (b (Function.update ζ j l) j)) := by
    by_contra! h
    exact hk ζ j (Finset.range (k j)) (Finset.card_range _) ⟨g j, fun i _ => h i⟩
  choose c hc using hstep
  let Z : ℕ → ℕ → ℕ := Nat.rec (fun _ => 0) fun j ζ => Function.update ζ j (c ζ j)
  let η : ℕ → ℕ := fun j => Z (j + 1) j
  have hZ (N : ℕ) : ∀ j < N, Z N j = η j := by
    induction N with
    | zero => exact fun j hj => (Nat.not_lt_zero j hj).elim
    | succ N ih =>
      intro j hj
      obtain hj | rfl := (Nat.lt_succ_iff.1 hj).lt_or_eq
      · rw [← ih j hj]
        exact Function.update_of_ne hj.ne _ _
      · rfl
  have hη (j : ℕ) : ¬ (φ j).Realize (Sum.elim (g j) (b η j)) := by
    rw [hb η (Function.update (Z j) j (c (Z j) j)) j fun i hi => ?_]
    · exact hc (Z j) j
    · exact (hZ (j + 1) i (Nat.lt_succ_of_le hi)).symm
  -- the formulas on the branch have a common solution
  obtain ⟨a, ha⟩ : ∃ a : Fin n → 𝕄, ∀ j, (φ j).Realize (Sum.elim a (b η j)) := by
    have h (j : ℕ) (a : Fin n → 𝕄) : ((φ j).relabel (Sum.map id (Sigma.mk j)) :
        L.Formula (Fin n ⊕ Σ j, Fin (m j))).Realize (Sum.elim a fun p => b η p.1 p.2) ↔
          (φ j).Realize (Sum.elim a (b η j)) := by
      rw [Formula.realize_relabel, Sum.elim_comp_map]
      rfl
    obtain ⟨a, ha⟩ := exists_forall_realize_of_finset (κ := κ) (I := ℕ)
      (d := fun p : Σ j, Fin (m j) => b η p.1 p.2)
      (φ := fun j => (φ j).relabel (Sum.map id (Sigma.mk j))) fun s => by
        obtain ⟨a, ha⟩ := hcon η (s.sup id + 1)
        exact ⟨a, fun j hj => (h j a).2
          (ha j (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)))⟩
    exact ⟨a, fun j => (h j a).1 (ha j)⟩
  obtain ⟨j, hj⟩ := hg a
  exact hη j ((hj.realize_iff (φ j) (b η j) (hbA η j)).1 (ha j))

/-- **ω-stable theories are simple**: no formula has the tree property. -/
theorem isSimple (hT : T.IsOmegaStable) : T.IsSimple := by
  rintro m n φ ⟨M, _, _, _, k, b, hk, hb⟩
  obtain ⟨𝕄, _, f, κ, _, _, -, -⟩ := exists_elementaryEmbedding_bigMonster.{u, v, max u v, 0}
    (L := L) M (∅ : Set M) (Fin n)
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have : 𝕄 ⊨ T := (f.theory_model_iff T).1 inferInstance
  refine hT.false_of_branches (κ := κ) (𝕄 := 𝕄) (fun _ => φ) (fun _ => k)
    (fun η j => f ∘ b ((List.range (j + 1)).map η)) (fun η η' j h => ?_) (fun η j I hI => ?_)
    fun η N => ?_
  · have : (List.range (j + 1)).map η = (List.range (j + 1)).map η' :=
      List.map_congr_left fun i hi => h i (Nat.lt_succ_iff.1 (List.mem_range.1 hi))
    rw [this]
  · rintro ⟨a, ha⟩
    obtain ⟨a', ha'⟩ := f.exists_forall_realize (s := I) (φ := fun _ => φ)
      (b := fun i => b ((List.range (j + 1)).map (Function.update η j i))) ha
    refine hk ((List.range j).map η) I hI ⟨a', fun i hi => ?_⟩
    have := ha' i hi
    rw [List.range_succ, List.map_append, List.map_singleton, Function.update_self] at this
    have h₁ : (List.range j).map (Function.update η j i) = (List.range j).map η :=
      List.map_congr_left fun l hl => Function.update_of_ne (List.mem_range.1 hl).ne _ _
    rwa [h₁] at this
  · obtain ⟨a, ha⟩ := hb ((List.range N).map η)
    refine ⟨f ∘ a, fun j hj => ?_⟩
    rw [← Sum.comp_elim, f.map_formula]
    refine ha _ ?_ (by simp)
    exact (List.prefix_iff_eq_take.2 (by
      rw [← List.map_take, List.take_range, List.length_map, List.length_range,
        min_eq_left (Nat.succ_le_of_lt hj)])).trans (List.prefix_refl _)

/-- In a monster model of a simple theory, a formula that forks over a small set divides over this
set. -/
theorem _root_.FirstOrder.Language.Formula.Forks.divides_of_isSimpleIn {κ : Cardinal.{w}}
    {𝕄 : Type w} [L.Structure 𝕄] [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄]
    {C : Set 𝕄} [SmallerThan κ C] {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄}
    (h : φ.Forks b C) : φ.Divides b C := by
  obtain ⟨r, K, ψ, d, hψ, hd⟩ := (forks_iff_exists_divides (κ := κ)).1 h
  obtain ⟨c, hc, hc₀, hc'⟩ : kimSmallSet L 𝕄 C φ b :=
    kimSmallSet_isIdealAt C φ b r (fun _ => n) K ψ (fun _ => id) d (fun l => by
      obtain ⟨c, hc, hc₀⟩ := exists_isMorleySequenceOver L C (d l)
      exact ⟨c, hc, hc₀, hc.not_exists_forall_realize (hc₀ ▸ hψ l)⟩) hd
  exact (divides_iff_exists_isIndiscernibleSeq (κ := κ)).2 ⟨c, hc.1, hc₀, hc'⟩

/-- **ω-stable theories are supersimple.** -/
theorem isSupersimple (hT : T.IsOmegaStable) : T.IsSupersimple := by
  refine ⟨hT.isSimple, fun M _ _ _ m a B => ?_⟩
  by_contra! H
  obtain ⟨𝕄, _, f, κ, _, _, -, -⟩ := exists_elementaryEmbedding_bigMonster.{u, v, max u v, 0}
    (L := L) M (∅ : Set M) (Fin m)
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have : 𝕄 ⊨ T := (f.theory_model_iff T).1 inferInstance
  have : IsSimpleIn L 𝕄 := hT.isSimple.isSimpleIn
  -- over every finite subset of `B` the type of `a` over `B` contains a formula that divides
  have H' (A : {A : Set 𝕄 // A.Finite ∧ A ⊆ f '' B}) : ∃ (n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n))
      (b : Fin n → 𝕄) (k : ℕ) (τ : ℕ → 𝕄 ≃[L] 𝕄), range b ⊆ f '' B ∧
        φ.Realize (Sum.elim (f ∘ a) b) ∧ (∀ i, (τ i).Fixes A.1) ∧
          ∀ I : Finset ℕ, I.card = k → ¬ ∃ x, ∀ i ∈ I, φ.Realize (Sum.elim x (τ i ∘ b)) := by
    obtain ⟨A, hA, hAB⟩ := A
    obtain ⟨A₀, hA₀, rfl⟩ := subset_image_iff.1 hAB
    have hA₀' : A₀.Finite := hA.of_finite_image f.injective.injOn
    have h₁ : ¬ L.ForkIndep (f '' A₀) (range (f ∘ a)) (f '' B) := by
      rw [range_comp, forkIndep_image_iff, forkIndep_range_iff, not_not,
        union_eq_self_of_subset_left hA₀]
      exact H A₀ hA₀ hA₀'
    rw [forkIndep_range_iff, not_not, union_eq_self_of_subset_left hAB] at h₁
    obtain ⟨n, φ, b, hb, hφ, hfork⟩ := h₁
    have := hA.to_subtype
    obtain ⟨k, c, hc, hk⟩ := (Formula.divides_iff_exists_conjOver (κ := κ)).1
      (hfork.divides_of_isSimpleIn (κ := κ))
    choose τ hτ hτc using hc
    refine ⟨n, φ, b, k, τ, range_subset_iff.2 hb, hφ, hτ, fun I hI ⟨x, hx⟩ => hk I hI ⟨x, ?_⟩⟩
    exact fun i hi => hτc i ▸ hx i hi
  choose n φ b k τ hb hφ hτ hk using H'
  -- a sequence of finite sets
  let A : ℕ → {A : Set 𝕄 // A.Finite ∧ A ⊆ f '' B} := Nat.rec ⟨∅, finite_empty, empty_subset _⟩
    fun _ A => ⟨A.1 ∪ range (b A), A.2.1.union (finite_range _), union_subset A.2.2 (hb A)⟩
  have hA : Monotone fun j => (A j).1 := monotone_nat_of_le_succ fun j => subset_union_left
  have hbA (j : ℕ) : range (b (A j)) ⊆ (A (j + 1)).1 := subset_union_right
  -- the automorphisms that belong to the branches
  let σ (η : ℕ → ℕ) : ℕ → 𝕄 ≃[L] 𝕄 := Nat.rec (.refl L 𝕄) fun j σ => σ.comp (τ (A j) (η j))
  have hσ (η : ℕ → ℕ) (j : ℕ) : σ η (j + 1) = (σ η j).comp (τ (A j) (η j)) := rfl
  have hσ' (η η' : ℕ → ℕ) (j : ℕ) (h : ∀ i < j, η i = η' i) : σ η j = σ η' j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [hσ, hσ, ih fun i hi => h i (hi.trans j.lt_succ_self), h j j.lt_succ_self]
  refine hT.false_of_branches (κ := κ) (𝕄 := 𝕄) (fun j => φ (A j)) (fun j => k (A j))
    (fun η j => σ η (j + 1) ∘ b (A j)) (fun η η' j h => ?_) (fun η j I hI => ?_) fun η N => ?_
  · rw [hσ' η η' (j + 1) fun i hi => h i (Nat.lt_succ_iff.1 hi)]
  · rintro ⟨x, hx⟩
    refine hk (A j) I hI ⟨(σ η j).symm ∘ x, fun i hi => ?_⟩
    have := hx i hi
    rw [hσ, hσ' (Function.update η j i) η j fun l hl => Function.update_of_ne hl.ne _ _,
      Function.update_self, Equiv.comp_comp] at this
    exact (Equiv.realize_sumElim_symm (σ η j) x _).2 this
  · refine ⟨σ η N ∘ f ∘ a, fun j hj => ?_⟩
    have h₁ : σ η N ∘ b (A j) = σ η (j + 1) ∘ b (A j) := by
      induction N, Nat.succ_le_of_lt hj using Nat.le_induction with
      | base => rfl
      | succ N hN ih =>
        rw [hσ, Equiv.comp_comp, (hτ (A N) (η N)).comp_eq fun i =>
          hA hN (hbA j (mem_range_self i))]
        exact ih (Nat.lt_of_succ_le hN)
    change (φ (A j)).Realize (Sum.elim (σ η N ∘ f ∘ a) (σ η (j + 1) ∘ b (A j)))
    rw [← h₁, ← Sum.comp_elim]
    exact ((σ η N).toElementaryEmbedding.map_formula _ _).2 (hφ (A j))

end FirstOrder.Language.Theory.IsOmegaStable
