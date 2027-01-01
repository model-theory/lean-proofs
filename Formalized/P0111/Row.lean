module

public import Formalized.P0111.Model
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# P0111: one row of a tree

Let `S` be a rich structure, and let `φ x y` be a relation between finite tuples of points of `S`
that is invariant under automorphisms. If `φ` has the tree property in `S`, then `S` contains a
configuration `P0111.Row` with the following members.

* A tuple `x`, a sequence `e 0, e 1, …` of tuples and a tuple `y` that satisfies `φ x y`. For every
  `m` the tuples `y` and `e m` are conjugate over the hull of `x, e 0, …, e (m - 1)`. So `y` is a
  limit of the sequence, also from the point of view of `x`.
* Let `D` be the union of the hulls of `e 0, …, e (m - 1)`, and `B` the union of the hulls of
  `e 0, …, e (m - 1), y`, for all `m`. There are `k` maps `σ j` on `B` that are the identity on `D`.
  On finite sets they agree with automorphisms. If `σ i z = σ j z'` for `i ≠ j`, then `z = z'`.
* There is no `x'` that satisfies `φ x' (σ j y)` for all `j`.

The proof chooses a path in the tree such that every node has infinitely many conjugate siblings
over the nodes before it. Then it passes to a limit twice (`P0111.Rich.exists_limit`): first to get
one tuple `x` for the whole path, then to get `y` as a limit of a subsequence. No elementary
extension of the structure is needed, because there are only finitely many orbits on tuples.
-/

@[expose] public section

namespace P0111

open Finset Str

variable {S : Str ℕ} {α β : Type} [Fintype α] [Fintype β]

/-- The set of the values of a finite tuple. -/
def vals (t : β → ℕ) : Finset ℕ := univ.image t

/-- The set of the values of the first `m` tuples of a sequence. -/
def init (e : ℕ → β → ℕ) (m : ℕ) : Finset ℕ := (range m).biUnion fun j => vals (e j)

/-- The union of the hulls of the finite sets `X m`. -/
noncomputable def hulls (S : Str ℕ) (X : ℕ → Finset ℕ) : Set ℕ :=
  ⋃ m, (S.hull Set.univ (X m) : Set ℕ)

/-- One row of a tree for the relation `φ`; see the head of this file. -/
structure Row (S : Str ℕ) {α β : Type} [Fintype α] [Fintype β] (φ : (α → ℕ) → (β → ℕ) → Prop)
    (k : ℕ) where
  /-- The tuple that realizes the formula. -/
  x : α → ℕ
  /-- The sequence of parameters. -/
  e : ℕ → β → ℕ
  /-- The limit of the sequence. -/
  y : β → ℕ
  /-- The maps to the conjugates of the limit. -/
  σ : Fin k → ℕ → ℕ
  /-- The entries of `x` are points. -/
  lev_x : ∀ i, S.lev (x i) = 0
  /-- The entries of the sequence are points. -/
  lev_e : ∀ m i, S.lev (e m i) = 0
  /-- The entries of the limit are points. -/
  lev_y : ∀ i, S.lev (y i) = 0
  /-- The limit satisfies the formula. -/
  rel : φ x y
  /-- The formulas for the conjugates are inconsistent. -/
  not_common : ¬ ∃ x' : α → ℕ, (∀ i, S.lev (x' i) = 0) ∧ ∀ j, φ x' (σ j ∘ y)
  /-- The limit is conjugate to every member of the sequence over the members before it and `x`. -/
  conj : ∀ m, ∃ g ∈ S.autFix (S.hull Set.univ (vals x ∪ init e m) : Set ℕ), ∀ i, g (y i) = e m i
  /-- The maps are the identity on the hulls of the members of the sequence. -/
  fix : ∀ j, ∀ z ∈ hulls S (init e), σ j z = z
  /-- On finite sets the maps agree with automorphisms. -/
  iso : ∀ j, ∀ Y : Finset ℕ, (Y : Set ℕ) ⊆ hulls S (fun m => init e m ∪ vals y) →
    ∃ g ∈ S.autFix ∅, ∀ z ∈ Y, g z = σ j z
  /-- The images of the maps meet only in the images of the same elements. -/
  sep : ∀ i j, i ≠ j → ∀ z ∈ hulls S (fun m => init e m ∪ vals y),
    ∀ z' ∈ hulls S (fun m => init e m ∪ vals y), σ i z = σ j z' → z = z'

/-- **Limits.** Let `t 0, t 1, …` be families of points in a rich structure, indexed by a countable
set. Then there is one family `t'` such that every finite part of `t'` is conjugate to the
corresponding part of `t n` for arbitrarily large `n`. -/
theorem Rich.exists_limit (hS : Rich S) {ι : Type*} [Countable ι] (t : ℕ → ι → ℕ)
    (ht : ∀ n i, S.lev (t n i) = 0) :
    ∃ t' : ι → ℕ, ∀ (J : Finset ι) (n₀ : ℕ), ∃ n ≥ n₀, ∃ g ∈ S.autFix ∅, ∀ i ∈ J,
      g (t n i) = t' i := by
  classical
  let _ := Encodable.ofCountable ι
  -- an increasing sequence of finite sets with union `ι`
  let J : ℕ → Set ι := fun r => {i | Encodable.encode i < r}
  have hJ : ∀ r, (J r).Finite := fun r =>
    (Set.finite_lt_nat r).preimage Encodable.encode_injective.injOn
  -- the states of the recursion: an infinite set, one of its elements, and an automorphism
  let P : ℕ → Set ℕ × ℕ × Equiv.Perm ℕ → Prop := fun r s => s.1.Infinite ∧
    (∀ n ∈ s.1, ∀ n' ∈ s.1, ∃ σ ∈ S.autFix ∅, ∀ i ∈ J r, σ (t n i) = t n' i) ∧
    s.2.1 ∈ s.1 ∧ r ≤ s.2.1 ∧ s.2.2 ∈ S.autFix ∅
  have step : ∀ r (I : Set ℕ), I.Infinite → ∃ I' ⊆ I, I'.Infinite ∧
      ∀ n ∈ I', ∀ n' ∈ I', ∃ σ ∈ S.autFix ∅, ∀ i ∈ J r, σ (t n i) = t n' i := by
    intro r I hI
    have := (hJ r).to_subtype
    obtain ⟨I', h₁, h₂, h₃⟩ := hS.exists_infinite_conj ∅ hI (fun n (i : J r) => t n i)
      fun n i => ht n i
    refine ⟨I', h₁, h₂, fun n hn n' hn' => ?_⟩
    obtain ⟨σ, hσ, h⟩ := h₃ n hn n' hn'
    exact ⟨σ, by simpa using hσ, fun i hi => h ⟨i, hi⟩⟩
  have hstart : ∃ s, P 0 s := by
    obtain ⟨I, -, h₁, h₂⟩ := step 0 Set.univ Set.infinite_univ
    obtain ⟨n, hn⟩ := h₁.nonempty
    exact ⟨⟨I, n, 1⟩, h₁, h₂, hn, Nat.zero_le _, one_mem _⟩
  have hnext : ∀ r (s : {s // P r s}), ∃ s' : {s // P (r + 1) s}, ∀ i ∈ J r,
      s'.1.2.2 (t s'.1.2.1 i) = s.1.2.2 (t s.1.2.1 i) := by
    rintro r ⟨⟨I, n, g⟩, h₁, h₂, h₃, -, h₅⟩
    obtain ⟨I', k₁, k₂, k₃⟩ := step (r + 1) I h₁
    obtain ⟨n', hn', hr⟩ := k₂.exists_gt r
    obtain ⟨σ, hσ, h⟩ := h₂ n' (k₁ hn') n h₃
    exact ⟨⟨⟨I', n', g * σ⟩, k₂, k₃, hn', hr, mul_mem h₅ hσ⟩, fun i hi =>
      congrArg g (h i hi)⟩
  choose next hnext using hnext
  let s : ∀ r, {s // P r s} := fun r => Nat.rec ⟨hstart.choose, hstart.choose_spec⟩ next r
  have hs : ∀ i r r', Encodable.encode i < r → r ≤ r' →
      (s r').1.2.2 (t (s r').1.2.1 i) = (s r).1.2.2 (t (s r).1.2.1 i) := by
    intro i r r' hi h
    induction r', h using Nat.le_induction with
    | base => rfl
    | succ r' h ih => exact (hnext r' (s r') i (hi.trans_le h)).trans ih
  refine ⟨fun i => (s (Encodable.encode i + 1)).1.2.2 (t (s (Encodable.encode i + 1)).1.2.1 i),
    fun F n₀ => ?_⟩
  set r := max n₀ (F.sup Encodable.encode + 1) with hr
  obtain ⟨-, -, -, h₄, h₅⟩ := (s r).2
  refine ⟨(s r).1.2.1, (le_max_left _ _).trans h₄, (s r).1.2.2, h₅, fun i hi => ?_⟩
  exact hs i _ r (Nat.lt_succ_self _)
    ((Nat.succ_le_succ (le_sup (f := Encodable.encode) hi)).trans (le_max_right _ _))

/-- Among infinitely many injective maps on a finite set there are `k` maps whose images meet only
in the images of the same elements. -/
theorem exists_separated {B : Finset ℕ} (g : ℕ → ℕ → ℕ) (hg : ∀ l, Set.InjOn (g l) B) (k : ℕ) :
    ∃ s : Fin k → ℕ, Function.Injective s ∧
      ∀ i j, i ≠ j → ∀ z ∈ B, ∀ z' ∈ B, g (s i) z = g (s j) z' → z = z' := by
  classical
  -- a largest set `C` on which infinitely many of the maps agree
  obtain ⟨C, hC, hmax⟩ := exists_max_image
    (B.powerset.filter fun C => ∃ ρ : ℕ → ℕ, {l | ∀ z ∈ C, g l z = ρ z}.Infinite) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, id, by simp [Set.infinite_univ]⟩⟩
  simp only [mem_filter, mem_powerset] at hC hmax
  obtain ⟨hCB, ρ, hI⟩ := hC
  set I := {l | ∀ z ∈ C, g l z = ρ z} with hIdef
  -- outside `C`, every value is taken only finitely many times
  have hfin : ∀ z ∈ B, z ∉ C → ∀ w, {l | l ∈ I ∧ g l z = w}.Finite := by
    intro z hz hzC w
    by_contra h
    have := hmax (insert z C) ⟨insert_subset hz hCB, Function.update ρ z w,
      Set.Infinite.mono (fun l hl => ?_) h⟩
    · rw [card_insert_of_notMem hzC] at this
      omega
    · intro z' hz'
      rcases mem_insert.1 hz' with rfl | hzC'
      · simpa using hl.2
      · have hne : z' ≠ z := by
          rintro rfl
          exact hzC hzC'
        rw [Function.update_of_ne hne]
        exact hl.1 z' hzC'
  have key : ∀ m : ℕ, ∃ T : Finset ℕ, #T = m ∧ (T : Set ℕ) ⊆ I ∧ ∀ l ∈ T, ∀ l' ∈ T, l ≠ l' →
      ∀ z ∈ B, ∀ z' ∈ B, g l z = g l' z' → z = z' := by
    intro m
    induction m with
    | zero => exact ⟨∅, by simp⟩
    | succ m ih =>
      obtain ⟨T, hT, hTI, hsep⟩ := ih
      -- the new map takes no old value outside `C`
      have hF : (⋃ z ∈ (↑(B \ C) : Set ℕ), ⋃ l' ∈ (T : Set ℕ), ⋃ z' ∈ (B : Set ℕ),
          {l | l ∈ I ∧ g l z = g l' z'}).Finite := by
        refine (finite_toSet _).biUnion fun z hz => T.finite_toSet.biUnion fun l' _ =>
          B.finite_toSet.biUnion fun z' _ => ?_
        rw [mem_coe, mem_sdiff] at hz
        exact hfin z hz.1 hz.2 _
      obtain ⟨l, hl, hl'⟩ := (hI.sdiff (hF.union T.finite_toSet)).nonempty
      have hnew : ∀ l' ∈ T, ∀ z ∈ B, ∀ z' ∈ B, g l z = g l' z' → z = z' := by
        intro l' hlT z hz z' hz' e
        have hzC : z ∈ C := by
          by_contra hzC
          exact hl' (Or.inl (Set.mem_biUnion (mem_coe.2 (mem_sdiff.2 ⟨hz, hzC⟩))
            (Set.mem_biUnion (mem_coe.2 hlT) (Set.mem_biUnion (mem_coe.2 hz') ⟨hl, e⟩))))
        refine hg l' hz hz' ?_
        rw [← e, hl z hzC, hTI hlT z hzC]
      have hlT : l ∉ T := fun h => hl' (Or.inr h)
      refine ⟨insert l T, by rw [card_insert_of_notMem hlT, hT], ?_, ?_⟩
      · rw [coe_insert]
        exact Set.insert_subset hl hTI
      · intro l₁ h₁ l₂ h₂ hne z hz z' hz' e
        rcases mem_insert.1 h₁ with rfl | k₁ <;> rcases mem_insert.1 h₂ with rfl | k₂
        · exact absurd rfl hne
        · exact hnew l₂ k₂ z hz z' hz' e
        · exact (hnew l₁ k₁ z' hz' z hz e.symm).symm
        · exact hsep l₁ k₁ l₂ k₂ hne z hz z' hz' e
  obtain ⟨T, hT, -, hsep⟩ := key k
  refine ⟨fun i => T.orderEmbOfFin hT i, (T.orderEmbOfFin hT).injective, fun i j hij => ?_⟩
  exact hsep _ (T.orderEmbOfFin_mem hT i) _ (T.orderEmbOfFin_mem hT j)
    fun e => hij ((T.orderEmbOfFin hT).injective e)

/-! ### Values of tuples, and conjugation -/

@[simp]
theorem mem_vals {t : β → ℕ} {z : ℕ} : z ∈ vals t ↔ ∃ i, t i = z := by simp [vals]

theorem vals_comp (g : ℕ → ℕ) (t : β → ℕ) : vals (g ∘ t) = (vals t).image g := by
  simp [vals, image_image]

@[simp]
theorem mem_init {e : ℕ → β → ℕ} {m z : ℕ} : z ∈ init e m ↔ ∃ j < m, ∃ i, e j i = z := by
  simp [init]

theorem init_mono (e : ℕ → β → ℕ) : Monotone (init e) := fun m m' h z hz => by
  rw [mem_init] at hz ⊢
  obtain ⟨j, hj, i, hi⟩ := hz
  exact ⟨j, hj.trans_le h, i, hi⟩

theorem init_succ (e : ℕ → β → ℕ) (m : ℕ) : init e (m + 1) = init e m ∪ vals (e m) := by
  ext z
  simp only [mem_init, mem_union, mem_vals, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨j, hj | rfl, h⟩
    exacts [.inl ⟨j, hj, h⟩, .inr h]
  · rintro (⟨j, hj, h⟩ | h)
    exacts [⟨j, .inl hj, h⟩, ⟨m, .inr rfl, h⟩]

/-- The first members of a sequence that is the image of another one under a map. -/
theorem init_image {e e' : ℕ → β → ℕ} {m : ℕ} {g : ℕ → ℕ} (h : ∀ j < m, ∀ i, g (e j i) = e' j i) :
    (init e m).image g = init e' m := by
  ext z
  simp only [mem_image, mem_init]
  constructor
  · rintro ⟨_, ⟨j, hj, i, rfl⟩, rfl⟩
    exact ⟨j, hj, i, (h j hj i).symm⟩
  · rintro ⟨j, hj, i, rfl⟩
    exact ⟨_, ⟨j, hj, i, rfl⟩, h j hj i⟩

theorem vals_image {t t' : β → ℕ} {g : ℕ → ℕ} (h : ∀ i, g (t i) = t' i) :
    (vals t).image g = vals t' := by
  rw [← vals_comp, show g ∘ t = t' from funext h]

/-- Conjugation maps the stabilizer of a hull to the stabilizer of the image. -/
theorem conj_mem_autFix (hS : Rich S) {g g₀ : Equiv.Perm ℕ} (hg : g ∈ S.autFix ∅) {X X' : Finset ℕ}
    (hX : X.image g = X') (h : g₀ ∈ S.autFix (S.hull Set.univ X : Set ℕ)) :
    g * g₀ * g⁻¹ ∈ S.autFix (S.hull Set.univ X' : Set ℕ) := by
  subst hX
  have h₀ := (mem_autFix_iff.1 h).1
  refine mem_autFix_iff.2 ⟨mul_mem (mul_mem hg h₀) (inv_mem hg), fun z hz => ?_⟩
  rw [mem_coe, hull_image_perm hS.good hg, mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  change g (g₀ (g.symm (g w))) = g w
  rw [g.symm_apply_apply, apply_of_mem_autFix h (mem_coe.2 hw)]

/-- The limit lemma for a finite family of indices. -/
theorem exists_limit_finite {S : Str ℕ} {ι κ : Type*} [Finite κ] {t : ℕ → ι → ℕ} {t' : ι → ℕ}
    (h : ∀ (J : Finset ι) (n₀ : ℕ), ∃ n ≥ n₀, ∃ g ∈ S.autFix ∅, ∀ i ∈ J, g (t n i) = t' i)
    (q : κ → ι) (n₀ : ℕ) : ∃ n ≥ n₀, ∃ g ∈ S.autFix ∅, ∀ i, g (t n (q i)) = t' (q i) := by
  obtain ⟨n, hn, g, hg, h'⟩ := h (Set.finite_range q).toFinset n₀
  exact ⟨n, hn, g, hg, fun i => h' _ ((Set.finite_range q).mem_toFinset.2 ⟨i, rfl⟩)⟩

/-! ### The path -/

omit [Fintype α] in
/-- **A path in the tree.** The sequence `c` consists of the tuples on an infinite path, and
`c' j l`, for `l = 0, 1, …`, are siblings of `c j` that are conjugate to it over the hull of the
tuples before it. -/
theorem Rich.exists_path (hS : Rich S) {φ : (α → ℕ) → (β → ℕ) → Prop} {k : ℕ} {b : List ℕ → β → ℕ}
    (hb : ∀ s i, S.lev (b s i) = 0)
    (h₁ : ∀ (s : List ℕ) (I : Finset ℕ), #I = k →
      ¬ ∃ x : α → ℕ, (∀ i, S.lev (x i) = 0) ∧ ∀ i ∈ I, φ x (b (s ++ [i])))
    (h₂ : ∀ s : List ℕ, ∃ x : α → ℕ, (∀ i, S.lev (x i) = 0) ∧
      ∀ t, t <+: s → t ≠ [] → φ x (b t)) :
    ∃ (c : ℕ → β → ℕ) (c' : ℕ → ℕ → β → ℕ), (∀ j i, S.lev (c j i) = 0) ∧
      (∀ j l i, S.lev (c' j l i) = 0) ∧
      (∀ j l, ∃ g ∈ S.autFix (S.hull Set.univ (init c j) : Set ℕ), ∀ i, g (c j i) = c' j l i) ∧
      (∀ j (I : Finset ℕ), #I = k → ¬ ∃ x : α → ℕ, (∀ i, S.lev (x i) = 0) ∧ ∀ l ∈ I, φ x (c' j l)) ∧
      ∀ n, ∃ x : α → ℕ, (∀ i, S.lev (x i) = 0) ∧ ∀ j < n, φ x (c j) := by
  -- infinitely many conjugate children of a node `s` over a finite set `E`
  have h := fun (s : List ℕ) (E : Finset ℕ) => hS.exists_infinite_conj E Set.infinite_univ
    (fun i => b (s ++ [i])) fun i => hb _
  choose J _ hJ hconj using h
  let child : List ℕ → Finset ℕ → ℕ → ℕ := fun s E l => (hJ s E).natEmbedding (J s E) l
  have hchild : ∀ s E l, child s E l ∈ J s E := fun s E l => ((hJ s E).natEmbedding _ l).2
  have hinj : ∀ s E, Function.Injective (child s E) := fun s E =>
    Subtype.val_injective.comp ((hJ s E).natEmbedding _).injective
  -- the nodes of the path, together with the tuples before them
  let node : ℕ → List ℕ × Finset ℕ := fun j => Nat.rec ([], ∅) (fun _ p =>
    (p.1 ++ [child p.1 (S.hull Set.univ p.2) 0],
      p.2 ∪ vals (b (p.1 ++ [child p.1 (S.hull Set.univ p.2) 0])))) j
  let c : ℕ → β → ℕ := fun j => b (node (j + 1)).1
  have hnode : ∀ j, (node (j + 1)).1 =
    (node j).1 ++ [child (node j).1 (S.hull Set.univ (node j).2) 0] := fun _ => rfl
  have hinit : ∀ j, (node j).2 = init c j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [init_succ, ← ih]
  have hpre : ∀ j n, j ≤ n → (node j).1 <+: (node n).1 := by
    intro j n hjn
    induction n, hjn using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ n _ ih => exact ih.trans (hnode n ▸ List.prefix_append _ _)
  refine ⟨c, fun j l => b ((node j).1 ++ [child (node j).1 (S.hull Set.univ (node j).2) l]),
    fun j i => hb _ _, fun j l i => hb _ _, fun j l => ?_, fun j I hI => ?_, fun n => ?_⟩
  · rw [← hinit]
    exact hconj _ _ _ (hchild _ _ 0) _ (hchild _ _ l)
  · rintro ⟨x, hx, h⟩
    refine h₁ (node j).1 (I.image (child (node j).1 (S.hull Set.univ (node j).2)))
      (by rw [card_image_of_injective _ (hinj _ _), hI]) ⟨x, hx, fun i hi => ?_⟩
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hi
    exact h l hl
  · obtain ⟨x, hx, h⟩ := h₂ (node n).1
    exact ⟨x, hx, fun j hj => h _ (hpre (j + 1) n hj) (by rw [hnode]; simp)⟩

/-- **The first limit.** The path can be chosen such that one tuple `x` satisfies the relation with
all its members. -/
theorem Rich.exists_path_solution (hS : Rich S) {φ : (α → ℕ) → (β → ℕ) → Prop}
    (hφ : ∀ σ ∈ S.autFix ∅, ∀ x y, φ x y → φ (σ ∘ x) (σ ∘ y)) {k : ℕ} {b : List ℕ → β → ℕ}
    (hb : ∀ s i, S.lev (b s i) = 0)
    (h₁ : ∀ (s : List ℕ) (I : Finset ℕ), #I = k →
      ¬ ∃ x : α → ℕ, (∀ i, S.lev (x i) = 0) ∧ ∀ i ∈ I, φ x (b (s ++ [i])))
    (h₂ : ∀ s : List ℕ, ∃ x : α → ℕ, (∀ i, S.lev (x i) = 0) ∧
      ∀ t, t <+: s → t ≠ [] → φ x (b t)) :
    ∃ (x : α → ℕ) (c : ℕ → β → ℕ) (c' : ℕ → ℕ → β → ℕ), (∀ i, S.lev (x i) = 0) ∧
      (∀ j i, S.lev (c j i) = 0) ∧
      (∀ j l, ∃ g ∈ S.autFix (S.hull Set.univ (init c j) : Set ℕ), ∀ i, g (c j i) = c' j l i) ∧
      (∀ j (I : Finset ℕ), #I = k → ¬ ∃ x : α → ℕ, (∀ i, S.lev (x i) = 0) ∧ ∀ l ∈ I, φ x (c' j l)) ∧
      ∀ j, φ x (c j) := by
  obtain ⟨c, c', hc, hc', p₁, p₂, p₃⟩ := hS.exists_path hb h₁ h₂
  choose x hx hxc using p₃
  obtain ⟨t, ht⟩ := hS.exists_limit (ι := α ⊕ (ℕ × β) ⊕ (ℕ × ℕ × β))
    (fun n => Sum.elim (x n) (Sum.elim (fun p => c p.1 p.2) fun p => c' p.1 p.2.1 p.2.2)) (by
      rintro n (i | i | i)
      exacts [hx n i, hc _ _, hc' _ _ _])
  have hlev : ∀ i, S.lev (t i) = 0 := by
    intro i
    obtain ⟨n, -, g, hg, h⟩ := exists_limit_finite ht (fun _ : Unit => i) 0
    rw [← h (), hg.1]
    rcases i with i | i | i
    exacts [hx n i, hc _ _, hc' _ _ _]
  refine ⟨fun i => t (.inl i), fun j i => t (.inr (.inl (j, i))),
    fun j l i => t (.inr (.inr (j, l, i))), fun i => hlev _, fun j i => hlev _, fun j l => ?_,
    fun j I hI => ?_, fun j => ?_⟩
  · obtain ⟨n, -, g, hg, h⟩ := exists_limit_finite ht (κ := (Fin (j + 1) × β) ⊕ β)
      (Sum.elim (fun p => .inr (.inl (p.1, p.2))) fun i => .inr (.inr (j, l, i))) 0
    obtain ⟨g₀, hg₀, h₀⟩ := p₁ j l
    have hc₁ : ∀ j' ≤ j, ∀ i, g (c j' i) = t (.inr (.inl (j', i))) := fun j' hj' i =>
      h (.inl (⟨j', Nat.lt_succ_of_le hj'⟩, i))
    refine ⟨_, conj_mem_autFix hS hg (init_image fun j' hj' i => hc₁ j' hj'.le i) hg₀,
      fun i => ?_⟩
    change g (g₀ (g.symm (t (.inr (.inl (j, i)))))) = _
    rw [← hc₁ j le_rfl i, g.symm_apply_apply, h₀]
    exact h (.inr i)
  · rintro ⟨x', hx', hxI⟩
    obtain ⟨n, -, g, hg, h⟩ := exists_limit_finite ht (κ := I × β)
      (fun p => .inr (.inr (j, p.1, p.2))) 0
    refine p₂ j I hI ⟨⇑(g⁻¹) ∘ x', fun i => ((inv_mem hg).1 _).trans (hx' i), fun l hl => ?_⟩
    have := hφ _ (inv_mem hg) _ _ (hxI l hl)
    rwa [show (g⁻¹ : Equiv.Perm ℕ) ∘ (fun i => t (.inr (.inr (j, l, i)))) = c' j l from
      funext fun i => (Equiv.Perm.inv_eq_iff_eq).2 (h (⟨l, hl⟩, i)).symm] at this
  · obtain ⟨n, hn, g, hg, h⟩ := exists_limit_finite ht (κ := α ⊕ β)
      (Sum.elim .inl fun i => .inr (.inl (j, i))) (j + 1)
    have := hφ g hg _ _ (hxc n j hn)
    rwa [show g ∘ x n = fun i => t (.inl i) from funext fun i => h (.inl i),
      show g ∘ c j = fun i => t (.inr (.inl (j, i))) from funext fun i => h (.inr i)] at this

/-- **A subsequence.** A sequence of tuples of points has a subsequence in which every member is
conjugate to all later ones over the hull of the members before it and a given finite set. -/
theorem Rich.exists_subsequence (hS : Rich S) (F : Finset ℕ) {c : ℕ → β → ℕ}
    (hc : ∀ j i, S.lev (c j i) = 0) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ m m', m < m' →
      ∃ g ∈ S.autFix (S.hull Set.univ (F ∪ init (fun m => c (q m)) m) : Set ℕ),
        ∀ i, g (c (q m') i) = c (q m) i := by
  have h := fun (I : {I : Set ℕ // I.Infinite}) (E : Finset ℕ) =>
    hS.exists_infinite_conj (S.hull Set.univ E) I.2 c hc
  choose J hJI hJ hconj using h
  have hmin : ∀ I E, ∃ j ∈ J I E, (J I E ∩ Set.Ioi j).Infinite := fun I E => by
    obtain ⟨j, hj⟩ := (hJ I E).nonempty
    refine ⟨j, hj, ?_⟩
    have := (hJ I E).sdiff (Set.finite_Iic j)
    rwa [Set.sdiff_eq, Set.compl_Iic] at this
  choose q hqJ hq using hmin
  -- the recursion: an infinite set of indices and the finite set over which we choose next
  let s : ℕ → {I : Set ℕ // I.Infinite} × Finset ℕ := fun m =>
    Nat.rec (⟨Set.univ, Set.infinite_univ⟩, F)
      (fun _ p => (⟨_, hq p.1 p.2⟩, p.2 ∪ vals (c (q p.1 p.2)))) m
  let r : ℕ → ℕ := fun m => q (s m).1 (s m).2
  have hs : ∀ m, (s m).2 = F ∪ init (fun m => c (r m)) m := by
    intro m
    induction m with
    | zero => simp [s, init]
    | succ m ih =>
      rw [init_succ, ← union_assoc, ← ih]
  have hsub : ∀ m m', m ≤ m' → ((s m').1 : Set ℕ) ⊆ (s m).1 := by
    intro m m' h
    induction m', h using Nat.le_induction with
    | base => exact subset_rfl
    | succ m' _ ih => exact fun j hj => ih (hJI _ _ hj.1)
  have hlater : ∀ m m', m < m' → r m' ∈ J (s m).1 (s m).2 ∩ Set.Ioi (r m) := fun m m' h =>
    hsub (m + 1) m' h (hJI _ _ (hqJ (s m').1 (s m').2))
  refine ⟨r, fun m m' h => (hlater m m' h).2, fun m m' h => ?_⟩
  rw [← hs]
  exact hconj _ _ _ (hlater m m' h).1 _ (hqJ _ _)

/-- **The second limit.** This is the configuration of `Row`, but instead of the maps `σ j` there
are for every `m` automorphisms that agree with them on the hull of the first `m` members of the
sequence and `y`. -/
theorem Rich.exists_row_aux (hS : Rich S) {φ : (α → ℕ) → (β → ℕ) → Prop}
    (hφ : ∀ σ ∈ S.autFix ∅, ∀ x y, φ x y → φ (σ ∘ x) (σ ∘ y)) {k : ℕ} {b : List ℕ → β → ℕ}
    (hb : ∀ s i, S.lev (b s i) = 0)
    (h₁ : ∀ (s : List ℕ) (I : Finset ℕ), #I = k →
      ¬ ∃ x : α → ℕ, (∀ i, S.lev (x i) = 0) ∧ ∀ i ∈ I, φ x (b (s ++ [i])))
    (h₂ : ∀ s : List ℕ, ∃ x : α → ℕ, (∀ i, S.lev (x i) = 0) ∧
      ∀ t, t <+: s → t ≠ [] → φ x (b t)) :
    ∃ (x : α → ℕ) (e : ℕ → β → ℕ) (y : β → ℕ) (y' : Fin k → β → ℕ), (∀ i, S.lev (x i) = 0) ∧
      (∀ m i, S.lev (e m i) = 0) ∧ (∀ i, S.lev (y i) = 0) ∧ φ x y ∧
      (¬ ∃ x' : α → ℕ, (∀ i, S.lev (x' i) = 0) ∧ ∀ j, φ x' (y' j)) ∧
      (∀ m, ∃ g ∈ S.autFix (S.hull Set.univ (vals x ∪ init e m) : Set ℕ), ∀ i, g (y i) = e m i) ∧
      ∀ m, ∃ γ : Fin k → Equiv.Perm ℕ, (∀ j, γ j ∈ S.autFix (S.hull Set.univ (init e m) : Set ℕ)) ∧
        (∀ j i, γ j (y i) = y' j i) ∧ ∀ i j, i ≠ j → ∀ z ∈ S.hull Set.univ (init e m ∪ vals y),
          ∀ z' ∈ S.hull Set.univ (init e m ∪ vals y), γ i z = γ j z' → z = z' := by
  obtain ⟨x, c, c', hx, hc, p₁, p₂, p₃⟩ := hS.exists_path_solution hφ hb h₁ h₂
  obtain ⟨q, hq, hconj⟩ := hS.exists_subsequence (vals x) hc
  set e : ℕ → β → ℕ := fun m => c (q m) with he
  choose G hG hGc using p₁
  have huniv : ∀ X : Finset ℕ, (X : Set ℕ) ⊆ Set.univ := fun X => Set.subset_univ _
  -- the copies of the member with the number `n`
  have hsep := fun n => exists_separated (B := S.hull Set.univ (init e n ∪ vals (e n)))
    (fun l => G (q n) l) (fun l => (G (q n) l).injective.injOn) k
  choose s hs hsep using hsep
  set γ : ℕ → Fin k → Equiv.Perm ℕ := fun n j => G (q n) (s n j) with hγdef
  have hγ : ∀ m n, m ≤ n → ∀ j, γ n j ∈ S.autFix (S.hull Set.univ (init e m) : Set ℕ) := by
    intro m n hmn j
    refine autFix_anti (coe_subset.2 (hS.good.hull_mono (huniv _) fun z hz => ?_)) (hG (q n) _)
    obtain ⟨i, hi, l, rfl⟩ := mem_init.1 hz
    exact mem_init.2 ⟨q i, hq (hi.trans_le hmn), l, rfl⟩
  obtain ⟨t, ht⟩ := hS.exists_limit (ι := α ⊕ (ℕ × β) ⊕ β ⊕ (Fin k × β))
    (fun n => Sum.elim x (Sum.elim (fun p => e p.1 p.2) (Sum.elim (e n)
      fun p => γ n p.1 (e n p.2)))) (by
      rintro n (i | i | i | i)
      exacts [hx i, hc _ _, hc _ _, ((hG _ _).1 _).trans (hc _ _)])
  have hlev : ∀ i, S.lev (t i) = 0 := by
    intro i
    obtain ⟨n, -, g, hg, h⟩ := exists_limit_finite ht (fun _ : Unit => i) 0
    rw [← h (), hg.1]
    rcases i with i | i | i | i
    exacts [hx i, hc _ _, hc _ _, ((hG _ _).1 _).trans (hc _ _)]
  refine ⟨fun i => t (.inl i), fun j i => t (.inr (.inl (j, i))), fun i => t (.inr (.inr (.inl i))),
    fun j i => t (.inr (.inr (.inr (j, i)))), fun i => hlev _, fun j i => hlev _, fun i => hlev _,
    ?_, ?_, fun m => ?_, fun m => ?_⟩
  · obtain ⟨n, -, g, hg, h⟩ := exists_limit_finite ht (κ := α ⊕ β)
      (Sum.elim .inl fun i => .inr (.inr (.inl i))) 0
    have := hφ g hg _ _ (p₃ (q n))
    rwa [show g ∘ x = fun i => t (.inl i) from funext fun i => h (.inl i),
      show g ∘ c (q n) = fun i => t (.inr (.inr (.inl i))) from funext fun i => h (.inr i)] at this
  · rintro ⟨x', hx', hxI⟩
    obtain ⟨n, -, g, hg, h⟩ := exists_limit_finite ht (κ := Fin k × β)
      (fun p => .inr (.inr (.inr p))) 0
    refine p₂ (q n) (univ.image (s n)) (by rw [card_image_of_injective _ (hs n), card_fin])
      ⟨⇑(g⁻¹) ∘ x', fun i => ((inv_mem hg).1 _).trans (hx' i), fun l hl => ?_⟩
    obtain ⟨j, -, rfl⟩ := mem_image.1 hl
    have := hφ _ (inv_mem hg) _ _ (hxI j)
    rwa [show (g⁻¹ : Equiv.Perm ℕ) ∘ (fun i => t (.inr (.inr (.inr (j, i))))) = c' (q n) (s n j)
      from funext fun i => (Equiv.Perm.inv_eq_iff_eq).2
        ((congrArg g (hGc (q n) (s n j) i)).symm.trans (h (j, i))).symm] at this
  · obtain ⟨n, hn, g, hg, h⟩ := exists_limit_finite ht (κ := α ⊕ (Fin (m + 1) × β) ⊕ β)
      (Sum.elim .inl (Sum.elim (fun p => .inr (.inl (p.1, p.2))) fun i => .inr (.inr (.inl i))))
      (m + 1)
    obtain ⟨g₀, hg₀, h₀⟩ := hconj m n hn
    have he' : ∀ j ≤ m, ∀ i, g (e j i) = t (.inr (.inl (j, i))) := fun j hj i =>
      h (.inr (.inl (⟨j, Nat.lt_succ_of_le hj⟩, i)))
    have hx' : ∀ i, g (x i) = t (.inl i) := fun i => h (.inl i)
    have hy : ∀ i, g (e n i) = t (.inr (.inr (.inl i))) := fun i => h (.inr (.inr i))
    refine ⟨_, conj_mem_autFix hS hg (?_ : (vals x ∪ init e m).image g = _) hg₀, fun i => ?_⟩
    · rw [image_union, vals_image hx', init_image fun j hj i => he' j hj.le i]
    · change g (g₀ (g.symm (t (.inr (.inr (.inl i)))))) = t (.inr (.inl (m, i)))
      rw [← hy, ← he' m le_rfl i, g.symm_apply_apply, h₀ i]
  · obtain ⟨n, hn, g, hg, h⟩ := exists_limit_finite ht (κ := (Fin m × β) ⊕ β ⊕ (Fin k × β))
      (Sum.elim (fun p => .inr (.inl (p.1, p.2))) (Sum.elim (fun i => .inr (.inr (.inl i)))
        fun p => .inr (.inr (.inr p)))) m
    have hinit : (init e m).image g = init (fun j i => t (.inr (.inl (j, i)))) m :=
      init_image fun j hj i => h (.inl (⟨j, hj⟩, i))
    have hy : ∀ i, g (e n i) = t (.inr (.inr (.inl i))) := fun i => h (.inr (.inl i))
    have hy' : ∀ j i, g (γ n j (e n i)) = t (.inr (.inr (.inr (j, i)))) := fun j i =>
      h (.inr (.inr (j, i)))
    have hvals : (vals (e n)).image g = vals fun i => t (.inr (.inr (.inl i))) := vals_image hy
    refine ⟨fun j => g * γ n j * g⁻¹, fun j => conj_mem_autFix hS hg hinit (hγ m n hn j),
      fun j i => ?_, fun i j hij z hz z' hz' h' => ?_⟩
    · change g (γ n j (g.symm (t (.inr (.inr (.inl i)))))) = t (.inr (.inr (.inr (j, i))))
      rw [← hy, g.symm_apply_apply, hy']
    · rw [← hinit, ← hvals, ← image_union, hull_image_perm hS.good hg, mem_image] at hz hz'
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨w', hw', rfl⟩ := hz'
      have hsub := hS.good.hull_mono (huniv _) (union_subset_union_left (t := vals (e n))
        (init_mono e hn))
      change g (γ n i (g.symm (g w))) = g (γ n j (g.symm (g w'))) at h'
      rw [g.symm_apply_apply, g.symm_apply_apply] at h'
      exact congrArg g (hsep n i j hij w (hsub hw) w' (hsub hw') (g.injective h'))

theorem mem_hulls {X : ℕ → Finset ℕ} {z : ℕ} :
    z ∈ hulls S X ↔ ∃ m, z ∈ S.hull Set.univ (X m) := by
  simp [hulls]

theorem monotone_hull (hS : Rich S) {X : ℕ → Finset ℕ} (hX : Monotone X) :
    Monotone fun m => S.hull Set.univ (X m) := fun _ _ h =>
  hS.good.hull_mono (Set.subset_univ _) (hX h)

/-- A finite subset of the union of an increasing sequence of hulls is contained in one of them. -/
theorem exists_subset_hull (hS : Rich S) {X : ℕ → Finset ℕ} (hX : Monotone X) {Y : Finset ℕ}
    (hY : (Y : Set ℕ) ⊆ hulls S X) : ∃ m₀, ∀ m ≥ m₀, Y ⊆ S.hull Set.univ (X m) := by
  have h : ∀ z : ℕ, ∃ m, z ∈ Y → z ∈ S.hull Set.univ (X m) := fun z => by
    by_cases hz : z ∈ Y
    · obtain ⟨m, hm⟩ := mem_hulls.1 (hY (mem_coe.2 hz))
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose r hr using h
  exact ⟨Y.sup r, fun m hm z hz => monotone_hull hS hX ((le_sup hz).trans hm) (hr z hz)⟩

/-- **One row of a tree.** -/
theorem Rich.exists_row (hS : Rich S) {φ : (α → ℕ) → (β → ℕ) → Prop}
    (hφ : ∀ σ ∈ S.autFix ∅, ∀ x y, φ x y → φ (σ ∘ x) (σ ∘ y)) {k : ℕ} {b : List ℕ → β → ℕ}
    (hb : ∀ s i, S.lev (b s i) = 0)
    (h₁ : ∀ (s : List ℕ) (I : Finset ℕ), #I = k →
      ¬ ∃ x : α → ℕ, (∀ i, S.lev (x i) = 0) ∧ ∀ i ∈ I, φ x (b (s ++ [i])))
    (h₂ : ∀ s : List ℕ, ∃ x : α → ℕ, (∀ i, S.lev (x i) = 0) ∧
      ∀ t, t <+: s → t ≠ [] → φ x (b t)) : Nonempty (Row S φ k) := by
  classical
  obtain ⟨x, e, y, y', hx, he, hy, hxy, hno, hconj, hcop⟩ := hS.exists_row_aux hφ hb h₁ h₂
  choose γ hγ hγy hsep using hcop
  set X : ℕ → Finset ℕ := fun m => init e m ∪ vals y with hXdef
  have hX : Monotone X := fun m m' h => union_subset_union_left (init_mono e h)
  have huniv : ∀ Y : Finset ℕ, (Y : Set ℕ) ⊆ Set.univ := fun Y => Set.subset_univ _
  -- the values of the maps for large `m` lie in a finite set
  have hlim : ∀ j, ∀ z ∈ hulls S X, ∃ w,
      ∀ᶠ m in (Filter.hyperfilter ℕ : Filter ℕ), γ m j z = w := by
    intro j z hz
    obtain ⟨m₀, hm₀⟩ := mem_hulls.1 hz
    have h : ∀ᶠ m in (Filter.hyperfilter ℕ : Filter ℕ),
        ∃ w ∈ (S.hull Set.univ (init e m₀ ∪ vals (y' j)) : Set ℕ), γ m j z = w := by
      refine (Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
        (Filter.eventually_ge_atTop m₀)).mono fun m hm => ⟨_, ?_, rfl⟩
      have him : (X m₀).image (γ m j) = init e m₀ ∪ vals (y' j) := by
        rw [image_union, vals_image (hγy m j), init_image fun l hl i =>
          apply_of_mem_autFix (hγ m j) (mem_coe.2 (hS.good.subset_hull (huniv _)
            (mem_init.2 ⟨l, hl.trans_le hm, i, rfl⟩)))]
      rw [← him, hull_image_perm hS.good (hγ m j)]
      exact mem_coe.2 (mem_image_of_mem _ hm₀)
    obtain ⟨w, -, hw⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_toSet _)).1 h
    exact ⟨w, hw⟩
  choose! σ hσ using hlim
  -- on finite sets the limit is one of the maps with an arbitrarily large number
  have key : ∀ Y : Finset ℕ, (Y : Set ℕ) ⊆ hulls S X → ∀ m₀, ∃ m ≥ m₀, ∀ j, ∀ z ∈ Y,
      γ m j z = σ j z := by
    intro Y hY m₀
    have h : ∀ᶠ m in (Filter.hyperfilter ℕ : Filter ℕ), ∀ j, ∀ z ∈ Y, γ m j z = σ j z :=
      Filter.eventually_all.2 fun j => (Filter.eventually_all_finset Y).2 fun z hz => hσ j z (hY hz)
    obtain ⟨m, hm, hm'⟩ := (h.and (Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
      (Filter.eventually_ge_atTop m₀))).exists
    exact ⟨m, hm', hm⟩
  have hyX : (vals y : Set ℕ) ⊆ hulls S X := fun z hz => mem_hulls.2 ⟨0, hS.good.subset_hull
    (huniv _) (mem_union_right _ hz)⟩
  have hσy : ∀ j, σ j ∘ y = y' j := by
    intro j
    obtain ⟨m, -, hm⟩ := key (vals y) hyX 0
    exact funext fun i => (hm j _ (mem_vals.2 ⟨i, rfl⟩)).symm.trans (hγy m j i)
  refine ⟨⟨x, e, y, σ, hx, he, hy, hxy, by simpa only [hσy] using hno, hconj, fun j z hz => ?_,
    fun j Y hY => ?_, fun i j hij z hz z' hz' h => ?_⟩⟩
  · obtain ⟨m₀, hm₀⟩ := mem_hulls.1 hz
    have hzX : z ∈ hulls S X :=
      mem_hulls.2 ⟨m₀, hS.good.hull_mono (huniv _) subset_union_left hm₀⟩
    obtain ⟨m, hm, h⟩ := key {z} (by simpa using hzX) m₀
    rw [← h j z (mem_singleton_self z)]
    exact apply_of_mem_autFix (hγ m j)
      (mem_coe.2 (hS.good.hull_mono (huniv _) (init_mono e hm) hm₀))
  · obtain ⟨m, -, h⟩ := key Y hY 0
    exact ⟨γ m j, (mem_autFix_iff.1 (hγ m j)).1, h j⟩
  · have hY : (({z, z'} : Finset ℕ) : Set ℕ) ⊆ hulls S X := by
      rw [coe_pair]
      exact Set.insert_subset hz (Set.singleton_subset_iff.2 hz')
    obtain ⟨m₀, hm₀⟩ := exists_subset_hull hS hX hY
    obtain ⟨m, hm, hm'⟩ := key _ hY m₀
    refine hsep m i j hij z (hm₀ m hm (by simp)) z' (hm₀ m hm (by simp)) ?_
    rw [hm' i z (by simp), hm' j z' (by simp), h]

end P0111
