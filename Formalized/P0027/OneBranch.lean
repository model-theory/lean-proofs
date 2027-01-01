module

public import Formalized.P0027.Sequence
public import Mathlib.Data.Set.Card

/-!
# P0027: adding one branch, the combinatorial part

This file contains the main step in the proof of Shelah's theorem, up to the question which sets
belong to an arithmetically closed family. Let `R` be a countable arithmetically closed family of
sets of natural numbers, and let `r` be a set that does not belong to `R`. The step gives a branch
`b ∉ R` and a larger countable family `R'` of the same kind that contains `b`, but not `r`. It says
how the sets in `R'` that are sparse along a given set are connected with `R`.

* `P0027.IsSparseWith j e A` and `P0027.IsSparse e A`: the set `A` is *`j`-sparse along `e`*, or
  *sparse along `e`*. If `e = {e₀ < e₁ < ⋯}`, then the first one means that `A` has at most
  `(eₙ + 2) ^ j` elements `v` with `eₙ ≤ v < eₙ₊₁`, for all `n`, and the second one means that this
  is true for some `j`.
* `P0027.IsNameSystem R 𝓣 𝓝 𝓦`: what the proof uses of the family `R`. Here `𝓣` and `𝓝` are the sets
  of the tree maps and of the names that belong to `R`, and `𝓦` is a countable set of operations on
  sets. Three of the conditions are lemmas with their own files, `Formalized.P0027.Decide`,
  `Formalized.P0027.Cover` and `Formalized.P0027.TreeMaps`. In `Formalized.P0027.Step` it is shown
  that every countable arithmetically closed family has all these properties.
* `P0027.Task` and `P0027.Task.Done`: the four kinds of tasks in the construction.
* `P0027.IsNameSystem.exists_done`: every task can be carried out in every step.
* `P0027.IsNameSystem.one_branch`: the result.
-/

@[expose] public section

open Set

namespace P0027

/-! ### Sparse sets -/

/-- The set `A` is *`j`-sparse along `e`*: it has at most `(p + 2) ^ j` elements `v` with
`p ≤ v < q`, for any two consecutive elements `p < q` of `e`. -/
def IsSparseWith (j : ℕ) (e A : Set ℕ) : Prop :=
  ∀ p ∈ e, ∀ q ∈ e, p < q → (∀ s ∈ e, ¬ (p < s ∧ s < q)) →
    {v ∈ A | p ≤ v ∧ v < q}.encard ≤ (((p + 2) ^ j : ℕ) : ℕ∞)

/-- The set `A` is *sparse along `e`*: it is `j`-sparse along `e` for some `j`. -/
def IsSparse (e A : Set ℕ) : Prop := ∃ j, IsSparseWith j e A

/-- The definition in terms of the enumeration `E 0 < E 1 < ⋯` of the set: `A` is `j`-sparse along
it if `A` has at most `(E n + 2) ^ j` elements `v` with `E n ≤ v < E (n + 1)`, for all `n`. -/
theorem isSparseWith_range {E : ℕ → ℕ} (hE : StrictMono E) {j : ℕ} {A : Set ℕ} :
    IsSparseWith j (range E) A ↔
      ∀ n, {v ∈ A | E n ≤ v ∧ v < E (n + 1)}.encard ≤ (((E n + 2) ^ j : ℕ) : ℕ∞) := by
  constructor
  · intro h n
    refine h _ ⟨n, rfl⟩ _ ⟨n + 1, rfl⟩ (hE n.lt_succ_self) ?_
    rintro _ ⟨i, rfl⟩ ⟨h1, h2⟩
    have h3 := hE.lt_iff_lt.1 h1
    have h4 := hE.lt_iff_lt.1 h2
    omega
  · rintro h _ ⟨n, rfl⟩ _ ⟨n', rfl⟩ hlt hc
    have h1 := hE.lt_iff_lt.1 hlt
    obtain rfl : n' = n + 1 := by
      by_contra hne
      exact hc _ ⟨n + 1, rfl⟩ ⟨hE n.lt_succ_self, hE (by omega)⟩
    exact h n

/-! ### What the proof uses of the family -/

/-- The properties of a countable arithmetically closed family `R` that the proof uses. The set `𝓣`
consists of the tree maps in `R`, the set `𝓝` consists of the names in `R`, and `𝓦` is a countable
set of operations that take sets to sets. -/
structure IsNameSystem (R : Set (Set ℕ)) (𝓣 : Set (ℕ → ℕ)) (𝓝 : Set (ℕ → Set ℕ))
    (𝓦 : Set (Set ℕ → Set ℕ)) : Prop where
  countable_family : R.Countable
  countable_names : 𝓝.Countable
  countable_ops : 𝓦.Countable
  isTreeMap : ∀ φ ∈ 𝓣, IsTreeMap φ
  isName : ∀ F ∈ 𝓝, IsName F
  id_mem : id ∈ 𝓣
  comp_mem : ∀ φ ∈ 𝓣, ∀ ψ ∈ 𝓣, φ ∘ ψ ∈ 𝓣
  pull_mem : ∀ F ∈ 𝓝, ∀ φ ∈ 𝓣, (fun m => F (φ m)) ∈ 𝓝
  /-- There are tree maps with any given value at the root. -/
  exists_root : ∀ a, ∃ φ ∈ 𝓣, φ 0 = a
  /-- Every member of `R` is the value of a name that is constant. -/
  const_mem : ∀ A ∈ R, (fun _ => A) ∈ 𝓝
  /-- The sets in a name in `R` belong to `R`. -/
  apply_mem : ∀ F ∈ 𝓝, ∀ m, F m ∈ R
  /-- The name whose value at `x` is `x`. -/
  pathName_mem : pathName ∈ 𝓝
  /-- The normal form, see `P0027.exists_decide`. After a tree map, the image of the value of a name
  under an operation in `𝓦` is the value of a name. -/
  decide : ∀ W ∈ 𝓦, ∀ G ∈ 𝓝, ∃ φ ∈ 𝓣, ∃ B ∈ 𝓝, ∀ x, IsBranch x →
    val B x = W (val G (hat φ x))
  /-- The covering lemma, see `P0027.exists_cover`. After a tree map, all values of a name that are
  `j`-sparse along `e` lie in one member of `R` that is sparse along `e`. -/
  cover : ∀ G ∈ 𝓝, ∀ e ∈ R, e.Infinite → 0 ∈ e → ∀ j, ∃ φ ∈ 𝓣, ∃ B ∈ R, IsSparse e B ∧
    ∀ x, IsBranch x → IsSparseWith j e (val G (hat φ x)) → val G (hat φ x) ⊆ B
  /-- The separation lemma, see `P0027.exists_separate`. If all sets of a name are finite, then
  after a tree map its values at two different branches have a finite intersection. -/
  separate : ∀ G ∈ 𝓝, (∀ m, (G m).Finite) → ∃ φ ∈ 𝓣, ∀ x y, IsBranch x → IsBranch y → x ≠ y →
    (val G (hat φ x) ∩ val G (hat φ y)).Finite

/-! ### The tasks -/

/-- The four kinds of tasks in the construction of the sequence `φ₀, φ₁, …`, for a given set
`F(bᵏ)`.

* `avoid X`, for `X = r` or `X ∈ R`: make `F(bᵏ)` different from `X`, if this is possible.
* `image W`, for an operation `W ∈ 𝓦`: make `W (F(bᵏ))` the value of a name.
* `cover e j`, for an infinite set `e ∈ R` with `0 ∈ e` and a number `j`: find a set `B ∈ R` that is
  sparse along `e` and contains `F(bᵏ)`, if `F(bᵏ)` is `j`-sparse along `e`.
* `separate j`, for a number `j`: if `F(bᵏ)` is `j`-sparse along `b`, make it the value of a name
  whose values at two different branches always have a finite intersection. -/
inductive Task (R : Set (Set ℕ)) (𝓦 : Set (Set ℕ → Set ℕ)) (r : Set ℕ) : Type
  | avoid (X : Set ℕ) (hX : X ∈ insert r R)
  | image (W : Set ℕ → Set ℕ) (hW : W ∈ 𝓦)
  | cover (e : Set ℕ) (he : e ∈ R) (hinf : e.Infinite) (h0 : 0 ∈ e) (j : ℕ)
  | separate (j : ℕ)

variable {R : Set (Set ℕ)} {𝓣 : Set (ℕ → ℕ)} {𝓝 : Set (ℕ → Set ℕ)} {𝓦 : Set (Set ℕ → Set ℕ)}
  {r : Set ℕ}

/-- There are only countably many tasks. -/
theorem Task.countable (hR : R.Countable) (hW : 𝓦.Countable) : Countable (Task R 𝓦 r) := by
  have := (hR.insert r).to_subtype
  have := hR.to_subtype
  have := hW.to_subtype
  let f : Task R 𝓦 r → ↥(insert r R) ⊕ 𝓦 ⊕ (R × ℕ) ⊕ ℕ
    | .avoid X hX => .inl ⟨X, hX⟩
    | .image W hW => .inr (.inl ⟨W, hW⟩)
    | .cover e he _ _ j => .inr (.inr (.inl (⟨e, he⟩, j)))
    | .separate j => .inr (.inr (.inr j))
  refine Function.Injective.countable (f := f) ?_
  rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> simp_all [f]

/-- `d.Done 𝓝 Ψ G ψ` says that the task `d` is carried out in the step `l` if we choose `φₗ = ψ`.
Here `G` is the name `F ∘ φₖₗ`, and `Ψ` is the map `φ₀ₗ`. Whatever is chosen later, `F(bᵏ)` will be
the value of `G` at `bˡ`, and `bˡ` will be `hat ψ x` for the branch `x = bˡ⁺¹`. For the task
`separate j` there are two possibilities: the values of `G` at the branches `hat ψ x` have finite
intersections, or `F(bᵏ)` will have too many elements between two consecutive elements of `b`, so
that it is not `j`-sparse along `b`. -/
def Task.Done (𝓝 : Set (ℕ → Set ℕ)) (d : Task R 𝓦 r) (Ψ : ℕ → ℕ) (G : ℕ → Set ℕ)
    (ψ : ℕ → ℕ) : Prop :=
  match d with
  | .avoid X _ => G 0 ≠ X → par (ψ 0) = 0 ∧ ∃ v < ψ 0, ¬ (v ∈ G 0 ↔ v ∈ X)
  | .image W _ => ∃ B ∈ 𝓝, ∀ x, IsBranch x → val B x = W (val G (hat ψ x))
  | .cover e _ _ _ j => ∃ B ∈ R, IsSparse e B ∧
      ∀ x, IsBranch x → IsSparseWith j e (val G (hat ψ x)) → val G (hat ψ x) ⊆ B
  | .separate j =>
      (∀ x y, IsBranch x → IsBranch y → x ≠ y → (val G (hat ψ x) ∩ val G (hat ψ y)).Finite) ∨
      (0 < ψ 0 ∧ ¬ {v ∈ G (par (ψ 0)) | Ψ (par (ψ 0)) ≤ v ∧ v < ψ 0}.encard ≤
        (((Ψ (par (ψ 0)) + 2) ^ j : ℕ) : ℕ∞))

/-- Every task can be carried out in every step. -/
theorem IsNameSystem.exists_done (H : IsNameSystem R 𝓣 𝓝 𝓦) (d : Task R 𝓦 r) (Ψ : ℕ → ℕ)
    {G : ℕ → Set ℕ} (hG : G ∈ 𝓝) : ∃ ψ ∈ 𝓣, d.Done 𝓝 Ψ G ψ := by
  classical
  obtain X | W | ⟨e, he, hinf, h0, j⟩ | j := d
  · by_cases h : G 0 = X
    · exact ⟨id, H.id_mem, fun h' => absurd h h'⟩
    · obtain ⟨v, hv⟩ : ∃ v, ¬ (v ∈ G 0 ↔ v ∈ X) := by
        by_contra! h'; exact h (Set.ext h')
      obtain ⟨a, hva, -, hpa⟩ := exists_child 0 v
      obtain ⟨ψ, hψ, h0⟩ := H.exists_root a
      exact ⟨ψ, hψ, fun _ => ⟨by rw [h0, hpa], v, by rwa [h0], hv⟩⟩
  · exact H.decide W ‹_› G hG
  · exact H.cover G hG e he hinf h0 j
  · by_cases h : ∀ m, (G m).Finite
    · obtain ⟨ψ, hψ, h'⟩ := H.separate G hG h
      exact ⟨ψ, hψ, .inl h'⟩
    · -- some set `G p` is infinite: there is a child `a` of `p` with too many elements below it
      obtain ⟨p, hp⟩ := not_forall.1 h
      have hinf : {v ∈ G p | Ψ p ≤ v}.Infinite := by
        intro hfin
        refine hp ((hfin.union (finite_lt_nat (Ψ p))).subset fun v hv => ?_)
        rcases le_or_gt (Ψ p) v with h1 | h1
        exacts [.inl ⟨hv, h1⟩, .inr h1]
      obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq ((Ψ p + 2) ^ j + 1)
      obtain ⟨a, hsa, ha, hpa⟩ := exists_child p (s.sup _root_.id)
      obtain ⟨ψ, hψ, h0⟩ := H.exists_root a
      refine ⟨ψ, hψ, .inr ⟨by rwa [h0], ?_⟩⟩
      rw [h0, hpa, not_le]
      have hsub : (s : Set ℕ) ⊆ {v ∈ G p | Ψ p ≤ v ∧ v < a} := fun v hv =>
        ⟨(hs hv).1, (hs hv).2, (Finset.le_sup (f := _root_.id) hv).trans_lt hsa⟩
      refine lt_of_lt_of_le ?_ (encard_le_encard hsub)
      rw [encard_coe_eq_coe_finsetCard, hcard]
      exact_mod_cast Nat.lt_succ_self _

/-! ### The result -/

/-- **Adding one branch.** Let `R` be a family with the properties above, and let `r` be a set that
does not belong to `R`. Then there are a branch `b ∉ R` and a countable family `R'` that contains
`R` and `b`, but not `r`, with the following properties.

* Any two members of `R'` are values of names in `R` at one and the same branch, and all values of
  names in `R` at this branch belong to `R'`. Moreover, `R'` is closed under the operations in `𝓦`.
  (In `Formalized.P0027.Step` we use this to show that `R'` is arithmetically closed.)
* If `A ∈ R'` is sparse along an infinite set `e ∈ R` with `0 ∈ e`, then `A ⊆ B` for some `B ∈ R`
  that is also sparse along `e`.
* If `A ∈ R'` is sparse along `b`, then it is the value of a name `F` in `R` at some branch in `R'`
  that does not belong to `R`, and the values of `F` at two different branches always have a finite
  intersection. -/
theorem IsNameSystem.one_branch (H : IsNameSystem R 𝓣 𝓝 𝓦) (hr : r ∉ R) :
    ∃ b, IsBranch b ∧ b ∉ R ∧ ∃ R' : Set (Set ℕ), R'.Countable ∧ R ⊆ R' ∧ b ∈ R' ∧ r ∉ R' ∧
      (∀ A ∈ R', ∀ A' ∈ R', ∃ x, IsBranch x ∧ (∀ F ∈ 𝓝, val F x ∈ R') ∧
        ∃ F ∈ 𝓝, ∃ F' ∈ 𝓝, A = val F x ∧ A' = val F' x) ∧
      (∀ W ∈ 𝓦, ∀ A ∈ R', W A ∈ R') ∧
      (∀ A ∈ R', ∀ e ∈ R, e.Infinite → 0 ∈ e → IsSparse e A →
        ∃ B ∈ R, IsSparse e B ∧ A ⊆ B) ∧
      (∀ A ∈ R', IsSparse b A → ∃ F ∈ 𝓝, ∃ x ∈ R', IsBranch x ∧ x ∉ R ∧ A = val F x ∧
        ∀ y z, IsBranch y → IsBranch z → y ≠ z → (val F y ∩ val F z).Finite) := by
  have : Countable (Task R 𝓦 r) := Task.countable H.countable_family H.countable_ops
  obtain ⟨φ, hφT, hφ⟩ := exists_sequence H.id_mem H.comp_mem H.pull_mem H.countable_names
    (Task.Done (R := R) (𝓦 := 𝓦) (r := r) 𝓝) fun d Ψ _ G hG => H.exists_done d Ψ hG
  have hmap (l : ℕ) : IsTreeMap (φ l) := H.isTreeMap _ (hφT l)
  have hcT (k n : ℕ) : compFrom φ k n ∈ 𝓣 := by
    induction n with
    | zero => exact H.id_mem
    | succ n ih => exact H.comp_mem _ ih _ (hφT _)
  -- the tasks `avoid r` make `φₗ(0) > 0` for infinitely many `l`
  have hpos (N : ℕ) : ∃ l ≥ N, 0 < φ l 0 := by
    obtain ⟨n, hn⟩ := hφ N pathName H.pathName_mem (.avoid r (mem_insert r R))
    have hne : pathName (compFrom φ N n 0) ≠ r := fun h =>
      hr (h ▸ H.apply_mem _ H.pathName_mem _)
    obtain ⟨-, v, hv, -⟩ := hn hne
    exact ⟨N + n, Nat.le_add_right N n, Nat.zero_lt_of_lt hv⟩
  have hbr (k : ℕ) : IsBranch (branch φ k) := isBranch_branch hmap hpos k
  have hroot (l : ℕ) : φ l 0 ∈ branch φ l := ⟨1, .refl _⟩
  -- what the tasks `avoid X` give
  have avoid {X : Set ℕ} (hX : X ∈ insert r R) {F : ℕ → Set ℕ} (hF : F ∈ 𝓝) (k : ℕ)
      (hne : ∀ m, F m ≠ X) : val F (branch φ k) ≠ X := by
    obtain ⟨n, hn⟩ := hφ k F hF (.avoid X hX)
    obtain ⟨hp0, v, hv, hvX⟩ := hn (hne _)
    intro h
    rw [val_branch hmap hpos (H.isName F hF) k n] at h
    refine hvX ?_
    have := mem_val_par (H.isName _ (H.pull_mem F hF _ (hcT k n))) (hbr (k + n)) (hroot (k + n)) hv
    rw [h, hp0] at this
    exact this.symm
  have hbR (k : ℕ) : branch φ k ∉ R := fun h => by
    refine avoid (mem_insert_of_mem r h) H.pathName_mem k (fun m hm => ?_) (val_pathName (hbr k))
    exact (hbr k).inf (hm ▸ pathName_finite m)
  let R' : Set (Set ℕ) := {A | ∃ k, ∃ F ∈ 𝓝, A = val F (branch φ k)}
  have hR'c : R'.Countable := by
    have : Countable 𝓝 := H.countable_names.to_subtype
    refine (countable_range fun s : ℕ × 𝓝 => val s.2.1 (branch φ s.1)).mono ?_
    rintro A ⟨k, F, hF, rfl⟩
    exact ⟨(k, ⟨F, hF⟩), rfl⟩
  have step (F : ℕ → Set ℕ) (hF : F ∈ 𝓝) (k n : ℕ) : val F (branch φ k) =
      val (fun m => F (compFrom φ k n m)) (hat (φ (k + n)) (branch φ (k + n + 1))) := by
    rw [← branch_eq_hat hmap, ← val_branch hmap hpos (H.isName F hF)]
  refine ⟨branch φ 0, hbr 0, hbR 0, R', hR'c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun A hA => ⟨0, _, H.const_mem A hA, (val_const A (hbr 0)).symm⟩
  · exact ⟨0, _, H.pathName_mem, (val_pathName (hbr 0)).symm⟩
  · rintro ⟨k, F, hF, h⟩
    exact avoid (mem_insert r R) hF k (fun m hm => hr (hm ▸ H.apply_mem F hF m)) h.symm
  · rintro A ⟨k, F, hF, rfl⟩ A' ⟨k', F', hF', rfl⟩
    refine ⟨branch φ (k + k'), hbr _, fun G hG => ⟨_, G, hG, rfl⟩, _,
      H.pull_mem F hF _ (hcT k k'), _, H.pull_mem F' hF' _ (hcT k' k),
      val_branch hmap hpos (H.isName F hF) k k', ?_⟩
    rw [Nat.add_comm k k']
    exact val_branch hmap hpos (H.isName F' hF') k' k
  · rintro W hW A ⟨k, F, hF, rfl⟩
    obtain ⟨n, B, hB, h⟩ := hφ k F hF (.image W hW)
    exact ⟨k + n + 1, B, hB, by rw [h _ (hbr _), ← step F hF]⟩
  · rintro A ⟨k, F, hF, rfl⟩ e he hinf h0 ⟨j, hj⟩
    obtain ⟨n, B, hB, hBs, h⟩ := hφ k F hF (.cover e he hinf h0 j)
    refine ⟨B, hB, hBs, ?_⟩
    rw [step F hF k n] at hj ⊢
    exact h _ (hbr _) hj
  · rintro A ⟨k, F, hF, rfl⟩ ⟨j, hj⟩
    obtain ⟨n, h | ⟨ha, h⟩⟩ := hφ k F hF (.separate j)
    · have hG := H.pull_mem F hF _ (hcT k n)
      refine ⟨_, H.pull_mem _ hG _ (hφT (k + n)), branch φ (k + n + 1),
        ⟨_, _, H.pathName_mem, (val_pathName (hbr _)).symm⟩, hbr _, hbR _, ?_,
        fun y z hy hz hne => ?_⟩
      · rw [val_comp (H.isName _ hG) (hmap _) (hbr _), ← step F hF]
      · rw [val_comp (H.isName _ hG) (hmap _) hy, val_comp (H.isName _ hG) (hmap _) hz]
        exact h _ _ hy hz hne
    · -- the other case is impossible, because then the set is not `j`-sparse along `b`
      exfalso
      refine h ?_
      set l := k + n with hl
      set a := φ l 0 with haa
      have hb : branch φ 0 = hat (compFrom φ 0 l) (branch φ l) := by
        simpa using branch_eq_hat_compFrom hmap hpos 0 l
      obtain ⟨c, hc, hc0, hpc, hac⟩ := hat_next (compFrom_isTreeMap hmap 0 l) (hroot l) ha
      rw [← hb] at hc
      have hq : compFrom φ 0 l (par a) ∈ branch φ 0 := hpc ▸ (hbr 0).par_mem c hc hc0
      have hlt : compFrom φ 0 l (par a) < c := hpc ▸ par_lt hc0
      have h1 := hj _ hq c hc hlt (hpc ▸ (hbr 0).consecutive hc)
      refine (encard_le_encard ?_).trans h1
      rintro v ⟨hv, hv1, hv2⟩
      refine ⟨?_, hv1, hv2.trans_le hac⟩
      rw [val_branch hmap hpos (H.isName F hF) k n]
      exact (mem_val_par (H.isName _ (H.pull_mem F hF _ (hcT k n))) (hbr l) (hroot l) hv2).2 hv

end P0027
