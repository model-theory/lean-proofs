module

public import Formalized.P0091.ClosedWalks
public import Formalized.P0091.Copies
public import Formalized.P0091.Thick
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Walks between blocks

We work in a monster model with an indiscernible sequence `(e q)`, for `q ∈ ℚ`, a formula `φ(x; y)`,
a number `k` and a tuple `b`. A block `B` is *positive* if `φ(B q; b)` is true for all `q`. We
consider pairs of lists `l` and `N` of blocks. The blocks in `N` are the *negative* ones. Such a
pair is *allowed* if there are blocks `O` and `O'` such that `l, O, O'` is a copy of parts of the
sequence `e`, such that `φ(x; b)` avoids the entries of all negative blocks and of `O` together, and
such that `O'` is positive.

There is an arrow from the block `Y` to the block `Y'`, with respect to `l, O, O'`, if
`l, O, Y, Y', O'` is a copy. We look at walks that start at a positive block and end at a block `Y`
such that `φ(x; b)` avoids the entries of the negative blocks, of `O` and of `Y` together.

* `P0091.IsAllowed`, `P0091.HasWalk`: allowed pairs, and pairs that have
  a walk with `i` arrows.
* `P0091.not_hasWalk_zero`: there is no walk without arrows.
* `P0091.IsAllowed.hasWalk`: if the theory does not have the property SOPₙ, then every
  allowed pair has a walk with `n - 1` arrows. For this we cut `O` into `O₁, I` and `O'` into
  `I', O₁'`. The pieces of `I` form an infinite forward chain for the type of `(I, I')` over the
  other blocks. So there is a closed walk of length `n` that starts with `I, I'`. It leads from the
  positive block `I'` back to `I`, and this is a part of `O`.
* `P0091.exists_isThick_of_not_hasWalk`: if there is no walk with `i` arrows, then one
  thick formula is the reason for all sequences of `i` arrows.
-/

@[expose] public section

universe u v w

open Cardinal Set Filter

open scoped List

namespace P0091

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {n m k i : ℕ}

/-- The block `B` is **positive**: all its tuples satisfy the formula `φ(x; b)`. -/
def IsPositive (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → 𝕄) (B : Block 𝕄 n) : Prop :=
  ∀ q, φ.Realize (Sum.elim (fun j => B (q, j)) b)

/-- The pair of the lists `l` and `N` of blocks is **allowed**: there are blocks `O` and `O'` such
that `l, O, O'` is a copy, `φ(x; b)` avoids the entries of `N` and `O`, and `O'` is positive. -/
def IsAllowed (φ : L.Formula (Fin n ⊕ Fin m)) (k : ℕ) (e : ℚ → Fin n → 𝕄) (b : Fin m → 𝕄)
    (l N : List (Block 𝕄 n)) : Prop :=
  ∃ O O' : Block 𝕄 n, IsCopy L e (l ++ [O, O']) ∧ φ.Avoids k b (blockEntries (N ++ [O])) ∧
    IsPositive φ b O'

/-- The blocks `O, O', Y₀, Y₁, …` contain a **path** with `i` arrows for the list `l`: `O'` and `Y₀`
are positive, and `l, O, Yⱼ, Yⱼ₊₁, O'` is a copy for all `j < i`. -/
def IsPath (φ : L.Formula (Fin n ⊕ Fin m)) (e : ℚ → Fin n → 𝕄) (b : Fin m → 𝕄) (i : ℕ)
    (l : List (Block 𝕄 n)) (O O' : Block 𝕄 n) (Y : ℕ → Block 𝕄 n) : Prop :=
  IsPositive φ b O' ∧ IsPositive φ b (Y 0) ∧
    ∀ j < i, IsCopy L e (l ++ [O, Y j, Y (j + 1), O'])

/-- The pair of the lists `l` and `N` has a **walk** with `i` arrows: there is a path
`O, O', Y₀, …, Yᵢ` with `i` arrows such that `φ(x; b)` avoids the entries of `N`, `O` and `Yᵢ`. -/
def HasWalk (φ : L.Formula (Fin n ⊕ Fin m)) (k : ℕ) (e : ℚ → Fin n → 𝕄) (b : Fin m → 𝕄) (i : ℕ)
    (l N : List (Block 𝕄 n)) : Prop :=
  ∃ (O O' : Block 𝕄 n) (Y : ℕ → Block 𝕄 n), IsPath φ e b i l O O' Y ∧
    φ.Avoids k b (blockEntries (N ++ [O, Y i]))

variable {φ : L.Formula (Fin n ⊕ Fin m)} {e : ℚ → Fin n → 𝕄} {b : Fin m → 𝕄}
  {l l' N : List (Block 𝕄 n)} {O O' : Block 𝕄 n} {Y : ℕ → Block 𝕄 n}

theorem IsPath.sublist (h : IsPath φ e b i l O O' Y) (hl : l' <+ l) : IsPath φ e b i l' O O' Y :=
  ⟨h.1, h.2.1, fun j hj => (h.2.2 j hj).sublist (hl.append (.refl _))⟩

theorem IsPath.mono (h : IsPath φ e b i l O O' Y) {i' : ℕ} (hi : i' ≤ i) :
    IsPath φ e b i' l O O' Y :=
  ⟨h.1, h.2.1, fun j hj => h.2.2 j (hj.trans_le hi)⟩

/-- There is no walk without arrows, because `φ(x; b)` cannot avoid a positive block. -/
theorem not_hasWalk_zero : ¬ HasWalk φ k e b 0 l N := by
  rintro ⟨O, O', Y, h, hY⟩
  exact hY.not_realize (a := fun j => Y 0 (0, j))
    (fun j => mem_blockEntries.2 ⟨Y 0, by simp, _, rfl⟩) (h.2.1 0)

/-! ### Pairs of blocks between given blocks -/

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ in
/-- The pairs of blocks that can be put between given blocks have the same type over them. -/
theorem IsCopy.conjOver (he : L.IsIndiscernibleSeq ∅ e) {Y₀ Y₁ Z₀ Z₁ : Block 𝕄 n}
    (h : IsCopy L e (l ++ [O, Y₀, Y₁, O'])) (h' : IsCopy L e (l ++ [O, Z₀, Z₁, O'])) :
    L.ConjOver (blockEntries (l ++ [O, O'])) (Sum.elim Y₀ Y₁) (Sum.elim Z₀ Z₁) := by
  obtain ⟨σ, hσ⟩ := h.exists_equiv (κ := κ) he h' (by simp)
  rw [List.map_append] at hσ
  obtain ⟨h₁, h₂⟩ := List.append_inj hσ (by simp)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h₂
  refine ⟨σ, map_comp_eq_self_iff.1 ?_, by rw [Sum.comp_elim, h₂.2.1, h₂.2.2.1]⟩
  rw [List.map_append, h₁]
  simp [h₂.1, h₂.2.2.2]

omit [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- If a pair of blocks can be put between given blocks, then so can every pair of the same type. -/
theorem IsCopy.of_conjOver {Y₀ Y₁ Z₀ Z₁ : Block 𝕄 n} (h : IsCopy L e (l ++ [O, Y₀, Y₁, O']))
    (h' : L.ConjOver (blockEntries (l ++ [O, O'])) (Sum.elim Y₀ Y₁) (Sum.elim Z₀ Z₁)) :
    IsCopy L e (l ++ [O, Z₀, Z₁, O']) := by
  obtain ⟨σ, hσ, h₁⟩ := h'
  have h₂ : σ ∘ Y₀ = Z₀ := congrArg (· ∘ Sum.inl) h₁
  have h₃ : σ ∘ Y₁ = Z₁ := congrArg (· ∘ Sum.inr) h₁
  have h₄ := map_comp_eq_self_iff.2 hσ
  rw [List.map_append] at h₄
  obtain ⟨h₅, h₆⟩ := List.append_inj h₄ (by simp)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h₆
  have := h.image σ
  rwa [List.map_append, h₅, List.map_cons, List.map_cons, List.map_cons, List.map_cons, h₂, h₃,
    h₆.1, h₆.2, List.map_nil] at this

/-! ### Closed walks give walks -/

/-- **An allowed pair has a walk.** If the theory does not have the property SOPₙ for `n = i + 1`,
then every allowed pair has a walk with `i` arrows. -/
theorem IsAllowed.hasWalk {T : L.Theory} (hT : ¬ T.HasStrongOrderProperty (i + 1))
    {𝕄 : Type (max u v)} [L.Structure 𝕄] {κ : Cardinal.{max u v}} [BigMonster L κ 𝕄]
    [RegularUncountable κ] [Nonempty 𝕄] [𝕄 ⊨ T] {e : ℚ → Fin n → 𝕄} {b : Fin m → 𝕄}
    {l N : List (Block 𝕄 n)} (he : L.IsIndiscernibleSeq ∅ e) (h : IsAllowed φ k e b l N) :
    HasWalk φ k e b i l N := by
  obtain ⟨O, O', h, hN, hO'⟩ := h
  -- the two halves of `O` and of `O'`
  let O₁ : Block 𝕄 n := fun p => O (piece 0 p.1, p.2)
  let I : Block 𝕄 n := fun p => O (piece 1 p.1, p.2)
  let I' : Block 𝕄 n := fun p => O' (piece 0 p.1, p.2)
  let O₁' : Block 𝕄 n := fun p => O' (piece 1 p.1, p.2)
  have h₁ : IsCopy L e (l ++ [O₁, I, I', O₁']) := by
    have := (h.split (l₂ := [O']) zero_lt_one)
    rw [show l ++ O₁ :: I :: [O'] = (l ++ [O₁, I]) ++ [O'] by simp] at this
    simpa using this.split (l₂ := []) zero_lt_one
  -- the pieces of `I` form a chain
  have h₂ (j j' : ℕ) (hj : j < j') : IsCopy L e (l ++ [O₁, fun p => I (piece j p.1, p.2),
      fun p => I (piece j' p.1, p.2), O₁']) := by
    have : IsCopy L e ((l ++ [O₁]) ++ I :: [O₁']) := h₁.sublist (by simp)
    simpa using this.split hj
  obtain ⟨Y, hY₀, hY₁, hY, hY'⟩ := Theory.exists_closedWalk hT i.succ_pos
    fun j j' hj => h₁.conjOver (κ := κ) he (h₂ j j' hj)
  refine ⟨O₁, O₁', fun j => Y (j + 1), ⟨fun q => hO' (piece 1 q), ?_, fun j hj =>
    h₁.of_conjOver (hY' (j + 1) (by omega))⟩, hN.mono (blockEntries_subset ?_)⟩
  · change IsPositive φ b (Y 1)
    rw [hY₁]
    exact fun q => hO' (piece 0 q)
  · intro B hB
    simp only [hY, hY₀, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with hB | rfl | rfl
    · exact ⟨B, by simp [hB], fun p => ⟨p, rfl⟩⟩
    · exact ⟨O, by simp, fun p => ⟨_, rfl⟩⟩
    · exact ⟨O, by simp, fun p => ⟨_, rfl⟩⟩

/-! ### One reason for the absence of walks -/

include κ in
/-- Two copies that begin with the same blocks are conjugate over these blocks. -/
theorem IsCopy.exists_fixes (he : L.IsIndiscernibleSeq ∅ e) {l₁ l₂ : List (Block 𝕄 n)}
    (h₁ : IsCopy L e (l ++ l₁)) (h₂ : IsCopy L e (l ++ l₂)) (hl : l₁.length = l₂.length) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (blockEntries l) ∧ l₁.map (fun B => σ ∘ B) = l₂ := by
  obtain ⟨σ, hσ⟩ := h₁.exists_equiv (κ := κ) he h₂ (by simp [hl])
  rw [List.map_append] at hσ
  obtain ⟨h₃, h₄⟩ := List.append_inj hσ (by simp)
  exact ⟨σ, map_comp_eq_self_iff.1 h₃, h₄⟩

include κ in
/-- **One reason for the absence of walks.** Suppose that the pair of the lists `l` and `N` does not
have a walk with `i` arrows. Then there is one thick formula that is true for `b`, the entries of
`N`, and the entries of the blocks `O` and `Yᵢ`, for all paths `O, O', Y₀, …, Yᵢ` with `i` arrows.
-/
theorem exists_isThick_of_not_hasWalk (he : L.IsIndiscernibleSeq ∅ e)
    (h : ¬ HasWalk φ k e b i l N) :
    ∃ (θ : L.Formula (Fin m ⊕ ((Fin N.length × ℚ × Fin n) ⊕ ((ℚ × Fin n) ⊕ (ℚ × Fin n)))))
      (K : ℕ), φ.IsThick 𝕄 k θ K ∧ ∀ (O O' : Block 𝕄 n) (Y : ℕ → Block 𝕄 n),
        IsPath φ e b i l O O' Y → θ.Realize
          (Sum.elim b (Sum.elim (fun p => N.get p.1 p.2) (Sum.elim O (Y i)))) := by
  classical
  by_contra! H
  let Θ := {θ : L.Formula (Fin m ⊕ ((Fin N.length × ℚ × Fin n) ⊕ ((ℚ × Fin n) ⊕ (ℚ × Fin n)))) //
    ∃ K, φ.IsThick 𝕄 k θ K}
  -- for finitely many thick formulas there is a path for which none of them is true
  have key (F : Finset Θ) : ∃ (O O' : Block 𝕄 n) (Y : ℕ → Block 𝕄 n), IsPath φ e b i l O O' Y ∧
      ∀ θ ∈ F, ¬ θ.1.Realize
        (Sum.elim b (Sum.elim (fun p => N.get p.1 p.2) (Sum.elim O (Y i)))) := by
    obtain ⟨θ, K, hθ, h₁⟩ := Formula.exists_isThick_of_finset F (θ := Subtype.val)
      fun θ _ => θ.2
    obtain ⟨O, O', Y, hY, h₂⟩ := H θ K hθ
    exact ⟨O, O', Y, hY, fun θ' hθ' h₃ => h₂ (h₁ θ' hθ' _ h₃)⟩
  choose O O' Y hY hn using key
  -- the limit of these paths
  let x (F : Finset Θ) (p : ℕ × ℚ × Fin n) : 𝕄 := match p.1 with
    | 0 => O F p.2
    | 1 => O' F p.2
    | j + 2 => Y F j p.2
  let 𝒰 : Ultrafilter (Finset Θ) := Ultrafilter.of atTop
  obtain ⟨z, hz⟩ := exists_realizesLimit L (𝒰.map x)
    (blockEntries l ∪ (range b ∪ blockEntries N))
  have hb (j : Fin m) : b j ∈ blockEntries l ∪ (range b ∪ blockEntries N) := .inr (.inl ⟨j, rfl⟩)
  refine h ⟨fun p => z (0, p), fun p => z (1, p), fun j p => z (j + 2, p),
    ⟨fun q => ?_, fun q => ?_, fun j hj => ?_⟩, fun p θ K hθ s hs hs' => ?_⟩
  · have := (hz.realize_iff (φ.relabel (Sum.map (fun j => (1, (q, j))) id)) hb).2
      (eventually_map.2 (.of_forall fun F => by
        rw [Formula.realize_relabel, Sum.elim_comp_map]
        exact (hY F).1 q))
    rwa [Formula.realize_relabel, Sum.elim_comp_map] at this
  · have := (hz.realize_iff (φ.relabel (Sum.map (fun j => (2, (q, j))) id)) hb).2
      (eventually_map.2 (.of_forall fun F => by
        rw [Formula.realize_relabel, Sum.elim_comp_map]
        exact (hY F).2.1 q))
    rwa [Formula.realize_relabel, Sum.elim_comp_map] at this
  · -- the limit of copies is a copy
    let f : ((ℚ × Fin n) ⊕ (ℚ × Fin n)) ⊕ ((ℚ × Fin n) ⊕ (ℚ × Fin n)) → ℕ × ℚ × Fin n :=
      Sum.elim (Sum.elim (Prod.mk 0) (Prod.mk (j + 2))) (Sum.elim (Prod.mk (j + 3)) (Prod.mk 1))
    obtain ⟨σ, hσ, h₁⟩ := ((hz.mono subset_union_left).comp f).conjOver_of_eventually (κ := κ)
      Subset.rfl (c := Sum.elim (Sum.elim (O ∅) (Y ∅ j)) (Sum.elim (Y ∅ (j + 1)) (O' ∅)))
      (eventually_map.2 (eventually_map.2 (.of_forall fun F => by
        obtain ⟨σ, hσ, h₁⟩ := ((hY ∅).2.2 j hj).exists_fixes (κ := κ) he ((hY F).2.2 j hj) rfl
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h₁
        refine ⟨σ, hσ, ?_⟩
        simp only [f, x, Sum.comp_elim, h₁]
        rfl)))
    have h₂ := ((hY ∅).2.2 j hj).image σ
    rw [List.map_append, map_comp_eq_self_iff.2 hσ] at h₂
    convert h₂ using 2
    simp only [f, Sum.comp_elim] at h₁
    have h₃ := congrArg (· ∘ Sum.inl) h₁
    have h₄ := congrArg (· ∘ Sum.inr) h₁
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h₃ h₄
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨(congrArg (· ∘ Sum.inl) h₃).symm, (congrArg (· ∘ Sum.inr) h₃).symm,
      (congrArg (· ∘ Sum.inl) h₄).symm, (congrArg (· ∘ Sum.inr) h₄).symm⟩
  · -- a thick formula that is true for the limit is true for almost all paths
    have ht (a : Fin p) : ∃ t : (Fin N.length × ℚ × Fin n) ⊕ ((ℚ × Fin n) ⊕ (ℚ × Fin n)),
        Sum.elim (fun p => N.get p.1 p.2) (Sum.elim (fun p => z (0, p)) fun p => z (i + 2, p)) t =
          s a := by
      obtain ⟨B, hB, q, hq⟩ := mem_blockEntries.1 (hs a)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with hB | rfl | rfl
      · obtain ⟨c, rfl⟩ := List.mem_iff_get.1 hB
        exact ⟨.inl (c, q), hq⟩
      · exact ⟨.inr (.inl q), hq⟩
      · exact ⟨.inr (.inr q), hq⟩
    choose t ht using ht
    obtain rfl := funext ht
    let θ₁ : Θ := ⟨θ.relabel (Sum.map id t), K, hθ.relabel t⟩
    have h₁ := (hz.realize_iff (δ := Fin m ⊕ (Fin N.length × ℚ × Fin n))
      (b := Sum.elim b fun p => N.get p.1 p.2) (θ₁.1.relabel (Sum.elim (fun j => .inr (.inl j))
        (Sum.elim (fun r => .inr (.inr r))
          (Sum.elim (fun p => .inl (0, p)) fun p => .inl (i + 2, p))))) (by
            rintro (j | r)
            exacts [hb j, .inr (.inr ⟨r, rfl⟩)])).1 (by
        simp only [Formula.realize_relabel, Sum.comp_elim, θ₁, Sum.elim_comp_map, Function.comp_id]
        exact hs')
    obtain ⟨F, hF, hF'⟩ := ((eventually_map.1 h₁).and
      (Ultrafilter.of_le atTop (eventually_ge_atTop {θ₁}))).exists
    refine hn F θ₁ (hF' (Finset.mem_singleton_self _)) ?_
    rw [Formula.realize_relabel, Sum.comp_elim, Sum.comp_elim, Sum.comp_elim] at hF
    exact hF

end P0091
