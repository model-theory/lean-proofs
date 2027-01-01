module

public import Formalized.P0103.Median
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Large families of pairs of parameters

Let `r` be a directed graph without closed walks of length at most `4`. We write `Q_y` for the set
`D_y (outer r v)` of a parameter `y`. Let `y₀, y₁, …` and `z₀, z₁, …` be two long sequences of
parameters, each without repetitions, such that all sets `Q_{y_i}` and `Q_{z_i}` have a common
point. We show that for some `i` the intersection of `Q_{y_i}` and `Q_{z_i}` contains a nonempty set
that is defined from parameters with other indices.

* `P0103.Link`: let `A`, `B`, `P`, `Q` be sets. We consider the points `x` that lie on all paths
  from elements of `A` to elements of `B` such that `P` contains a path from an element of `A` to
  `x` and `Q` contains a path from an element of `B` to `x`.
* `P0103.exists_link_subset`: the geometric part of the proof.
* `P0103.PairCover`, `P0103.exists_pairCover`: **the theorem on pairs**, in the case that the common
  point is `1`.

By `P0103.exists_cover` there are a set `A` that is defined from three of the `y_i`, a set `B` that
is defined from three of the `z_i`, and three further indices `i` such that all prefixes of the
elements of `A` belong to `Q_{y_i}`, and all prefixes of the elements of `B` belong to `Q_{z_i}`. If
`A` and `B` have a common point, then their intersection is the set that we want. Otherwise we
consider the points on the paths from `A` to `B`. For two suitable indices `j` and `l` among the
three the sets `Q_{y_j}` and `Q_{z_l}` contain the shortest parts of these paths, and the set
`P0103.Link` for `A`, `B`, `Q_{y_j}` and `Q_{z_l}` is contained in `Q_{y_i}` and in `Q_{z_i}` for
the third index `i`.
-/

@[expose] public section

open FreeGroup

namespace P0103

variable {V : Type*} [DecidableEq V] {r : V → V → Prop} {a b s w x : FreeGroup V}
  {A B P Q : Set (FreeGroup V)}

/-! ### Convexity -/

/-- A path between two prefixes of an element consists of prefixes of this element. -/
theorem Between.isPrefix (h : Between s w a) (hs : IsPrefix s a) : IsPrefix w a := by
  rw [between_iff] at h
  rw [isPrefix_iff] at hs ⊢
  have h₁ := lcp_le_left s w
  have h₂ := lcp_le_left w a
  omega

/-- The path between two elements is convex. -/
theorem isConvex_between (a b : FreeGroup V) : IsConvex {x | Between a x b} := by
  have key {x x' w c : FreeGroup V} (h : IsPrefix x c) (h' : IsPrefix x' c)
      (hn : x.norm ≤ x'.norm) (hw : Between x w x') : IsPrefix w c :=
    (hw.isPrefix (h.of_norm_le h' hn)).trans h'
  intro x hx x' hx' w hw
  rw [Set.mem_ofPred_eq, between_iff_isPrefix] at hx hx' ⊢
  rw [← between_mul_left a⁻¹] at hw
  rcases le_total (a⁻¹ * x).norm (a⁻¹ * x').norm with h | h
  exacts [key hx hx' h hw, key hx' hx h hw.symm]

theorem isConvex_onPaths (y z : Par r) : IsConvex {x | OnPaths x y z} :=
  fun a ha b hb w hw c d hc hd => isConvex_between c d a (ha c d hc hd) b (hb c d hc hd) w hw

/-- The sets in `P0103.CoverSet` are convex. -/
theorem isConvex_coverSet (t : Fin 3) (z : Fin 3 → Par r) : IsConvex {x | CoverSet t x z} := by
  match t with
  | 0 => exact isConvex_hull _
  | 1 => exact (isConvex_hull _).inter (isConvex_onPaths _ _)
  | 2 => exact (isConvex_onPaths _ _).inter ((isConvex_onPaths _ _).inter (isConvex_onPaths _ _))

/-! ### Links -/

/-- The points `x` on all paths from elements of `A` to elements of `B` such that `P` contains a
path from an element of `A` to `x` and `Q` contains a path from an element of `B` to `x`. -/
def Link (A B P Q : Set (FreeGroup V)) : Set (FreeGroup V) :=
  {x | (∀ a ∈ A, ∀ b ∈ B, Between a x b) ∧ (∃ a ∈ A, ∀ w, Between a w x → w ∈ P) ∧
    ∃ b ∈ B, ∀ w, Between b w x → w ∈ Q}

/-- For every set `P i` consider the longest prefix `x` of `s` such that all prefixes of `x` belong
to `P i`. If it is the shortest one for the index `j`, then it belongs to all sets `P i`, and so do
its prefixes. -/
theorem exists_forall_mem_of_isPrefix {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    (s : FreeGroup V) {P : ι → Set (FreeGroup V)} (h₁ : ∀ i ∈ I, 1 ∈ P i) :
    ∃ j ∈ I, ∀ i ∈ I, ∀ x, IsPrefix x s → (∀ w, IsPrefix w x → w ∈ P j) → x ∈ P i := by
  let S (i : ι) : Set ℕ := {n | ∃ x, IsPrefix x s ∧ (∀ w, IsPrefix w x → w ∈ P i) ∧ x.norm = n}
  have hS (i) : BddAbove (S i) := ⟨s.norm, fun n ⟨x, hx, _, hn⟩ => hn ▸ hx.norm_le⟩
  have h1 (x : FreeGroup V) : IsPrefix 1 x := by simp [IsPrefix]
  obtain ⟨j, hj, hmin⟩ := I.exists_min_image (fun i => sSup (S i)) hI
  refine ⟨j, hj, fun i hi x hxs hx => ?_⟩
  obtain ⟨x', hx's, hx', hn⟩ := Nat.sSup_mem (s := S i)
    ⟨0, 1, h1 s, fun w hw => hw.antisymm (h1 w) ▸ h₁ i hi, norm_one⟩ (hS i)
  exact hx' x (hxs.of_norm_le hx's
    ((le_csSup (hS j) ⟨x, hxs, hx, rfl⟩).trans ((hmin i hi).trans hn.ge)))

/-- **Links in the tree.** Let `A` and `B` be nonempty convex sets without a common element. Let
`P i` and `Q i`, for at least three indices `i`, be sets such that all prefixes of the elements of
`A` belong to `P i`, and all prefixes of the elements of `B` belong to `Q i`. Then there are an
index `i` and indices `j` and `l` different from `i` such that the set `Link A B (P j) (Q l)` is not
empty and is contained in `P i` and in `Q i`. -/
theorem exists_link_subset {ι : Type*} [DecidableEq ι] {I : Finset ι} (hI : 3 ≤ I.card)
    (hA : IsConvex A) (hB : IsConvex B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAB : ∀ x ∈ A, x ∉ B) {P Q : ι → Set (FreeGroup V)}
    (hP : ∀ i ∈ I, ∀ a ∈ A, ∀ w, IsPrefix w a → w ∈ P i)
    (hQ : ∀ i ∈ I, ∀ b ∈ B, ∀ w, IsPrefix w b → w ∈ Q i) :
    ∃ i ∈ I, ∃ j ∈ I, ∃ l ∈ I, j ≠ i ∧ l ≠ i ∧ (Link A B (P j) (Q l)).Nonempty ∧
      ∀ x ∈ Link A B (P j) (Q l), x ∈ P i ∧ x ∈ Q i := by
  obtain ⟨s, hs, -⟩ := hA.exists_forall_isPrefix hAne
  obtain ⟨t, ht, -⟩ := hB.exists_forall_isPrefix hBne
  have h1 (x : FreeGroup V) : IsPrefix 1 x := by simp [IsPrefix]
  have hIne : I.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨j, hj, hjt⟩ := exists_forall_mem_of_isPrefix hIne t fun i hi => hP i hi s hs 1 (h1 s)
  obtain ⟨l, hl, hls⟩ := exists_forall_mem_of_isPrefix hIne s fun i hi => hQ i hi t ht 1 (h1 t)
  obtain ⟨i, hi⟩ : ((I.erase j).erase l).Nonempty := by
    have h₁ := Finset.pred_card_le_card_erase (s := I) (a := j)
    have h₂ := Finset.pred_card_le_card_erase (s := I.erase j) (a := l)
    exact Finset.card_pos.1 (by omega)
  obtain ⟨hil, hi⟩ := Finset.mem_erase.1 hi
  obtain ⟨hij, hi⟩ := Finset.mem_erase.1 hi
  refine ⟨i, hi, j, hj, l, hl, hij.symm, hil.symm, ?_, ?_⟩
  · -- the bridge between `A` and `B`
    obtain ⟨q, h, ⟨a, ha, hqa⟩, b, hb, hqb⟩ := hA.exists_bridge hB hAne hBne hAB
    exact ⟨q, h, ⟨a, ha, fun w hw => hP j hj a ha w (hw.symm.isPrefix hqa)⟩,
      b, hb, fun w hw => hQ l hl b hb w (hw.symm.isPrefix hqb)⟩
  · rintro x ⟨h, ⟨a, ha, hax⟩, b, hb, hbx⟩
    -- the point `x` is a prefix of `s` or of `t`
    rcases (h s hs t ht).or 1 with hx | hx
    · have hxs := isPrefix_iff_between.2 hx.symm
      refine ⟨hP i hi s hs x hxs, hls i hi x hxs fun w hw => ?_⟩
      rcases (isPrefix_iff_between.1 hw).or b with h' | h'
      exacts [hQ l hl b hb w (isPrefix_iff_between.2 h'), hbx w h']
    · have hxt := isPrefix_iff_between.2 hx
      refine ⟨hjt i hi x hxt fun w hw => ?_, hQ i hi t ht x hxt⟩
      rcases (isPrefix_iff_between.1 hw).or a with h' | h'
      exacts [hP j hj a ha w (isPrefix_iff_between.2 h'), hax w h']

/-! ### Pairs of parameters -/

/-- Sets that are defined by the parameters `y 0 l` and `y 1 l`, for `l < 4`: the intersection of a
set in `P0103.CoverSet` for the first three parameters `y 0 l` and such a set for the first three
parameters `y 1 l`, or the set `P0103.Link` for these two sets and for the sets `D_y (outer r v)` of
the two last parameters. -/
def PairCover (t : Fin 2 → Fin 3) (d : Bool) (x : FreeGroup V) (y : Fin 2 → Fin 4 → Par r) : Prop :=
  match d with
  | true => CoverSet (t 0) x (fun l => y 0 l.castSucc) ∧ CoverSet (t 1) x fun l => y 1 l.castSucc
  | false => x ∈ Link {a | CoverSet (t 0) a fun l => y 0 l.castSucc}
      {b | CoverSet (t 1) b fun l => y 1 l.castSucc} {w | InLarge w (y 0 3)} {w | InLarge w (y 1 3)}

/-- **The theorem on pairs.** Let `r` be a directed graph without closed walks of length at most
`4`. There is a number `n` with the following property. Let `y 0 i` and `y 1 i`, for `i < n`, be two
sequences of parameters, each without repetitions, such that `1` belongs to the sets
`D_y (outer r v)` of all of them. Then there are an index `i` and other indices such that one of the
sets in `P0103.PairCover` for the parameters with these other indices is not empty and is contained
in the sets of `y 0 i` and `y 1 i`. -/
theorem exists_pairCover (hr : NoShortCycles r) : ∃ n : ℕ, ∀ y : Fin 2 → Fin n → Par r,
    (∀ s, Function.Injective (y s)) → (∀ s i, InLarge 1 (y s i)) →
      ∃ (t : Fin 2 → Fin 3) (d : Bool) (i : Fin n) (k : Fin 2 → Fin 4 → Fin n),
        (∀ s l, k s l ≠ i) ∧ (∃ x, PairCover t d x fun s l => y s (k s l)) ∧
          ∀ x, PairCover t d x (fun s l => y s (k s l)) → ∀ s, InLarge x (y s i) := by
  classical
  refine ⟨(2 * 81 + 2) * (3 * 81 + 1) + 1, fun y hy h1 => ?_⟩
  -- the set `A` for the first sequence, and then the set `B` for the second one
  obtain ⟨t₀, k₀, I₀, hk₀, hI₀, hA, h₀⟩ := exists_cover hr 81 (by simp) (hy 0) (h1 0)
  obtain ⟨t₁, k₁, I₁, hk₁, hI₁, hB, h₁⟩ := exists_cover hr 3 (ι := I₀) (y := fun i => y 1 i)
    (by rw [Fintype.card_coe]; omega) ((hy 1).comp Subtype.val_injective) fun i => h1 1 i
  let k (j l : I₀) : Fin 2 → Fin 4 → Fin _ :=
    ![Fin.snoc (α := fun _ => Fin _) k₀ j.1, Fin.snoc (α := fun _ => Fin _) (fun a => (k₁ a).1) l.1]
  have hk {i j l : I₀} (hi : i ∈ I₁) (hj : j ≠ i) (hl : l ≠ i) (s a) : k j l s a ≠ i.1 := by
    have h₂ (a) : k₀ a ≠ i.1 := fun h => hk₀ a (h ▸ i.2)
    have h₃ (a) : (k₁ a).1 ≠ i.1 := fun h => hk₁ a (Subtype.ext h ▸ hi)
    fin_cases s <;> refine Fin.lastCases ?_ (fun a => ?_) a
    · have h₄ : k j l 0 (Fin.last 3) = j.1 := Fin.snoc_last (α := fun _ => Fin _) j.1 k₀
      exact fun h => hj (Subtype.ext (h₄.symm.trans h))
    · simpa [k] using h₂ a
    · have h₄ : k j l 1 (Fin.last 3) = l.1 :=
        Fin.snoc_last (α := fun _ => Fin _) l.1 fun a => (k₁ a).1
      exact fun h => hl (Subtype.ext (h₄.symm.trans h))
    · simpa [k] using h₃ a
  by_cases hAB : ∃ x, CoverSet t₀ x (fun l => y 0 (k₀ l)) ∧ CoverSet t₁ x fun l => y 1 (k₁ l)
  · -- the two sets have a common point
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (show 1 < I₁.card by omega)
    refine ⟨![t₀, t₁], true, i, k j j, hk hi hij.symm hij.symm, ?_, fun x hx => ?_⟩
    · simpa [PairCover, k] using hAB
    · have hx' : CoverSet t₀ x (fun l => y 0 (k₀ l)) ∧ CoverSet t₁ x fun l => y 1 (k₁ l) := by
        simpa [PairCover, k] using hx
      intro s
      fin_cases s
      exacts [h₀ i i.2 x hx'.1 x (.refl x), h₁ i hi x hx'.2 x (.refl x)]
  · -- the two sets are disjoint
    push Not at hAB
    obtain ⟨i, hi, j, hj, l, hl, hji, hli, hne, h⟩ := exists_link_subset hI₁
      (isConvex_coverSet t₀ fun l => y 0 (k₀ l)) (isConvex_coverSet t₁ fun l => y 1 (k₁ l)) hA hB
      hAB (P := fun i => {w | InLarge w (y 0 i)}) (Q := fun i => {w | InLarge w (y 1 i)})
      (fun i _ a ha w hw => h₀ i i.2 a ha w hw) fun i hi b hb w hw => h₁ i hi b hb w hw
    have hx (x) : PairCover ![t₀, t₁] false x (fun s a => y s (k j l s a)) ↔
        x ∈ Link {a | CoverSet t₀ a fun l => y 0 (k₀ l)} {b | CoverSet t₁ b fun l => y 1 (k₁ l)}
          {w | InLarge w (y 0 j)} {w | InLarge w (y 1 l)} := by
      have h₃ : (3 : Fin 4) = Fin.last 3 := rfl
      simp [PairCover, k, h₃, Fin.snoc_last, -Fin.reduceLast]
    refine ⟨![t₀, t₁], false, i, k j l, hk hi hji hli, ?_, fun x h' s => ?_⟩
    · obtain ⟨x, h'⟩ := hne
      exact ⟨x, (hx x).2 h'⟩
    · have := h x ((hx x).1 h')
      fin_cases s
      exacts [this.1, this.2]

end P0103
