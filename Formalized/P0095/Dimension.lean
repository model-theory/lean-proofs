module

public import Formalized.P0095.Defs
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Rotate

/-!
# P0095: a dimension for definable sets of tuples

Let `K` be a minimal field in which the quantifier "for all but finitely many" commutes with itself
(`P0095.Symm`). This file contains what the proof that `K` is algebraically closed needs about the
dimension of definable sets of tuples.

* `P0095.HasDimGE.rotate`: the dimension does not decrease if the coordinates are rotated.
* `P0095.HasDimGE.of_finite_fibres`: the dimension does not decrease under a projection with finite
  fibres.
* `P0095.gen_image`: Let `Y` be a definable set of pairs `(z, a)` of `n`-tuples. If a generic `z`
  occurs in a pair of `Y`, and if every `a` occurs in finitely many pairs only, then a generic `a`
  occurs in a pair of `Y`.

Only the condition that the dimension is at least `d` is used. It is defined by recursion on the
number of coordinates (`P0095.HasDimGE`).

The paper does not use a dimension. There, the following lemma takes the place of
`P0095.gen_image`. Let `Y` be a definable set of pairs `(z, e)`, where `z` is an `n`-tuple and `e`
is an `(n - 1)`-tuple. If every `e` occurs in finitely many pairs only, then it is not true that a
generic `z` occurs in a pair of `Y`. This is proved directly, by induction on `n`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter

universe u

namespace P0095

variable {K : Type u}

/-! ### Properties of the dimension that hold for all sets -/

section Basic

variable {m k d : ℕ} {P Q : List K → Prop}

/-- A larger set has at least the same dimension. Only the lists of length `m` matter. -/
theorem HasDimGE.mono (hd : HasDimGE m d P) (h : ∀ l, l.length = m → P l → Q l) :
    HasDimGE m d Q := by
  induction m generalizing d P Q with
  | zero => exact ⟨hd.1, h [] rfl hd.2⟩
  | succ m ih =>
    have hx (x : K) (e : ℕ) (hx : HasDimGE m e fun l => P (x :: l)) :
        HasDimGE m e fun l => Q (x :: l) := ih hx fun l hl => h (x :: l) (by simp [hl])
    exact hd.imp (fun hd => hd.mono fun x => hx x _) fun ⟨x, hd⟩ => ⟨x, hx x _ hd⟩

/-- A nonempty set has dimension at least `0`. -/
theorem HasDimGE.of_exists (h : ∃ l, l.length = m ∧ P l) : HasDimGE m 0 P := by
  induction m generalizing P with
  | zero =>
    obtain ⟨l, hl, hP⟩ := h
    obtain rfl := List.length_eq_zero_iff.1 hl
    exact ⟨rfl, hP⟩
  | succ m ih =>
    obtain ⟨_ | ⟨x, l⟩, hl, hP⟩ := h
    · simp at hl
    · exact Or.inr ⟨x, ih ⟨l, by simpa using hl, hP⟩⟩

/-- Let `P` be a condition on pairs of an `m`-tuple and a `k`-tuple. If the projection to the first
`m` coordinates contains the generic tuples, then `P` has dimension at least `m`. -/
theorem Gen.hasDimGE (hg : Gen m fun c => ∃ l, l.length = k ∧ P (c ++ l)) :
    HasDimGE (k + m) m P := by
  induction m generalizing P with
  | zero => exact HasDimGE.of_exists hg
  | succ m ih => exact Or.inl (Eventually.mono hg fun x hx => ih hx)

variable [Infinite K]

/-- A set whose dimension is at least some number `d` is not empty, also for `d = 0`. -/
theorem HasDimGE.exists (hd : HasDimGE m d P) : ∃ l, l.length = m ∧ P l := by
  induction m generalizing d P with
  | zero => exact ⟨[], rfl, hd.2⟩
  | succ m ih =>
    obtain ⟨x, e, hx⟩ : ∃ x e, HasDimGE m e fun l => P (x :: l) :=
      hd.elim (fun hd => hd.exists.imp fun x hx => ⟨_, hx⟩) fun ⟨x, hx⟩ => ⟨x, _, hx⟩
    obtain ⟨l, hl, hP⟩ := ih hx
    exact ⟨x :: l, by simp [hl], hP⟩

/-- The dimension of a set of `m`-tuples is at most `m`. -/
theorem HasDimGE.le (hd : HasDimGE m d P) : d ≤ m := by
  induction m generalizing d P with
  | zero => exact hd.1.le
  | succ m ih =>
    rcases hd with hd | ⟨x, hx⟩
    · obtain ⟨x, hx⟩ := hd.exists
      have := ih hx
      omega
    · exact (ih hx).trans m.le_succ

/-- A set of positive dimension is infinite. -/
theorem HasDimGE.infinite (hd : HasDimGE m (d + 1) P) : {l | l.length = m ∧ P l}.Infinite := by
  induction m generalizing P with
  | zero => exact absurd hd.1 d.succ_ne_zero
  | succ m ih =>
    rcases hd with hd | ⟨x, hx⟩
    · -- All but finitely many `x` occur as the first entry of a list in the set.
      intro hfin
      have hhead := (hfin.image List.head?).preimage (Option.some_injective K).injOn
      obtain ⟨x, hx, hx'⟩ := (hd.and hhead.eventually_cofinite_notMem).exists
      obtain ⟨l, hl, hP⟩ := hx.exists
      exact hx' ⟨x :: l, ⟨by simp [hl], hP⟩, rfl⟩
    · refine ((ih hx).image (List.cons_injective (a := x)).injOn).mono ?_
      rintro _ ⟨l, ⟨hl, hP⟩, rfl⟩
      exact ⟨by simp [hl], hP⟩

/-- A set of `m`-tuples of dimension `m` contains the generic tuples. So two such sets intersect, by
`P0095.Gen.exists_and`. -/
theorem HasDimGE.gen (hd : HasDimGE m m P) : Gen m P := by
  induction m generalizing P with
  | zero => exact hd.2
  | succ m ih =>
    rcases hd with hd | ⟨x, hx⟩
    · exact Eventually.mono hd fun x hx => ih hx
    · exact absurd hx.le (by omega)

/-- Let `P` be a condition on pairs of an `m`-tuple and a `k`-tuple that is satisfied, for every
`m`-tuple, by only finitely many `k`-tuples. Then the projection to the first `m` coordinates has at
least the same dimension. -/
theorem HasDimGE.of_finite_fibres
    (hfin : ∀ c : List K, c.length = m → {l : List K | l.length = k ∧ P (c ++ l)}.Finite)
    (hd : HasDimGE (k + m) d P) : HasDimGE m d fun c => ∃ l, l.length = k ∧ P (c ++ l) := by
  induction m generalizing d P with
  | zero =>
    refine ⟨?_, HasDimGE.exists hd⟩
    rcases d with _ | d
    · rfl
    · exact absurd (hfin [] rfl) (HasDimGE.infinite hd)
  | succ m ih =>
    have hx (x : K) (e : ℕ) (hx : HasDimGE (k + m) e fun l => P (x :: l)) :=
      ih (fun c hc => hfin (x :: c) (by simp [hc])) hx
    exact Or.imp (fun hd => Eventually.mono hd fun x => hx x _) (fun ⟨x, hd⟩ => ⟨x, hx x _ hd⟩) hd

end Basic

/-! ### Definable sets of lists -/

section Definable

variable [Field K] [CompatibleRing K] {m n r d : ℕ} {P : List K → Prop}

/-- Renaming the variables: the entries of the list are variables from the list `L`. -/
theorem DefL.def_map {α : Type*} (hP : DefL n P) (L : List α) (hL : L.length = n) :
    Def {v : α → K | P (L.map v)} := by
  subst hL
  have h := Set.Definable.preimage_comp L.get hP
  simpa [Set.preimage, Function.comp_def, List.ofFn_getElem_eq_map] using h

theorem DefL.cons (hP : DefL (m + 1) P) (x : K) : DefL m fun l => P (x :: l) := by
  have h := def_fibre (hP.def_map (Sum.inl () :: (List.finRange m).map Sum.inr) (by simp))
    fun _ => x
  simpa [DefL, List.ofFn_eq_map, Function.comp_def] using h

theorem DefL.rotate (hP : DefL m P) (k : ℕ) : DefL m fun l => P (l.rotate k) := by
  have h := hP.def_map ((List.finRange m).rotate k) (by simp)
  simpa [DefL, List.ofFn_eq_map, List.map_rotate] using h

/-- The last entry of the list is regarded as a separate variable. This is the form that is needed
for quantifiers over the last entry. -/
theorem DefL.append_singleton (hP : DefL (m + 1) P) :
    Def {w : Fin m ⊕ Unit → K | P (List.ofFn (w ∘ Sum.inl) ++ [w (Sum.inr ())])} := by
  have h := hP.def_map ((List.finRange m).map Sum.inl ++ [Sum.inr ()]) (by simp)
  simpa [List.ofFn_eq_map, Function.comp_def] using h

/-- The dimension is definable in families: if `P` is a definable condition on pairs of an `r`-tuple
`c` and an `m`-tuple, then the set of all `c` whose fibre has dimension at least `d` is
definable. -/
theorem DefL.hasDimGE (h : Language.ring.IsMinimal K) (hP : DefL (r + m) P) :
    DefL r fun c => HasDimGE m d fun l => P (c ++ l) := by
  induction m generalizing r d with
  | zero => exact def_and (def_const _) (by simpa [DefL] using hP)
  | succ m ih =>
    have hdef (e : ℕ) := DefL.append_singleton (ih (r := r + 1) (d := e)
      (by rwa [show r + 1 + m = r + (m + 1) by omega]))
    simp only [List.append_assoc, List.singleton_append] at hdef
    exact def_or (def_eventually h (hdef (d - 1))) (def_exists (hdef d))

end Definable

/-! ### Exchanging coordinates -/

section Exchange

variable [Field K] [CompatibleRing K] {m n d : ℕ} {P : List K → Prop}

/-- For a definable relation `R` in a minimal field, the following condition is symmetric: `∃ y,
R x y` holds for all but finitely many `x`, or there is an `x` such that `R x y` holds for all but
finitely many `y`. (It says that infinitely many pairs satisfy `R`.) -/
theorem eventually_exists_or_exists_eventually_symm (h : Language.ring.IsMinimal K)
    {R : K → K → Prop} (hR : Def {v : Fin 2 → K | R (v 0) (v 1)})
    (hd : (∀ᶠ x in cofinite, ∃ y, R x y) ∨ ∃ x, ∀ᶠ y in cofinite, R x y) :
    (∀ᶠ y in cofinite, ∃ x, R x y) ∨ ∃ y, ∀ᶠ x in cofinite, R x y := by
  -- Otherwise only finitely many `y` occur, each of them with finitely many `x`.
  by_contra hc
  rw [not_or, not_exists] at hc
  have hY : {y | ∃ x, R x y}.Finite :=
    (eventually_or_finite h (by def_tac [hR])).resolve_left hc.1
  have hfib (y : K) : {x | R x y}.Finite :=
    (eventually_or_finite h (by def_tac [hR])).resolve_left (hc.2 y)
  rcases hd with hd | ⟨x, hx⟩
  · refine (eventually_iff_infinite h (by def_tac [hR])).1 hd ?_
    exact (hY.biUnion fun y _ => hfib y).subset fun x ⟨y, hy⟩ => Set.mem_biUnion ⟨x, hy⟩ hy
  · exact (eventually_iff_infinite h (by def_tac [hR])).1 hx (hY.subset fun y hy => ⟨x, hy⟩)

/-- This is the reason why the first two coordinates of a definable set can be exchanged. Think of
`A x y`, `B x y` and `C x y` as the conditions that the remaining coordinates form a set of
dimension at least `d - 2`, `d - 1` and `d`. Then the assumption says that the whole set has
dimension at least `d`, where `x` is the first coordinate and `y` is the second one. The conclusion
says the same, but `y` is the first coordinate and `x` is the second one. -/
theorem exchange_quantifiers (h : Language.ring.IsMinimal K) (hs : Symm K) {A B C : K → K → Prop}
    (hA : Def {v : Fin 2 → K | A (v 0) (v 1)}) (hB : Def {v : Fin 2 → K | B (v 0) (v 1)})
    (hd : (∀ᶠ x in cofinite, (∀ᶠ y in cofinite, A x y) ∨ ∃ y, B x y) ∨
      ∃ x, (∀ᶠ y in cofinite, B x y) ∨ ∃ y, C x y) :
    (∀ᶠ y in cofinite, (∀ᶠ x in cofinite, A x y) ∨ ∃ x, B x y) ∨
      ∃ y, (∀ᶠ x in cofinite, B x y) ∨ ∃ x, C x y := by
  have hmid (hd : (∀ᶠ x in cofinite, ∃ y, B x y) ∨ ∃ x, ∀ᶠ y in cofinite, B x y) :
      (∀ᶠ y in cofinite, (∀ᶠ x in cofinite, A x y) ∨ ∃ x, B x y) ∨
        ∃ y, (∀ᶠ x in cofinite, B x y) ∨ ∃ x, C x y :=
    (eventually_exists_or_exists_eventually_symm h hB hd).imp (fun hd => hd.mono fun y => Or.inr)
      fun ⟨y, hy⟩ => ⟨y, Or.inl hy⟩
  rcases hd with hd | ⟨x, hx | ⟨y, hy⟩⟩
  · rcases (eventually_or_iff h (by def_tac [hA]) (by def_tac [hB])).1 hd with hd | hd
    · exact Or.inl ((hs A hA hd).mono fun y => Or.inl)
    · exact hmid (Or.inl hd)
  · exact hmid (Or.inr ⟨x, hx⟩)
  · exact Or.inr ⟨y, Or.inr ⟨x, hy⟩⟩

/-- The dimension of a definable set does not decrease if the first two coordinates are
exchanged. -/
theorem HasDimGE.swap (h : Language.ring.IsMinimal K) (hs : Symm K) (hP : DefL (m + 2) P)
    (hd : HasDimGE (m + 2) d P) {Q : List K → Prop}
    (hPQ : ∀ x y l, l.length = m → P (x :: y :: l) → Q (y :: x :: l)) :
    HasDimGE (m + 2) d Q := by
  have hdef (e : ℕ) : Def {v : Fin 2 → K | HasDimGE m e fun l => P (v 0 :: v 1 :: l)} := by
    have h₂ := DefL.hasDimGE h (r := 2) (m := m) (d := e) (by rwa [Nat.add_comm])
    simpa [DefL, List.ofFn_succ] using h₂
  have hd' := exchange_quantifiers h hs (hdef (d - 1 - 1)) (hdef (d - 1))
    (C := fun x y => HasDimGE m d fun l => P (x :: y :: l)) hd
  have hx (x y : K) (e : ℕ) (hd : HasDimGE m e fun l => P (x :: y :: l)) :
      HasDimGE m e fun l => Q (y :: x :: l) := hd.mono (hPQ x y)
  exact hd'.imp
    (fun hd => hd.mono fun y => Or.imp (fun hd => hd.mono fun x => hx x y _)
      fun ⟨x, hd⟩ => ⟨x, hx x y _ hd⟩)
    fun ⟨y, hd⟩ => ⟨y, hd.imp (fun hd => hd.mono fun x => hx x y _)
      fun ⟨x, hd⟩ => ⟨x, hx x y _ hd⟩⟩

theorem HasDimGE.rotate_one (h : Language.ring.IsMinimal K) (hs : Symm K) (hP : DefL m P)
    (hd : HasDimGE m d P) : HasDimGE m d fun l => P (l.rotate 1) := by
  induction m generalizing d P with
  | zero => exact hd.mono fun l hl hP => by simpa [List.length_eq_zero_iff.1 hl] using hP
  | succ m ih =>
    rcases m with _ | m
    · exact hd.mono fun l hl hP => by rwa [show 1 = l.length from hl.symm, List.rotate_length]
    -- First the entries after the first one are rotated, then the first two entries are exchanged.
    let P₁ (l : List K) : Prop := P (l.take 1 ++ (l.drop 1).rotate 1)
    have hP₁ : DefL (m + 2) P₁ := by
      have h₁ := hP.def_map
        ((List.finRange (m + 2)).take 1 ++ ((List.finRange (m + 2)).drop 1).rotate 1)
        (by simp; omega)
      simp only [List.map_append, List.map_take, List.map_rotate, List.map_drop,
        ← List.ofFn_eq_map] at h₁
      exact h₁
    have hd₁ : HasDimGE (m + 2) d P₁ :=
      Or.imp (fun hd => Eventually.mono hd fun x hx => ih (hP.cons x) hx)
        (fun ⟨x, hx⟩ => ⟨x, ih (hP.cons x) hx⟩) hd
    exact hd₁.swap h hs hP₁ fun x y l _ hP => by simpa [P₁] using hP

/-- The dimension of a definable set does not decrease if the coordinates are rotated. -/
theorem HasDimGE.rotate (h : Language.ring.IsMinimal K) (hs : Symm K) (hP : DefL m P)
    (hd : HasDimGE m d P) (k : ℕ) : HasDimGE m d fun l => P (l.rotate k) := by
  induction k with
  | zero => simpa using hd
  | succ k ih => simpa [List.rotate_rotate, Nat.add_comm] using ih.rotate_one h hs (hP.rotate k)

/-- Let `Y` be a definable set of pairs `(z, a)` of `n`-tuples. Suppose that a generic `z` occurs in
a pair of `Y`, and that every `a` occurs in only finitely many pairs of `Y`. Then a generic `a`
occurs in a pair of `Y`. -/
theorem gen_image (h : Language.ring.IsMinimal K) (hs : Symm K) {Y : List K → Prop}
    (hY : DefL (n + n) Y) (h₁ : Gen n fun z => ∃ a, a.length = n ∧ Y (z ++ a))
    (h₂ : ∀ a : List K, a.length = n → {z : List K | z.length = n ∧ Y (z ++ a)}.Finite) :
    Gen n fun a => ∃ z, z.length = n ∧ Y (z ++ a) := by
  have := h.infinite
  have hrot (a z : List K) (ha : a.length = n) : (a ++ z).rotate n = z ++ a := by
    rw [← ha, List.rotate_append_length_eq]
  -- `Y` has dimension at least `n`. So this holds after a rotation, and then for the projection.
  have hd : HasDimGE n n fun a => ∃ z, z.length = n ∧ Y ((a ++ z).rotate n) := by
    refine HasDimGE.of_finite_fibres (fun a ha => ?_) (h₁.hasDimGE.rotate h hs hY n)
    simpa only [hrot a _ ha] using h₂ a ha
  exact hd.gen.mono fun a ha ⟨z, hz, hzY⟩ => ⟨z, hz, by rwa [hrot a z ha] at hzY⟩

end Exchange

end P0095
