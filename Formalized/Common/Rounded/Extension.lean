module

public import Formalized.Common.Rounded.Frame
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Countable

/-!
# Extensions of frames by new points

This file contains the main step for the theories of rounded distances. A finite part `Y` of a frame
`F` is given, and a copy of a smaller part `X` in another frame `E`. No arrow leads from `X` to a
point of `Y` outside of `X`. We want to extend `E` by finitely many points such that the copy of `X`
becomes part of a copy of `Y`.

A copy keeps only finitely much of the structure: the arrows with an index in a finite set `J`, and
the colours of precision at most `K`. So the positions in `E` are not exactly the positions in `F`,
and it is not clear that the new points have positions that fit to the prescribed colours. The
solution is that the new points get arrows to all points of `X`. Where `F` has no arrow, the new
arrow has an index outside of `J`, and so the copy does not see it. But the arrow allows a slightly
larger error, and this leaves enough room.

* `Rounded.Rounding.Frame.exists_addPoint`: conditions under which a frame can be extended by one
  point with given arrows, a given position and given colours.
* `Rounded.Rounding.Frame.Copies`: the map `h` is a copy of a finite part of a frame, for finitely
  many indices and precisions.
* `Rounded.Indexing`, `Rounded.exists_indexing`: the indices of the new arrows.
* `Rounded.Indexing.exists_pos`: the position of the new point. Here Helly's theorem is used.
* `Rounded.Rounding.Frame.extend_one`, `Rounded.Rounding.Frame.exists_extend`: the extension by one
  point and by finitely many points.
-/

@[expose] public noncomputable section

namespace Rounded

universe w

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G}

/-! ### One new point with given arrows and colours -/

section AddPoint

variable {M : Type*}

/-- Add a new point `none` to a set with functions. If `t n = some b`, then there is an arrow of
index `n` from the new point to `b`; if `t n = none`, then there is no arrow of index `n`. -/
def addMove (mv : ℕ → M → M) (t : ℕ → Option M) : ℕ → Option M → Option M
  | n, some a => some (mv n a)
  | n, none => t n

@[simp] theorem addMove_some (mv : ℕ → M → M) (t : ℕ → Option M) (n : ℕ) (a : M) :
    addMove mv t n (some a) = some (mv n a) := rfl

@[simp] theorem addMove_none (mv : ℕ → M → M) (t : ℕ → Option M) (n : ℕ) :
    addMove mv t n none = t n := rfl

/-- **One new point.** Let `E` be a frame on `M`. We want to add a point with the position `p` in
the component `Q` of `E` (or in a component of its own, if `Q` is empty), with an arrow of index `n`
to `b` whenever `t n = some b`, and with the colour `c k b` for the pair of the new point and `b`
whenever `pre k b`. This is possible if the prescribed colours satisfy the conditions of a
frame. -/
theorem Rounding.Frame.exists_addPoint (E : R.Frame M) (t : ℕ → Option M)
    (ht : ∀ n m b, t n = some b → t m = some b → n = m) (Q : M → Prop)
    (hQ : ∀ b b', Q b → (Q b' ↔ E.comp b b')) (hQc : R.conn → ∀ b, Q b) (p : P)
    (pre : ℕ → M → Prop) (c : ∀ k, M → G k)
    (err : ∀ k b, pre k b → Q b → (∀ n, t n ≠ some b) →
      ‖E.pos b - p - R.val k (c k b)‖ ≤ rad k)
    (err_arrow : ∀ k n b, pre k b → Q b → t n = some b → ‖E.pos b - p - R.val k (c k b)‖ ≤ tol n k)
    (pair : ∀ n k m l b b', pre k b → pre l b' → Q b → Q b' → t n = some b → t m = some b' →
      ‖R.val k (c k b) + R.val (mesh n k m l) (E.col (mesh n k m l) b b') - R.val l (c l b')‖ ≤
        tol n k + tol m l - 2 * rad (mesh n k m l)) :
    ∃ E' : R.Frame (Option M), E'.mv = addMove E.mv t ∧ E.Embeds E' some ∧
      (∀ b, E'.comp none (some b) ↔ Q b) ∧ E'.pos none = p ∧ (∀ b, E'.pos (some b) = E.pos b) ∧
      ∀ k b, pre k b → E'.col k none (some b) = c k b := by
  let D : R.PreFrame (Option M) :=
    { mv := addMove E.mv t
      comp := fun
        | some a, some b => E.comp a b
        | none, some b => Q b
        | some b, none => Q b
        | none, none => True
      pos := fun
        | some a => E.pos a
        | none => p
      col := fun k => fun
        | some a, some b => E.col k a b
        | none, some b => c k b
        | some b, none => -c k b
        | none, none => 0
      pre := fun k => fun
        | some _, some _ => True
        | none, some b => pre k b
        | some b, none => pre k b
        | none, none => True
      comp_equiv := by
        refine ⟨?_, ?_, ?_⟩
        · rintro (_ | a)
          exacts [trivial, E.comp_equiv.refl a]
        · rintro (_ | a) (_ | b) h
          exacts [trivial, h, h, E.comp_equiv.symm h]
        · rintro (_ | a) (_ | b) (_ | d) h h'
          exacts [trivial, h', trivial, (hQ b d h).2 h', h, (hQ a d h).1 h',
            (hQ b a h').2 (E.comp_equiv.symm h), E.comp_equiv.trans h h']
      comp_of_conn := by
        rintro hc (_ | a) (_ | b)
        exacts [trivial, hQc hc b, hQc hc a, E.comp_of_conn hc a b]
      acyclic := E.acyclic.option fun _ _ => rfl
      index_inj := by
        rintro n m (_ | a) h hne
        · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
          exact ht n m b hb (h.symm.trans hb)
        · exact E.index_inj n m a (Option.some.inj h) fun e => hne (congrArg some e)
      pre_self := by
        rintro k (_ | a) <;> trivial
      pre_symm := by
        rintro k (_ | a) (_ | b) h <;> exact h
      col_self := by
        rintro k (_ | a)
        exacts [rfl, E.col_self k a]
      col_symm := by
        rintro k (_ | a) (_ | b) - h
        exacts [neg_zero.symm, rfl, (neg_neg _).symm, E.col_symm k a b h]
      err := by
        rintro k (_ | a) (_ | b) hp h hne hx hy
        · exact (hne rfl).elim
        · exact err k b hp h hx
        · refine le_of_eq_of_le ?_ (err k a hp h hy)
          rw [← norm_neg]
          refine congrArg _ ?_
          simp only [map_neg]
          abel
        · exact E.err k a b h (fun e => hne (congrArg some e))
            (fun n e => hx n (congrArg some e)) fun n e => hy n (congrArg some e)
      err_arrow := by
        rintro k n (_ | a) hp h hne
        · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
          rw [addMove_none] at hb
          simp only [addMove_none, hb] at hp h ⊢
          exact err_arrow k n b hp h hb
        · exact E.err_arrow k n a h fun e => hne (congrArg some e)
      pair := by
        rintro n k m l (_ | a) hp hp' h h' hne hne'
        · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
          obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 hne'
          rw [addMove_none] at hb hb'
          simp only [addMove_none, hb, hb'] at hp hp' h h' ⊢
          exact ⟨trivial, pair n k m l b b' hp hp' h h' hb hb'⟩
        · exact ⟨trivial, E.pair n k m l a h h' (fun e => hne (congrArg some e))
            fun e => hne' (congrArg some e)⟩ }
  refine ⟨D.toFrame, rfl, ⟨Option.some_injective M, fun _ _ => rfl, fun _ _ => Iff.rfl,
    fun k a b _ => ?_⟩, fun _ => Iff.rfl, rfl, fun _ => rfl, fun k b h => ?_⟩
  · exact D.toFrame_col (x := some a) (y := some b) trivial
  · exact D.toFrame_col (x := none) (y := some b) h

end AddPoint

/-! ### Indices for the new arrows -/

section Indexing

variable {N : Type*}

/-- Indices for the arrows from a copy of the point `v` to the copies of the points of `X`: the old
index if there is an arrow from `v` to `z` already, and otherwise an index outside of `J`. -/
structure Indexing (mv : ℕ → N → N) (X : Finset N) (v : N) (J : Finset ℕ) (ν : N → ℕ) : Prop where
  injOn : Set.InjOn ν X
  eq_of_move : ∀ z ∈ X, ∀ n, mv n v = z → ν z = n
  move_of_mem : ∀ z ∈ X, ν z ∈ J → mv (ν z) v = z

theorem exists_indexing {mv : ℕ → N → N} (hmv : ∀ n m x, mv n x = mv m x → mv n x ≠ x → n = m)
    (X : Finset N) {v : N} (hv : v ∉ X) (J : Finset ℕ) : ∃ ν, Indexing mv X v J ν := by
  classical
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injOn.1 X.countable_toSet
  let a : N → ℕ := fun z => if hz : ∃ n, mv n v = z then hz.choose else 0
  have ha {z : N} (hz : ∃ n, mv n v = z) : mv (a z) v = z := by
    simp only [a, dite_eq_left hz]
    exact hz.choose_spec
  let B : ℕ := max (J.sup id) (X.sup a) + 1
  have hB {z : N} (hz : z ∈ X) : a z < B :=
    Nat.lt_succ_of_le ((Finset.le_sup (f := a) hz).trans (le_max_right _ _))
  have hJ {n : ℕ} (hn : n ∈ J) : n < B :=
    Nat.lt_succ_of_le ((Finset.le_sup (f := id) hn).trans (le_max_left _ _))
  refine ⟨fun z => if ∃ n, mv n v = z then a z else B + e z, ⟨?_, ?_, ?_⟩⟩
  · intro z hz z' hz' h
    have hzX : z ∈ X := hz
    have hzX' : z' ∈ X := hz'
    dsimp only at h
    split_ifs at h with h₁ h₂ h₂
    · rw [← ha h₁, ← ha h₂, h]
    · have := hB hzX
      omega
    · have := hB hzX'
      omega
    · exact he hz hz' (by omega)
  · rintro z hz n rfl
    have h : ∃ m, mv m v = mv n v := ⟨n, rfl⟩
    rw [ite_eq_left h]
    exact hmv _ _ v (ha h) fun e => hv (by rwa [← e, ha h])
  · intro z hz h
    split_ifs at h ⊢ with h₁
    · exact ha h₁
    · have := hJ h
      omega

end Indexing

/-! ### Copies of finite parts -/

section Copies

variable {N : Type*} {M : Type*}

/-- `h` copies the finite part `X` of the frame `F` into the frame `E`. The functions with an index
in `J` are respected, as far as they stay in `X`. Points of one component are mapped to points of
one component, and the colours of precision at most `K` are kept. Two points from different
components are mapped to points of different components, or their colour of precision `0` says that
their distance is more than about `H`. -/
structure Rounding.Frame.Copies (F : R.Frame N) (E : R.Frame M) (J : Finset ℕ) (K : ℕ) (H : ℝ)
    (X : Finset N) (h : N → M) : Prop where
  injOn : Set.InjOn h X
  mv : ∀ n ∈ J, ∀ u ∈ X, F.mv n u ∈ X → E.mv n (h u) = h (F.mv n u)
  near : ∀ u ∈ X, ∀ w ∈ X, F.comp u w →
    E.comp (h u) (h w) ∧ ∀ k ≤ K, E.col k (h u) (h w) = F.col k u w
  far : ∀ u ∈ X, ∀ w ∈ X, ¬F.comp u w → E.comp (h u) (h w) →
    H < ‖R.val 0 (E.col 0 (h u) (h w))‖

variable {F : R.Frame N} {E : R.Frame M} {J J' : Finset ℕ} {K K' : ℕ} {H H' : ℝ} {X X' : Finset N}
  {h : N → M}

/-- Every finite part of a frame is a copy of itself. -/
theorem Rounding.Frame.Copies.refl (F : R.Frame N) (J : Finset ℕ) (K : ℕ) (H : ℝ) (X : Finset N) :
    F.Copies F J K H X id where
  injOn := Function.injective_id.injOn
  mv _ _ _ _ _ := rfl
  near _ _ _ _ h := ⟨h, fun _ _ => rfl⟩
  far _ _ _ _ h h' := (h h').elim

/-- A copy is also a copy of every smaller part, for fewer indices and a lower precision. -/
theorem Rounding.Frame.Copies.mono (hJ : J ⊆ J') (hK : K ≤ K') (hH : H ≤ H') (hX : X ⊆ X')
    (hc : F.Copies E J' K' H' X' h) : F.Copies E J K H X h where
  injOn := hc.injOn.mono (Finset.coe_subset.2 hX)
  mv n hn u hu hu' := hc.mv n (hJ hn) u (hX hu) (hX hu')
  near u hu w hw huw := (hc.near u (hX hu) w (hX hw) huw).imp_right fun h k hk => h k (hk.trans hK)
  far u hu w hw huw huw' := hH.trans_lt (hc.far u (hX hu) w (hX hw) huw huw')

end Copies

/-! ### The position of the new point -/

section Position

variable {N : Type*} {F : R.Frame N} {X : Finset N} {v : N} {J : Finset ℕ} {ν : N → ℕ}

/-- The error of the colour of `(v, z)` is as small as the index `ν z` requires. If it is larger
than for a pair without an arrow, then there is an arrow of index `ν z` from `v` to `z`. -/
theorem Indexing.norm_err_le (hν : Indexing F.mv X v J ν) (hvX : v ∉ X)
    (hv : ∀ u ∈ X, ∀ n, F.mv n u ≠ v) {z : N} (hz : z ∈ X) (hvz : F.comp v z) (k : ℕ) :
    ‖F.pos z - F.pos v - R.val k (F.col k v z)‖ ≤ tol (ν z) k ∧
      (F.mv (ν z) v = z ∨ ∀ l, ‖F.pos z - F.pos v - R.val l (F.col l v z)‖ ≤ rad l) := by
  have hne : z ≠ v := fun e => hvX (e ▸ hz)
  by_cases h : ∃ n, F.mv n v = z
  · obtain ⟨n, hn⟩ := h
    obtain rfl := hν.eq_of_move z hz n hn
    have := F.err_arrow k (ν z) v (by rwa [hn]) (by rwa [hn])
    rw [hn] at this
    exact ⟨this, .inl hn⟩
  · have h' : ∀ l, ‖F.pos z - F.pos v - R.val l (F.col l v z)‖ ≤ rad l := fun l =>
      F.err l v z hvz hne.symm (not_exists.1 h) (hv z hz)
    exact ⟨(h' k).trans (rad_le_tol _ _), .inr h'⟩

/-- The condition on two arrows with the source `v` holds for the indices `ν`, also if the arrows do
not exist in `F`. -/
theorem Indexing.norm_pair_le (hν : Indexing F.mv X v J ν) (hvX : v ∉ X)
    (hv : ∀ u ∈ X, ∀ n, F.mv n u ≠ v) {z z' : N} (hz : z ∈ X) (hz' : z' ∈ X) (hvz : F.comp v z)
    (hvz' : F.comp v z') (k l : ℕ) :
    ‖R.val k (F.col k v z) + R.val (mesh (ν z) k (ν z') l) (F.col (mesh (ν z) k (ν z') l) z z') -
      R.val l (F.col l v z')‖ ≤ tol (ν z) k + tol (ν z') l - 2 * rad (mesh (ν z) k (ν z') l) := by
  obtain ⟨h₁, h₂⟩ := hν.norm_err_le hvX hv hz hvz k
  obtain ⟨h₁', h₂'⟩ := hν.norm_err_le hvX hv hz' hvz' l
  have key (h : ‖F.pos z - F.pos v - R.val k (F.col k v z)‖ ≤ rad k ∨
      ‖F.pos z' - F.pos v - R.val l (F.col l v z')‖ ≤ rad l) := by
    refine norm_star_le (c'' := R.val (mesh (ν z) k (ν z') l) (F.col (mesh (ν z) k (ν z') l) z z'))
      h₁ h₁' ?_ h
    rw [sub_sub_sub_cancel_right]
    exact F.err_three _ (F.comp_equiv.trans (F.comp_equiv.symm hvz) hvz')
  rcases h₂ with e | h₂
  · rcases h₂' with e' | h₂'
    · have hne : z ≠ v := fun e => hvX (e ▸ hz)
      have hne' : z' ≠ v := fun e => hvX (e ▸ hz')
      have := F.pair (ν z) k (ν z') l v
      rw [e, e'] at this
      exact this hvz hvz' hne hne'
    · exact key (.inr (h₂' l))
  · exact key (.inl (h₂ k))

/-- **The position of the new point.** If the colours between the points of `X` are kept with a
sufficient precision, then there is a position for a copy of `v` that fits to all given colours of
precision at most `K`. This is the place where Helly's theorem is used. -/
theorem Indexing.exists_pos {N : Type} {M : Type*} {F : R.Frame N} {E : R.Frame M} {X : Finset N}
    {v : N} {J : Finset ℕ} {ν : N → ℕ} (hν : Indexing F.mv X v J ν) (hvX : v ∉ X)
    (hv : ∀ u ∈ X, ∀ n, F.mv n u ≠ v) {K : ℕ} {h : N → M}
    (near : ∀ u ∈ X, ∀ w ∈ X, F.comp u w →
      E.comp (h u) (h w) ∧ ∀ k ≤ X.sup ν + K + 3, E.col k (h u) (h w) = F.col k u w) :
    ∃ p : P, ∀ z ∈ X, F.comp v z → ∀ k ≤ K,
      ‖E.pos (h z) - p - R.val k (F.col k v z)‖ ≤ tol (ν z) k := by
  classical
  have ⟨p, hp⟩ := R.helly (ι := N × ℕ) (X.filter (F.comp v) ×ˢ Finset.range (K + 1))
    (fun q => E.pos (h q.1) - R.val q.2 (F.col q.2 v q.1)) (fun q => tol (ν q.1) q.2) ?_ ?_
  · refine ⟨p, fun z hz hvz k hk => ?_⟩
    have := hp (z, k) (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hz, hvz⟩,
      Finset.mem_range.2 (Nat.lt_succ_of_le hk)⟩)
    rw [← norm_neg] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    abel
  · rintro ⟨z, k⟩ -
    have h₁ := tol_le (ν z) k
    have h₂ := rad_antitone (Nat.zero_le k)
    have h₃ := rad_pos 0
    dsimp only
    linarith
  · rintro ⟨z, k⟩ hq ⟨z', l⟩ hq'
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hq hq'
    obtain ⟨⟨hz, hvz⟩, hk⟩ := hq
    obtain ⟨⟨hz', hvz'⟩, hl⟩ := hq'
    have h₁ := hν.norm_pair_le hvX hv hz hz' hvz hvz' k l
    have hzz : F.comp z z' := F.comp_equiv.trans (F.comp_equiv.symm hvz) hvz'
    obtain ⟨h₂, h₃⟩ := near z hz z' hz' hzz
    have h₄ := E.err_three (mesh (ν z) k (ν z') l) h₂
    have hm : mesh (ν z) k (ν z') l ≤ X.sup ν + K + 3 := by
      have := Finset.le_sup (f := ν) hz
      have := Finset.le_sup (f := ν) hz'
      unfold mesh
      omega
    rw [h₃ _ hm] at h₄
    have h₅ := rad_pos (mesh (ν z) k (ν z') l)
    dsimp only
    refine le_trans (le_of_eq_of_le (congrArg _ ?_) (norm_sub_le
      (-(E.pos (h z') - E.pos (h z) -
        R.val (mesh (ν z) k (ν z') l) (F.col (mesh (ν z) k (ν z') l) z z')))
      (R.val k (F.col k v z) + R.val (mesh (ν z) k (ν z') l) (F.col (mesh (ν z) k (ν z') l) z z') -
        R.val l (F.col l v z')))) ?_
    · abel
    · rw [norm_neg]
      linarith

end Position

/-! ### The extension by a copy of a point -/

section Extend

section Move

variable {N M : Type*} {X : Finset N} {h : N → M} {ν : N → ℕ}

open Classical in
/-- The targets of the arrows from the new point: there is an arrow of index `ν z` to `h z` for
every `z ∈ X`, and there are no other arrows. -/
def newArrow (X : Finset N) (h : N → M) (ν : N → ℕ) (n : ℕ) : Option M :=
  if hn : ∃ z ∈ X, ν z = n then some (h hn.choose) else none

/-- One new point `none`, with an arrow of index `ν z` to `h z` for every `z ∈ X`. The definition
does not mention components, positions or colours. -/
def optionMove (mv : ℕ → M → M) (X : Finset N) (h : N → M) (ν : N → ℕ) : ℕ → Option M → Option M :=
  addMove mv (newArrow X h ν)

/-- Extend the map `h` by sending `v` to the new point `none`. -/
def optionMap [DecidableEq N] (h : N → M) (v u : N) : Option M := if u = v then none else some (h u)

theorem newArrow_eq_some_iff (hν : Set.InjOn ν X) {n : ℕ} {b : M} :
    newArrow X h ν n = some b ↔ ∃ z ∈ X, ν z = n ∧ h z = b := by
  unfold newArrow
  split_ifs with hn
  · obtain ⟨hz, hz'⟩ := hn.choose_spec
    refine ⟨fun e => ⟨_, hz, hz', Option.some.inj e⟩, ?_⟩
    rintro ⟨z, hzX, rfl, rfl⟩
    rw [hν hz hzX hz']
  · refine ⟨fun e => (by cases e), ?_⟩
    rintro ⟨z, hz, hz', -⟩
    exact (hn ⟨z, hz, hz'⟩).elim

theorem newArrow_eq_none {n : ℕ} (hn : ∀ z ∈ X, ν z ≠ n) : newArrow X h ν n = none :=
  dite_eq_right fun ⟨z, hz, hz'⟩ => hn z hz hz'

@[simp] theorem optionMap_self [DecidableEq N] (h : N → M) (v : N) : optionMap h v v = none :=
  ite_eq_left rfl

theorem optionMap_of_ne [DecidableEq N] (h : N → M) {v u : N} (hu : u ≠ v) :
    optionMap h v u = some (h u) :=
  ite_eq_right hu

end Move

/-- **A copy of one more point.** Let `h` be a copy of the finite part `X` of the frame `F` in the
frame `E`, and let `v` be another point of `F` to which no arrow leads from `X`. Then `E` can be
extended by one point `none` such that `h` together with `v ↦ none` is a copy of `insert v X`. The
copy of `X` must be sufficiently good: the precision depends on `X` and on the indices `ν` of the
new arrows, but not on `E` and `h`. -/
theorem Rounding.Frame.extend_one {N : Type} {M : Type*} [DecidableEq N] (F : R.Frame N)
    (E : R.Frame M) {X : Finset N} {v : N} (hvX : v ∉ X) (hv : ∀ u ∈ X, ∀ n, F.mv n u ≠ v)
    {J : Finset ℕ} {ν : N → ℕ} (hν : Indexing F.mv X v J ν) (K : ℕ) {H : ℝ} {h : N → M}
    (hc : F.Copies E J (X.sup ν + K + 3) (H + ∑ z ∈ X, ‖R.val 0 (F.col 0 v z)‖ + 1) X h) :
    ∃ E' : R.Frame (Option M), E'.mv = optionMove E.mv X h ν ∧ E.Embeds E' some ∧
      F.Copies E' J K H (insert v X) (optionMap h v) := by
  classical
  -- the position and the component of the new point
  obtain ⟨p, hp⟩ := hν.exists_pos hvX hv hc.near
  let Q : M → Prop := fun b => R.conn ∨ ∃ z ∈ X, F.comp v z ∧ E.comp (h z) b
  have hQ : ∀ b b', Q b → (Q b' ↔ E.comp b b') := by
    rintro b b' (hR | ⟨z, hz, hvz, hzb⟩)
    · exact ⟨fun _ => E.comp_of_conn hR _ _, fun _ => .inl hR⟩
    · refine ⟨?_, fun hb => .inr ⟨z, hz, hvz, E.comp_equiv.trans hzb hb⟩⟩
      rintro (hR | ⟨z', hz', hvz', hzb'⟩)
      · exact E.comp_of_conn hR _ _
      · have := (hc.near z hz z' hz' (F.comp_equiv.trans (F.comp_equiv.symm hvz) hvz')).1
        exact E.comp_equiv.trans (E.comp_equiv.symm hzb) (E.comp_equiv.trans this hzb')
  -- the prescribed colours
  let g : M → N := fun b => if hb : ∃ z ∈ X, h z = b then hb.choose else v
  have hg {z : N} (hz : z ∈ X) : g (h z) = z := by
    have hb : ∃ z' ∈ X, h z' = h z := ⟨z, hz, rfl⟩
    simp only [g, dite_eq_left hb]
    exact hc.injOn hb.choose_spec.1 hz hb.choose_spec.2
  obtain ⟨E', hmv, hemb, hcomp, hpos, hpos', hcol⟩ := E.exists_addPoint (newArrow X h ν)
    (fun n m b hn hm => by
      obtain ⟨z, hz, rfl, rfl⟩ := (newArrow_eq_some_iff hν.injOn).1 hn
      obtain ⟨z', hz', rfl, e⟩ := (newArrow_eq_some_iff hν.injOn).1 hm
      rw [hc.injOn hz' hz e])
    Q hQ (fun hR _ => .inl hR) p (fun k b => k ≤ K ∧ ∃ z ∈ X, F.comp v z ∧ h z = b)
    (fun k b => F.col k v (g b))
    (by
      rintro k _ ⟨-, z, hz, hvz, rfl⟩ - hn
      exact (hn (ν z) ((newArrow_eq_some_iff hν.injOn).2 ⟨z, hz, rfl, rfl⟩)).elim)
    (by
      rintro k n _ ⟨hk, z, hz, hvz, rfl⟩ - hn
      obtain ⟨z', hz', rfl, e⟩ := (newArrow_eq_some_iff hν.injOn).1 hn
      obtain rfl := hc.injOn hz' hz e
      rw [hg hz]
      exact hp _ hz hvz k hk)
    (by
      rintro n k m l _ _ ⟨hk, z, hz, hvz, rfl⟩ ⟨hl, z', hz', hvz', rfl⟩ - - hn hm
      obtain ⟨y, hy, rfl, e⟩ := (newArrow_eq_some_iff hν.injOn).1 hn
      obtain rfl := hc.injOn hy hz e
      obtain ⟨y', hy', rfl, e'⟩ := (newArrow_eq_some_iff hν.injOn).1 hm
      obtain rfl := hc.injOn hy' hz' e'
      have hm : mesh (ν y) k (ν y') l ≤ X.sup ν + K + 3 := by
        have := Finset.le_sup (f := ν) hz
        have := Finset.le_sup (f := ν) hz'
        unfold mesh
        omega
      rw [hg hz, hg hz', (hc.near _ hz _ hz'
        (F.comp_equiv.trans (F.comp_equiv.symm hvz) hvz')).2 _ hm]
      exact hν.norm_pair_le hvX hv hz hz' hvz hvz' k l)
  have hmem {u : N} (hu : u ∈ insert v X) : u = v ∨ u ≠ v ∧ u ∈ X := by
    rcases Finset.mem_insert.1 hu with rfl | hu
    exacts [.inl rfl, .inr ⟨fun e => hvX (e ▸ hu), hu⟩]
  -- the colours of the new point and the points of `X`
  have near_v : ∀ w ∈ X, F.comp v w → E'.comp none (some (h w)) ∧
      ∀ k ≤ K, E'.col k none (some (h w)) = F.col k v w := fun w hw hvw => by
    refine ⟨(hcomp _).2 (.inr ⟨w, hw, hvw, E.comp_equiv.refl _⟩), fun k hk => ?_⟩
    rw [hcol k _ ⟨hk, w, hw, hvw, rfl⟩, hg hw]
  have far_v : ∀ w ∈ X, ¬F.comp v w → E'.comp none (some (h w)) →
      H < ‖R.val 0 (E'.col 0 none (some (h w)))‖ := fun w hw hvw hc' => by
    obtain hR | ⟨z, hz, hvz, hzw⟩ := (hcomp _).1 hc'
    · exact (hvw (F.comp_of_conn hR _ _)).elim
    have h₁ := hc.far z hz w hw (fun e => hvw (F.comp_equiv.trans hvz e)) hzw
    have h₂ := E.err_three 0 hzw
    have h₃ := E'.err_three 0 hc'
    have h₄ := (hp z hz hvz 0 (Nat.zero_le K)).trans (tol_le _ _)
    have h₅ : ‖R.val 0 (F.col 0 v z)‖ ≤ ∑ z ∈ X, ‖R.val 0 (F.col 0 v z)‖ :=
      Finset.single_le_sum (f := fun z => ‖R.val 0 (F.col 0 v z)‖) (fun _ _ => norm_nonneg _) hz
    rw [hpos, hpos'] at h₃
    have h₆ : R.val 0 (E.col 0 (h z) (h w)) = R.val 0 (E'.col 0 none (some (h w))) -
        R.val 0 (F.col 0 v z) + (E.pos (h w) - p - R.val 0 (E'.col 0 none (some (h w)))) -
        (E.pos (h z) - p - R.val 0 (F.col 0 v z)) -
        (E.pos (h w) - E.pos (h z) - R.val 0 (E.col 0 (h z) (h w))) := by abel
    have h₇ := congrArg norm h₆
    have h₈ := norm_sub_le (R.val 0 (E'.col 0 none (some (h w)))) (R.val 0 (F.col 0 v z))
    have h₉ := norm_add_le (R.val 0 (E'.col 0 none (some (h w))) - R.val 0 (F.col 0 v z))
      (E.pos (h w) - p - R.val 0 (E'.col 0 none (some (h w))))
    have h₁₀ := norm_sub_le (R.val 0 (E'.col 0 none (some (h w))) - R.val 0 (F.col 0 v z) +
      (E.pos (h w) - p - R.val 0 (E'.col 0 none (some (h w)))))
      (E.pos (h z) - p - R.val 0 (F.col 0 v z))
    have h₁₁ := norm_sub_le (R.val 0 (E'.col 0 none (some (h w))) - R.val 0 (F.col 0 v z) +
      (E.pos (h w) - p - R.val 0 (E'.col 0 none (some (h w)))) -
      (E.pos (h z) - p - R.val 0 (F.col 0 v z)))
      (E.pos (h w) - E.pos (h z) - R.val 0 (E.col 0 (h z) (h w)))
    rw [rad_zero] at h₂ h₃ h₄
    linarith
  refine ⟨E', hmv, hemb, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro u hu w hw e
    rcases hmem hu with rfl | ⟨huv, huX⟩ <;> rcases hmem hw with rfl | ⟨hwv, hwX⟩
    · rfl
    · rw [optionMap_self, optionMap_of_ne h hwv] at e
      cases e
    · rw [optionMap_self, optionMap_of_ne h huv] at e
      cases e
    · rw [optionMap_of_ne h huv, optionMap_of_ne h hwv] at e
      exact hc.injOn huX hwX (Option.some.inj e)
  · intro n hn u hu hu'
    rcases hmem hu with rfl | ⟨huv, huX⟩
    · rw [optionMap_self, hmv, addMove_none]
      rcases hmem hu' with e | ⟨hne, hz⟩
      · rw [e, optionMap_self]
        refine newArrow_eq_none fun z hz hz' => ?_
        have := hν.move_of_mem z hz (hz' ▸ hn)
        rw [hz', e] at this
        exact hvX (this ▸ hz)
      · rw [optionMap_of_ne h hne]
        exact (newArrow_eq_some_iff hν.injOn).2 ⟨_, hz, hν.eq_of_move _ hz n rfl, rfl⟩
    · have hne := hv u huX n
      have hz : F.mv n u ∈ X := (hmem hu').elim (fun e => (hne e).elim) And.right
      rw [optionMap_of_ne h huv, optionMap_of_ne h hne, ← hemb.mv, hc.mv n hn u huX hz]
  · intro u hu w hw huw
    rcases hmem hu with rfl | ⟨huv, huX⟩ <;> rcases hmem hw with rfl | ⟨hwv, hwX⟩
    · exact ⟨E'.comp_equiv.refl _, fun k _ => by rw [E'.col_self, F.col_self]⟩
    · rw [optionMap_self, optionMap_of_ne h hwv]
      exact near_v w hwX huw
    · rw [optionMap_self, optionMap_of_ne h huv]
      obtain ⟨h₁, h₂⟩ := near_v u huX (F.comp_equiv.symm huw)
      refine ⟨E'.comp_equiv.symm h₁, fun k hk => ?_⟩
      rw [E'.col_symm k _ _ h₁, h₂ k hk, F.col_symm k _ _ (F.comp_equiv.symm huw)]
    · rw [optionMap_of_ne h huv, optionMap_of_ne h hwv, hemb.comp]
      obtain ⟨h₁, h₂⟩ := hc.near u huX w hwX huw
      exact ⟨h₁, fun k hk => (hemb.col k _ _ h₁).trans (h₂ k (by omega))⟩
  · intro u hu w hw huw huw'
    rcases hmem hu with rfl | ⟨huv, huX⟩ <;> rcases hmem hw with rfl | ⟨hwv, hwX⟩
    · exact (huw (F.comp_equiv.refl _)).elim
    · rw [optionMap_self, optionMap_of_ne h hwv] at huw' ⊢
      exact far_v w hwX huw huw'
    · rw [optionMap_self, optionMap_of_ne h huv] at huw' ⊢
      have h₁ := E'.comp_equiv.symm huw'
      rw [E'.col_symm 0 _ _ h₁, map_neg, norm_neg]
      exact far_v u huX (fun e => huw (F.comp_equiv.symm e)) h₁
    · rw [optionMap_of_ne h huv, optionMap_of_ne h hwv] at huw' ⊢
      have h₁ := (hemb.comp _ _).1 huw'
      rw [hemb.col 0 _ _ h₁]
      have h₂ := hc.far u huX w hwX huw h₁
      have h₃ : 0 ≤ ∑ z ∈ X, ‖R.val 0 (F.col 0 v z)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith

/-- **A copy of finitely many more points.** Let `X ⊆ Y` be finite parts of a frame `F` such that
every arrow from `X` into `Y` ends in `X`. Every sufficiently good copy of `X` in a frame `E` can be
extended to a copy of `Y` in an extension of `E`. How good the copy of `X` must be depends only on
`F`, `X`, `Y` and on the quality `J`, `K`, `H` that is wanted for the copy of `Y`. -/
theorem Rounding.Frame.exists_extend {N : Type} (F : R.Frame N) (X Y : Finset N) (hXY : X ⊆ Y)
    (hX : ∀ u ∈ X, ∀ n, F.mv n u ∈ Y → F.mv n u ∈ X) (J : Finset ℕ) (K : ℕ) (H : ℝ) :
    ∃ (K' : ℕ) (H' : ℝ), ∀ {M : Type w} (E : R.Frame M) (h : N → M), F.Copies E J K' H' X h →
      ∃ (M' : Type w) (E' : R.Frame M') (i : M → M') (h' : N → M'), E.Embeds E' i ∧
        (∀ u ∈ X, h' u = i (h u)) ∧ F.Copies E' J K H Y h' := by
  classical
  induction hn : (Y \ X).card generalizing X with
  | zero =>
    obtain rfl : X = Y :=
      hXY.antisymm (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn))
    exact ⟨K, H, fun E h hc => ⟨_, E, id, h, .refl E, fun _ _ => rfl, hc⟩⟩
  | succ n ih =>
    -- a point outside of `X` all of whose arrows into `Y` end in `X`
    obtain ⟨v, hv, hsink⟩ := F.acyclic.exists_sink (V := Y \ X) (Finset.card_pos.1 (by omega))
    obtain ⟨hvY, hvX⟩ := Finset.mem_sdiff.1 hv
    have hv' : ∀ u ∈ X, ∀ n, F.mv n u ≠ v := fun u hu n e => hvX (e ▸ hX u hu n (e ▸ hvY))
    have hins : ∀ u ∈ insert v X, ∀ n, F.mv n u ∈ Y → F.mv n u ∈ insert v X := by
      intro u hu n huY
      rcases Finset.mem_insert.1 hu with rfl | hu
      · by_cases h : F.mv n u ∈ X
        · exact Finset.mem_insert_of_mem h
        · rw [hsink n (Finset.mem_sdiff.2 ⟨huY, h⟩)]
          exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hX u hu n huY)
    have hcard : (Y \ insert v X).card = n := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem hv, hn, Nat.add_sub_cancel]
    obtain ⟨K₁, H₁, h₁⟩ := ih (insert v X) (Finset.insert_subset hvY hXY) hins hcard
    obtain ⟨ν, hν⟩ := exists_indexing F.index_inj X hvX J
    refine ⟨X.sup ν + K₁ + 3, H₁ + ∑ z ∈ X, ‖R.val 0 (F.col 0 v z)‖ + 1, fun E h hc => ?_⟩
    obtain ⟨E₁, -, hemb, hc₁⟩ := F.extend_one E hvX hv' hν K₁ hc
    obtain ⟨M', E', i, h', hi, hh, hc'⟩ := h₁ E₁ _ hc₁
    refine ⟨M', E', i ∘ some, h', hi.trans hemb, fun u hu => ?_, hc'⟩
    have huv : u ≠ v := fun e => hvX (e ▸ hu)
    rw [hh u (Finset.mem_insert_of_mem hu), optionMap_of_ne h huv, Function.comp_apply]

end Extend

end Rounded
