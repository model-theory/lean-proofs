module

public import Formalized.Common.Rounded.Extension
public import Formalized.P0059.Structure

/-!
# Extensions of families of frames by new elements

This file contains the main step for the model completion of the class of families of frames (see
`Formalized.P0059.Family`). A finite part `Y` of a family `F` is given, and a copy of a smaller part
`X` in another family `E`. No arrow leads from `X` to an element of `Y` outside of `X`. We want to
extend `E` by finitely many elements such that the copy of `X` becomes part of a copy of `Y`.

For one frame this is done in `Formalized.Common.Rounded.Extension`. In a family there are two more
tasks. First, a new element needs a place in the charts of all old elements, and its arrows must be
the same in all charts. The indices of the new arrows depend only on the functions of `F`, and so
the result on one frame can be used for each chart separately. Second, a new element needs a chart
of its own.

* `P0059.exists_transport`: a finite part of a frame can be copied exactly to a set on which only
  the functions are given. This gives the chart of a new element.
* `P0059.Family.Copies`: the map `h` is a copy of a finite part of a family.
* `P0059.Family.extend_one`, `P0059.Family.exists_extend`: the extension by one element and by
  finitely many elements.
-/

@[expose] public noncomputable section

universe w

namespace P0059

open Rounded

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G}

/-! ### The chart of a new element -/

section Transport

variable {N M : Type*} {F : R.Frame N} {X : Finset N} {h : N → M} {mv : ℕ → M → M}

/-- Let `h` be a map on the finite part `X` of a frame that respects all arrows inside of `X`. If
the new functions `mv` have an arrow from `h u` to `h w`, then the error of the colour of `(u, w)`
is as small as the index of this arrow requires. If it is larger than for a pair without an arrow,
then there is an arrow of the same index from `u` to `w`. -/
theorem norm_err_le_of_arrow (hac : Acyclic mv)
    (hidx : ∀ n m x, mv n x = mv m x → mv n x ≠ x → n = m)
    (harr : ∀ n, ∀ u ∈ X, F.mv n u ∈ X → F.mv n u ≠ u → mv n (h u) = h (F.mv n u))
    {n : ℕ} {u w : N} (hu : u ∈ X) (hw : w ∈ X) (huw : F.comp u w) (hn : mv n (h u) = h w)
    (hne : h w ≠ h u) (k : ℕ) :
    ‖F.pos w - F.pos u - R.val k (F.col k u w)‖ ≤ tol n k ∧
      (F.mv n u = w ∨ ∀ l, ‖F.pos w - F.pos u - R.val l (F.col l u w)‖ ≤ rad l) := by
  have hne' : w ≠ u := fun e => hne (congrArg h e)
  by_cases h₁ : ∃ m, F.mv m u = w
  · obtain ⟨m, rfl⟩ := h₁
    have h₂ := harr m u hu hw hne'
    obtain rfl : n = m := hidx n m (h u) (hn.trans h₂.symm) (hn ▸ hne)
    exact ⟨F.err_arrow k n u huw hne', .inl rfl⟩
  · have h₂ : ∀ m, F.mv m w ≠ u := by
      rintro m rfl
      have h₂ := harr m w hw hu hne'.symm
      have := hac n [m] (h (F.mv m w)) (by rw [run_cons, run_cons, run_nil, hn, h₂])
      exact hne (hn.symm.trans this)
    have h₃ l : ‖F.pos w - F.pos u - R.val l (F.col l u w)‖ ≤ rad l :=
      F.err l u w huw hne'.symm (not_exists.1 h₁) h₂
    exact ⟨(h₃ k).trans (rad_le_tol n k), .inr h₃⟩

/-- **Transport of a finite part of a frame.** Let `h` be an injective map on the finite part `X` of
a frame `F` that respects all arrows inside of `X`. Then there is a frame with the given functions
`mv` in which the image of `X` looks exactly like `X`. All other points are components of their
own. -/
theorem exists_transport (F : R.Frame N) (hR : ¬R.conn) (hinj : Set.InjOn h X) (hac : Acyclic mv)
    (hidx : ∀ n m x, mv n x = mv m x → mv n x ≠ x → n = m)
    (harr : ∀ n, ∀ u ∈ X, F.mv n u ∈ X → F.mv n u ≠ u → mv n (h u) = h (F.mv n u)) :
    ∃ E : R.Frame M, E.mv = mv ∧ ∀ u ∈ X, ∀ w ∈ X, (E.comp (h u) (h w) ↔ F.comp u w) ∧
      ∀ k, E.col k (h u) (h w) = F.col k u w := by
  classical
  rcases isEmpty_or_nonempty N with hN | ⟨⟨o⟩⟩
  · refine ⟨{ R.trivialFrame M with
      mv := mv
      comp := Eq
      comp_equiv := eq_equivalence
      comp_of_conn := fun h => (hR h).elim
      acyclic := hac
      index_inj := hidx
      col_symm := fun _ _ _ _ => neg_zero.symm
      err := fun k x y h h' => (h' h).elim
      err_arrow := fun k n x h h' => (h' h.symm).elim
      pair := fun n k m l x h _ h' => (h' h.symm).elim }, rfl, fun u => isEmptyElim u⟩
  -- the inverse of `h`
  let g : M → N := fun b => if hb : ∃ z ∈ X, h z = b then hb.choose else o
  have hg {z : N} (hz : z ∈ X) : g (h z) = z := by
    have hb : ∃ z' ∈ X, h z' = h z := ⟨z, hz, rfl⟩
    simp only [g, dite_eq_left hb]
    exact hinj hb.choose_spec.1 hz hb.choose_spec.2
  let S : M → Prop := fun b => ∃ z ∈ X, h z = b
  let D : R.PreFrame M :=
    { mv := mv
      comp := fun x y => x = y ∨ (S x ∧ S y) ∧ F.comp (g x) (g y)
      pos := fun x => F.pos (g x)
      col := fun k x y => if x = y then 0 else F.col k (g x) (g y)
      pre := fun _ x y => x = y ∨ S x ∧ S y
      comp_equiv := by
        refine ⟨fun _ => .inl rfl, ?_, ?_⟩
        · rintro x y (rfl | ⟨h, h'⟩)
          exacts [.inl rfl, .inr ⟨h.symm, F.comp_equiv.symm h'⟩]
        · rintro x y z (rfl | ⟨h₁, h₁'⟩) (rfl | ⟨h₂, h₂'⟩)
          exacts [.inl rfl, .inr ⟨h₂, h₂'⟩, .inr ⟨h₁, h₁'⟩,
            .inr ⟨⟨h₁.1, h₂.2⟩, F.comp_equiv.trans h₁' h₂'⟩]
      comp_of_conn := fun h => (hR h).elim
      acyclic := hac
      index_inj := hidx
      pre_self := fun _ _ => .inl rfl
      pre_symm := fun _ _ _ => .imp Eq.symm And.symm
      col_self := fun _ _ => ite_eq_left rfl
      col_symm := by
        rintro k x y - (rfl | ⟨-, h⟩)
        · simp
        · by_cases hxy : x = y
          · simp [hxy]
          · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), F.col_symm k _ _ h]
      err := by
        rintro k _ _ - (rfl | ⟨⟨⟨u, hu, rfl⟩, w, hw, rfl⟩, h'⟩) hne hx hy
        · exact (hne rfl).elim
        rw [hg hu, hg hw] at h' ⊢
        rw [ite_eq_right hne]
        refine F.err k u w h' (fun e => hne (congrArg h e)) ?_ ?_
        · rintro n rfl
          exact hx n (harr n u hu hw fun e => hne (congrArg h e.symm))
        · rintro n rfl
          exact hy n (harr n w hw hu fun e => hne (congrArg h e))
      err_arrow := by
        rintro k n x - (e | ⟨⟨⟨u, hu, rfl⟩, w, hw, hn⟩, h'⟩) hne
        · exact (hne e.symm).elim
        rw [← hn] at h' hne ⊢
        rw [hg hu, hg hw] at h' ⊢
        rw [ite_eq_right hne.symm]
        exact (norm_err_le_of_arrow hac hidx harr hu hw h' hn.symm hne k).1
      pair := by
        rintro n k m l x - - (e | ⟨⟨⟨u, hu, rfl⟩, w, hw, hn⟩, h₁⟩)
          (e' | ⟨⟨-, w', hw', hm⟩, h₂⟩) hne hne'
        · exact (hne e.symm).elim
        · exact (hne e.symm).elim
        · exact (hne' e'.symm).elim
        refine ⟨.inr ⟨⟨w, hw, hn⟩, w', hw', hm⟩, ?_⟩
        rw [← hn] at h₁ hne ⊢
        rw [← hm] at h₂ hne' ⊢
        rw [hg hu, hg hw] at h₁
        rw [hg hu, hg hw'] at h₂
        rw [hg hu, hg hw, hg hw', ite_eq_right hne.symm, ite_eq_right hne'.symm]
        obtain ⟨h₃, h₄⟩ := norm_err_le_of_arrow hac hidx harr hu hw h₁ hn.symm hne k
        obtain ⟨h₃', h₄'⟩ := norm_err_le_of_arrow hac hidx harr hu hw' h₂ hm.symm hne' l
        have hcol : (if h w = h w' then 0 else F.col (mesh n k m l) w w') =
            F.col (mesh n k m l) w w' := by
          split_ifs with e
          · rw [hinj hw hw' e, F.col_self]
          · rfl
        rw [hcol]
        have key (h : ‖F.pos w - F.pos u - R.val k (F.col k u w)‖ ≤ rad k ∨
            ‖F.pos w' - F.pos u - R.val l (F.col l u w')‖ ≤ rad l) := by
          refine norm_star_le (c'' := R.val (mesh n k m l) (F.col (mesh n k m l) w w'))
            h₃ h₃' ?_ h
          rw [sub_sub_sub_cancel_right]
          exact F.err_three _ (F.comp_equiv.trans (F.comp_equiv.symm h₁) h₂)
        rcases h₄ with e | h₄
        · rcases h₄' with e' | h₄'
          · have := F.pair n k m l u
            rw [e, e'] at this
            exact this h₁ h₂ (fun e => hne (congrArg h e)) fun e => hne' (congrArg h e)
          · exact key (.inr (h₄' l))
        · exact key (.inl (h₄ k)) }
  have hS {u : N} (hu : u ∈ X) : S (h u) := ⟨u, hu, rfl⟩
  refine ⟨D.toFrame, rfl, fun u hu w hw => ⟨⟨?_, fun h' => .inr ⟨⟨hS hu, hS hw⟩, ?_⟩⟩, fun k => ?_⟩⟩
  · rintro (e | ⟨-, h'⟩)
    · rw [hinj hu hw e]
      exact F.comp_equiv.refl w
    · rwa [hg hu, hg hw] at h'
  · rwa [hg hu, hg hw]
  · refine (D.toFrame_col (.inr ⟨hS hu, hS hw⟩)).trans ?_
    change (if h u = h w then 0 else F.col k (g (h u)) (g (h w))) = _
    rw [hg hu, hg hw]
    split_ifs with e
    · rw [hinj hu hw e, F.col_self]
    · rfl

end Transport

/-! ### Copies of finite parts of a family -/

section Copies

variable {N M : Type*} {F : Family R N} {E : Family R M} {J : Finset ℕ} {K K' : ℕ} {H H' : ℝ}
  {X : Finset N} {h : N → M}

/-- The map `h` *copies* the finite part `X` of the family `F` into the family `E`: for every
parameter `p ∈ X` it copies `X` from the chart of `p` into the chart of `h p`. The numbers `K` and
`H` and the finite set `J` say how good the copy is (`Rounded.Rounding.Frame.Copies`). -/
def Family.Copies (F : Family R N) (E : Family R M) (J : Finset ℕ) (K : ℕ) (H : ℝ) (X : Finset N)
    (h : N → M) : Prop :=
  ∀ p ∈ X, (F.chart p).Copies (E.chart (h p)) J K H X h

theorem Family.Copies.injOn (hc : F.Copies E J K H X h) : Set.InjOn h X :=
  fun x hx _ hy e => (hc x hx).injOn hx hy e

theorem Family.Copies.mv (hc : F.Copies E J K H X h) {n : ℕ} (hn : n ∈ J) {u : N} (hu : u ∈ X)
    (hu' : F.mv n u ∈ X) : E.mv n (h u) = h (F.mv n u) := by
  have := (hc u hu).mv n hn u hu
  rw [F.chart_mv, E.chart_mv] at this
  exact this hu'

/-- A copy is also a copy of the same part for a lower precision. -/
theorem Family.Copies.mono (hK : K ≤ K') (hH : H ≤ H') (hc : F.Copies E J K' H' X h) :
    F.Copies E J K H X h :=
  fun p hp => (hc p hp).mono subset_rfl hK hH subset_rfl

end Copies

/-! ### The extension by new elements -/

section Extend

/-- **A copy of one more element.** Let `X` be a finite part of the family `F`, and let `v` be
another element to which no arrow leads from `X`. Every sufficiently good copy of `X` in a family
`E` can be extended to a copy of `insert v X` in an extension of `E` by one element.

The new element needs a place in the charts of all old elements, and it needs a chart of its own.
The new arrows are the same in all charts, and so they are chosen first. -/
theorem Family.extend_one {N : Type} [DecidableEq N] (hR : ¬R.conn) (F : Family R N) {X : Finset N}
    {v : N} (hvX : v ∉ X) (hv : ∀ u ∈ X, ∀ n, F.mv n u ≠ v) {J : Finset ℕ}
    (hJ : ∀ n, ∀ u ∈ insert v X, F.mv n u ∈ insert v X → F.mv n u ≠ u → n ∈ J) (K : ℕ) (H : ℝ) :
    ∃ (K' : ℕ) (H' : ℝ), ∀ {M : Type w} (E : Family R M) (h : N → M), F.Copies E J K' H' X h →
      ∃ E' : Family R (Option M), E.Embeds E' some ∧
        F.Copies E' J K H (insert v X) (optionMap h v) := by
  classical
  obtain ⟨ν, hν⟩ := exists_indexing F.index_inj X hvX J
  refine ⟨X.sup ν + K + 3, H + ∑ p ∈ X, ∑ z ∈ X, ‖R.val 0 ((F.chart p).col 0 v z)‖ + 1,
    fun {M} E h hc => ?_⟩
  -- the charts of the old elements
  have hold (q : M) : ∃ D : R.Frame (Option M), D.mv = optionMove E.mv X h ν ∧
      (E.chart q).Embeds D some ∧
      ∀ p ∈ X, h p = q → (F.chart p).Copies D J K H (insert v X) (optionMap h v) := by
    by_cases hq : ∃ p ∈ X, h p = q
    · obtain ⟨p, hp, rfl⟩ := hq
      have hH : ∑ z ∈ X, ‖R.val 0 ((F.chart p).col 0 v z)‖ ≤
          ∑ p ∈ X, ∑ z ∈ X, ‖R.val 0 ((F.chart p).col 0 v z)‖ :=
        Finset.single_le_sum (f := fun p => ∑ z ∈ X, ‖R.val 0 ((F.chart p).col 0 v z)‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hp
      obtain ⟨D, hD, hD', hD''⟩ := (F.chart p).extend_one (E.chart (h p)) hvX
        (by rwa [F.chart_mv]) (J := J) (ν := ν) (by rwa [F.chart_mv]) K (H := H)
        ((hc p hp).mono subset_rfl le_rfl (by linarith) subset_rfl)
      refine ⟨D, by rw [hD, E.chart_mv], hD', fun p' hp' e => ?_⟩
      obtain rfl := hc.injOn hp' hp e
      exact hD''
    · obtain ⟨D, hD, hD', -⟩ := (E.chart q).exists_addPoint (newArrow X h ν)
        (fun n m b hn hm => by
          obtain ⟨z, hz, rfl, rfl⟩ := (newArrow_eq_some_iff hν.injOn).1 hn
          obtain ⟨z', hz', rfl, e⟩ := (newArrow_eq_some_iff hν.injOn).1 hm
          rw [hc.injOn hz' hz e])
        (fun _ => False) (fun _ _ h => h.elim) (fun h => (hR h).elim) 0 (fun _ _ => False)
        (fun _ _ => 0) (fun _ _ h => h.elim) (fun _ _ _ h => h.elim) fun _ _ _ _ _ _ h => h.elim
      exact ⟨D, by rw [hD, E.chart_mv, optionMove], hD', fun p hp e => (hq ⟨p, hp, e⟩).elim⟩
  choose D hD hD' hD'' using hold
  -- the new map is injective and respects the arrows with an index in `J`
  have hmem {u : N} (hu : u ∈ insert v X) : u = v ∨ u ≠ v ∧ u ∈ X := by
    rcases Finset.mem_insert.1 hu with rfl | hu
    exacts [.inl rfl, .inr ⟨fun e => hvX (e ▸ hu), hu⟩]
  have hinj : Set.InjOn (optionMap h v) (insert v X : Finset N) := by
    intro u hu w hw e
    rcases hmem hu with rfl | ⟨huv, huX⟩ <;> rcases hmem hw with rfl | ⟨hwv, hwX⟩
    · rfl
    · rw [optionMap_self, optionMap_of_ne h hwv] at e
      cases e
    · rw [optionMap_self, optionMap_of_ne h huv] at e
      cases e
    · rw [optionMap_of_ne h huv, optionMap_of_ne h hwv] at e
      exact hc.injOn huX hwX (Option.some.inj e)
  have hmv : ∀ n ∈ J, ∀ u ∈ insert v X, F.mv n u ∈ insert v X →
      optionMove E.mv X h ν n (optionMap h v u) = optionMap h v (F.mv n u) := by
    intro n hn u hu hu'
    rcases X.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · obtain rfl : u = v := by simpa using hu
      have e : F.mv n u = u := by simpa using hu'
      rw [e, optionMap_self, optionMove, addMove_none]
      exact newArrow_eq_none fun z hz => absurd hz (Finset.notMem_empty z)
    · have := (hD'' (h p) p hp rfl).mv n hn u hu
      rw [F.chart_mv, hD] at this
      exact this hu'
  -- the chart of the new element
  obtain ⟨D₀, hD₀, hcopy⟩ := exists_transport (F.chart v) hR hinj
    (mv := optionMove E.mv X h ν) (hD (h v) ▸ (D (h v)).acyclic) (hD (h v) ▸ (D (h v)).index_inj)
    (by
      rw [F.chart_mv]
      exact fun n u hu hu' hne => hmv n (hJ n u hu hu' hne) u hu hu')
  let E' : Family R (Option M) :=
    { mv := optionMove E.mv X h ν
      chart := fun q => q.elim D₀ D
      chart_mv := by
        rintro (_ | q)
        exacts [hD₀, hD q] }
  refine ⟨E', .of_chart fun q => hD' q, fun p hp => ?_⟩
  rcases hmem hp with rfl | ⟨hpv, hpX⟩
  · rw [optionMap_self]
    refine ⟨hinj, ?_, fun u hu w hw huw => ?_, fun u hu w hw huw huw' => ?_⟩
    · rw [F.chart_mv, E'.chart_mv]
      exact hmv
    · exact ⟨(hcopy u hu w hw).1.2 huw, fun k _ => (hcopy u hu w hw).2 k⟩
    · exact (huw ((hcopy u hu w hw).1.1 huw')).elim
  · rw [optionMap_of_ne h hpv]
    exact hD'' (h p) p hpX rfl

/-- **A copy of finitely many more elements.** Let `X ⊆ Y` be finite parts of a family `F` such that
every arrow from `X` into `Y` ends in `X`. Every sufficiently good copy of `X` in a family `E` can
be extended to a copy of `Y` in an extension of `E`. How good the copy of `X` must be depends only
on `F`, `X`, `Y` and on the quality that is wanted for the copy of `Y`. -/
theorem Family.exists_extend {N : Type} (hR : ¬R.conn) (F : Family R N) (X Y : Finset N)
    (hXY : X ⊆ Y) (hX : ∀ u ∈ X, ∀ n, F.mv n u ∈ Y → F.mv n u ∈ X) {J : Finset ℕ}
    (hJ : ∀ n, ∀ u ∈ Y, F.mv n u ∈ Y → F.mv n u ≠ u → n ∈ J) (K : ℕ) (H : ℝ) :
    ∃ (K' : ℕ) (H' : ℝ), ∀ {M : Type w} (E : Family R M) (h : N → M), F.Copies E J K' H' X h →
      ∃ (M' : Type w) (E' : Family R M') (i : M → M') (h' : N → M'), E.Embeds E' i ∧
        (∀ u ∈ X, h' u = i (h u)) ∧ F.Copies E' J K H Y h' := by
  classical
  induction hn : (Y \ X).card generalizing X with
  | zero =>
    obtain rfl : X = Y :=
      hXY.antisymm (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn))
    exact ⟨K, H, fun E h hc => ⟨_, E, id, h, .refl E, fun _ _ => rfl, hc⟩⟩
  | succ n ih =>
    -- an element outside of `X` all of whose arrows into `Y` end in `X`
    obtain ⟨v, hv, hsink⟩ := F.acyclic.exists_sink (V := Y \ X) (Finset.card_pos.1 (by omega))
    obtain ⟨hvY, hvX⟩ := Finset.mem_sdiff.1 hv
    have hvXY : insert v X ⊆ Y := Finset.insert_subset hvY hXY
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
    obtain ⟨K₁, H₁, h₁⟩ := ih (insert v X) hvXY hins hcard
    obtain ⟨K₂, H₂, h₂⟩ := F.extend_one hR hvX hv'
      (fun n u hu hu' => hJ n u (hvXY hu) (hvXY hu')) K₁ H₁
    refine ⟨K₂, H₂, fun E h hc => ?_⟩
    obtain ⟨E₁, hemb, hc₁⟩ := h₂ E h hc
    obtain ⟨M', E', i, h', hi, hh, hc'⟩ := h₁ E₁ _ hc₁
    refine ⟨M', E', i ∘ some, h', hi.trans hemb, fun u hu => ?_, hc'⟩
    have huv : u ≠ v := fun e => hvX (e ▸ hu)
    rw [hh u (Finset.mem_insert_of_mem hu), optionMap_of_ne h huv, Function.comp_apply]

end Extend

end P0059
