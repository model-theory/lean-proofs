module

public import Formalized.Common.Rounded.OnePoint
public import Formalized.P0059.Theory

/-!
# One new point in a family of frames

Let `F` be a family of frames on `N`. We add one new point `none` that is not moved by any function.
In the chart of the new point all points are isolated. In the charts of the old points the new point
is isolated, with one exception: in the chart of one point `p` it may lie in any component and at
any position.

* `P0059.discreteFrame`: the frame in which every point is a component.
* `P0059.Family.withPoint`: the family with the new point. It is given by a frame `D` that extends
  the chart of `p` by one point (`Rounded.Rounding.Frame.IsOnePoint`).
* `P0059.Family.Realize`: truth of a formula in a family of frames.
* `P0059.Family.IsFree`, `P0059.Family.IsFree.sameDiagram`: a point that is isolated from a tuple
  `v`. The type of `v` determines the type of `v` together with such a point.
-/

@[expose] public noncomputable section

universe w w'

namespace P0059

open Rounded Rounding FirstOrder Language

variable {N M M' : Type*}

/-- The frame in which every point forms a component. -/
def discreteFrame (mv : ℕ → N → N) (h : Acyclic mv)
    (h' : ∀ n m x, mv n x = mv m x → mv n x ≠ x → n = m) : line.Frame N where
  mv := mv
  comp := Eq
  pos _ := 0
  col _ _ _ := 0
  comp_equiv := eq_equivalence
  comp_of_conn := False.elim
  acyclic := h
  index_inj := h'
  col_self _ _ := rfl
  col_symm _ _ _ _ := neg_zero.symm
  err _ _ _ h hne := (hne h).elim
  err_arrow _ _ _ h hne := (hne h.symm).elim
  pair _ _ _ _ _ h _ hne := (hne h.symm).elim

namespace Family

/-! ### Truth in a family of frames -/

section Realize

variable {α : Type*}

/-- The formula `φ` is true for the tuple `v` in the structure that belongs to the family `F`. -/
def Realize (F : Family line M) (φ : (lang line).Formula α) (v : α → M) : Prop :=
  letI := F.toStructure
  φ.Realize v

/-- If `M` is a structure to which the family `F` belongs, then truth in `F` is truth in `M`. -/
theorem Fits.familyRealize_iff [s : (lang line).Structure M] {F : Family line M} (hF : F.Fits)
    (φ : (lang line).Formula α) (v : α → M) : F.Realize φ v ↔ φ.Realize v := by
  have : F.toStructure = s := by
    refine Structure.ext (funext fun n => funext fun f => ?_) (funext fun n => funext fun r => ?_)
    · cases f with
      | move n => exact funext fun x => (hF.funMap_move n x).symm
    · cases r with
      | colour k g => exact funext fun x => propext (hF.relMap_colour k g x).symm
  subst this
  rfl

/-- Embeddings preserve the truth of formulas without quantifiers. -/
theorem Embeds.realize_iff {E : Family line M} {E' : Family line M'} {i : M → M'}
    (h : E.Embeds E' i) {φ : (lang line).Formula α} (hφ : φ.IsQF) (v : α → M) :
    E'.Realize φ (i ∘ v) ↔ E.Realize φ v := by
  let _ := E.toStructure
  let _ := E'.toStructure
  have := hφ.realize_embedding (h.toEmbedding E.fits_toStructure E'.fits_toStructure) (v := v)
    (xs := default)
  rwa [h.coe_toEmbedding, Subsingleton.elim (i ∘ default : Fin 0 → M') default] at this

/-- The truth of a formula without quantifiers depends only on a view. -/
theorem exists_forall_realize_iff {φ : (lang line).Formula α} (hφ : φ.IsQF) :
    ∃ (Θ : Finset (List ℕ × α)) (K : ℕ) (H : ℝ), ∀ {M : Type w} {M' : Type w'} (F : Family line M)
      (F' : Family line M') (v : α → M) (v' : α → M'), F.SameView F' Θ K H v v' →
        (F.Realize φ v ↔ F'.Realize φ v') := by
  obtain ⟨Θ, K, H, h⟩ := exists_view_of_isQF.{w, w'} hφ
  refine ⟨Θ, K, H, fun {M M'} F F' v v' hv => ?_⟩
  let _ := F.toStructure
  let _ := F'.toStructure
  exact h F F' F.fits_toStructure F'.fits_toStructure v v' hv

end Realize

/-! ### Points that are isolated from a tuple -/

section Free

variable {β ι : Type*} {E : Family line M} {E' : Family line M'} {t : M} {t' : M'} {v : β → M}
  {v' : β → M'}

/-- The point `t` is *free* from the tuple `v`: no function moves it, it is isolated from the points
that are obtained from `v` in the charts of these points, and in the chart of `t` all these points
and `t` lie in different components. -/
structure IsFree (E : Family line M) (t : M) (v : β → M) : Prop where
  mv : ∀ n, E.mv n t = t
  out : ∀ r q, ¬(E.chart (E.at v r)).comp t (E.at v q)
  own : ∀ p q, (E.chart t).comp (E.at v p) (E.at v q) → E.at v p = E.at v q
  own' : ∀ q, ¬(E.chart t).comp t (E.at v q)

theorem IsFree.ne (h : E.IsFree t v) (q : List ℕ × β) : t ≠ E.at v q := fun e =>
  h.own' q (e ▸ (E.chart t).comp_equiv.refl _)

theorem IsFree.comp_right {γ : Type*} (h : E.IsFree t v) (f : γ → β) : E.IsFree t (v ∘ f) where
  mv := h.mv
  out r q := by
    rw [at_comp, at_comp]
    exact h.out _ _
  own p q hpq := by
    rw [at_comp, at_comp] at hpq ⊢
    exact h.own _ _ hpq
  own' q := by
    rw [at_comp]
    exact h.own' _

theorem IsFree.embeds {i : M → M'} (h : E.IsFree t v) (hi : E.Embeds E' i) :
    E'.IsFree (i t) (i ∘ v) where
  mv n := by rw [← hi.mv, h.mv]
  out r q := by
    rw [hi.at_comp, hi.at_comp, (hi.chart _).comp]
    exact h.out r q
  own p q hpq := by
    rw [hi.at_comp, hi.at_comp, (hi.chart _).comp] at hpq
    rw [hi.at_comp, hi.at_comp, h.own p q hpq]
  own' q := by
    rw [hi.at_comp, (hi.chart _).comp]
    exact h.own' q

/-- **The type of a free point.** If `t` is free from `v` and `t'` is free from `v'`, and if `v` and
`v'` have the same diagram, then so have `t, v` and `t', v'`. -/
theorem IsFree.sameDiagram (h : E.IsFree t v) (h' : E'.IsFree t' v') (hv : E.SameDiagram E' v v') :
    E.SameDiagram E' (Sum.elim (fun _ : ι => t) v) (Sum.elim (fun _ => t') v') := by
  have ht (u : List ℕ) (i : ι) : E.at (Sum.elim (fun _ : ι => t) v) (u, .inl i) = t :=
    run_eq_self h.mv u
  have ht' (u : List ℕ) (i : ι) : E'.at (Sum.elim (fun _ : ι => t') v') (u, .inl i) = t' :=
    run_eq_self h'.mv u
  have hs (F : line.Frame M) {x y : M} : F.comp x y ↔ F.comp y x :=
    ⟨F.comp_equiv.symm, F.comp_equiv.symm⟩
  have hs' (F : line.Frame M') {x y : M'} : F.comp x y ↔ F.comp y x :=
    ⟨F.comp_equiv.symm, F.comp_equiv.symm⟩
  refine .of_forall ?_ ?_ ?_
  · rintro ⟨u, i | y⟩ ⟨u', i' | y'⟩
    · simp only [ht, ht']
    · simp only [ht, ht', at_sumElim_inr]
      exact iff_of_false (h.ne _) (h'.ne _)
    · simp only [ht, ht', at_sumElim_inr]
      exact iff_of_false (h.ne _).symm (h'.ne _).symm
    · simp only [at_sumElim_inr]
      exact hv.eq_iff _ _
  · rintro ⟨w, j | z⟩ ⟨u, i | y⟩ ⟨u', i' | y'⟩ <;> simp only [ht, ht', at_sumElim_inr]
    · exact iff_of_true ((E.chart t).comp_equiv.refl _) ((E'.chart t').comp_equiv.refl _)
    · exact iff_of_false (h.own' _) (h'.own' _)
    · rw [hs, hs']
      exact iff_of_false (h.own' _) (h'.own' _)
    · refine ⟨fun hc => ?_, fun hc => ?_⟩
      · rw [(hv.eq_iff _ _).1 (h.own _ _ hc)]
        exact (E'.chart t').comp_equiv.refl _
      · rw [(hv.eq_iff _ _).2 (h'.own _ _ hc)]
        exact (E.chart t).comp_equiv.refl _
    · exact iff_of_true ((E.chart _).comp_equiv.refl _) ((E'.chart _).comp_equiv.refl _)
    · exact iff_of_false (h.out _ _) (h'.out _ _)
    · rw [hs, hs']
      exact iff_of_false (h.out _ _) (h'.out _ _)
    · exact hv.comp_iff _ _ _
  · rintro ⟨w, j | z⟩ ⟨u, i | y⟩ ⟨u', i' | y'⟩ <;> simp only [ht, ht', at_sumElim_inr] <;>
      intro hc k
    · rw [(E.chart t).col_self, (E'.chart t').col_self]
    · exact (h.own' _ hc).elim
    · exact (h.own' _ ((hs _).1 hc)).elim
    · have e := h.own _ _ hc
      rw [(hv.eq_iff _ _).1 e, e, (E.chart t).col_self, (E'.chart t').col_self]
    · rw [(E.chart _).col_self, (E'.chart _).col_self]
    · exact (h.out _ _ hc).elim
    · exact (h.out _ _ ((hs _).1 hc)).elim
    · exact hv.col_eq hc k

end Free

/-! ### The family with a new point -/

section WithPoint

variable (F : Family line N)

/-- The functions on the set with the new point. -/
def pointMove (n : ℕ) : Option N → Option N := Option.map (F.mv n)

theorem pointMove_eq {r : N} {Q : N → Prop} {q : ℝ} {D : line.Frame (Option N)}
    (h : (F.chart r).IsOnePoint Q q D) : D.mv = F.pointMove := by
  funext n x
  rcases x with _ | x
  · exact h.mv_none n
  · rw [← h.embeds.mv, F.chart_mv]
    rfl

/-- There is a frame in which the new point is isolated. -/
theorem exists_isoFrame (r : N) :
    ∃ D : line.Frame (Option N), (F.chart r).IsOnePoint (fun _ => False) 0 D :=
  let ⟨D, hD, _⟩ := (F.chart r).exists_isOnePoint (Q := fun _ => False) (fun _ _ h => h.elim)
    (fun h => h.elim) 0 (fun _ _ => False) (fun _ _ => 0) fun _ _ h => h.elim
  ⟨D, hD⟩

/-- The chart of `r` with an isolated new point. -/
def isoFrame (r : N) : line.Frame (Option N) := (F.exists_isoFrame r).choose

theorem isOnePoint_isoFrame (r : N) :
    (F.chart r).IsOnePoint (fun _ => False) 0 (F.isoFrame r) := (F.exists_isoFrame r).choose_spec

open Classical in
/-- **The family with a new point.** The frame `D` is the chart of `p`. In the charts of the other
old points the new point is isolated, and in its own chart every point forms a component. -/
def withPoint (p : N) (D : line.Frame (Option N)) (hD : D.mv = F.pointMove) :
    Family line (Option N) where
  mv := F.pointMove
  chart o := o.elim (discreteFrame F.pointMove (F.acyclic.option fun _ _ => rfl) (by
    rintro n m (_ | x) h hne
    · exact (hne rfl).elim
    · exact F.index_inj n m x (Option.some.inj h) fun e => hne (congrArg some e)))
    (Function.update F.isoFrame p D)
  chart_mv o := by
    rcases o with _ | r
    · rfl
    · by_cases hr : r = p
      · subst hr
        rw [Option.elim_some, Function.update_self, hD]
      · rw [Option.elim_some, Function.update_of_ne hr]
        exact F.pointMove_eq (F.isOnePoint_isoFrame r)

variable {F} {p : N} {Q : N → Prop} {q : ℝ} {D : line.Frame (Option N)}

open Classical in
theorem withPoint_chart_self (hD : D.mv = F.pointMove) :
    (F.withPoint p D hD).chart (some p) = D :=
  Function.update_self (β := fun _ => line.Frame (Option N)) p D F.isoFrame

open Classical in
theorem withPoint_chart_of_ne (hD : D.mv = F.pointMove) {r : N} (hr : r ≠ p) :
    (F.withPoint p D hD).chart (some r) = F.isoFrame r :=
  Function.update_of_ne (β := fun _ => line.Frame (Option N)) hr D F.isoFrame

theorem withPoint_mv_none (hD : D.mv = F.pointMove) (n : ℕ) :
    (F.withPoint p D hD).mv n none = none := rfl

theorem withPoint_chart_none (hD : D.mv = F.pointMove) {x y : Option N} :
    ((F.withPoint p D hD).chart none).comp x y ↔ x = y := Iff.rfl

theorem withPoint_embeds (h : (F.chart p).IsOnePoint Q q D) :
    F.Embeds (F.withPoint p D (F.pointMove_eq h)) some := .of_chart fun r => by
  by_cases hr : r = p
  · subst hr
    rw [withPoint_chart_self]
    exact h.embeds
  · rw [withPoint_chart_of_ne _ hr]
    exact (F.isOnePoint_isoFrame r).embeds

theorem withPoint_comp_of_ne (hD : D.mv = F.pointMove) {r : N} (hr : r ≠ p) (x : N) :
    ¬((F.withPoint p D hD).chart (some r)).comp none (some x) := by
  rw [withPoint_chart_of_ne _ hr]
  exact ((F.isOnePoint_isoFrame r).comp_none x).1

/-- If the new point is also isolated in the chart of `p`, then it is free from all tuples of old
points. -/
theorem withPoint_isFree (h : (F.chart p).IsOnePoint (fun _ => False) q D) {β : Type*}
    (v : β → N) : (F.withPoint p D (F.pointMove_eq h)).IsFree none (some ∘ v) where
  mv := withPoint_mv_none _
  out r x := by
    rw [(withPoint_embeds h).at_comp, (withPoint_embeds h).at_comp]
    by_cases hr : F.at v r = p
    · rw [hr, withPoint_chart_self]
      exact (h.comp_none _).1
    · exact withPoint_comp_of_ne _ hr _
  own _ _ := id
  own' x e := by
    rw [(withPoint_embeds h).at_comp] at e
    exact Option.some_ne_none _ (withPoint_chart_none _ |>.1 e).symm

end WithPoint

end Family

end P0059
