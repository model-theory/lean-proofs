module

public import Formalized.Common.Rounded.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Data.Fintype.Card

/-!
# Frames: rounded positions, components and arrows

Let `R` be a rounding: a group of positions with colours for every precision (see
`Formalized.Common.Rounded.Basic`). A *frame* on a set `X` consists of

* functions `mv n : X → X` for `n : ℕ`; there is an arrow of index `n` from `x` to `mv n x` if
  `mv n x ≠ x`;
* an equivalence relation on `X`; its classes are the components;
* positions of the points, which have a meaning only inside one component;
* a colour of every precision for every pair of points of one component: the rounded difference of
  the two positions. The error is a little larger if the two points are joined by an arrow.

The structures of the theories of rounded distances are frames, written in a first-order language.
Of this language only the symbols for the functions `mv n` are defined here (`Rounded.MoveFunc`).

* `Rounded.run`, `Rounded.Acyclic`: words of arrows, and functions without directed cycles of
  arrows. `Rounded.Acyclic.exists_sink`: a finite set contains a point from which no arrow leads to
  another point of the set.
* `Rounded.Rounding.Frame`: the definition of a frame.
* `Rounded.Rounding.PreFrame.toFrame`: if some of the colours are given, and if they satisfy the
  conditions, then they can be completed to a frame. All constructions of frames (new points,
  gluing) use this.
* `Rounded.Rounding.Frame.Embeds`, `Rounded.Rounding.Frame.comap`: embeddings and restrictions.
* `Rounded.Rounding.Frame.tendsto_val_col`, `Rounded.Rounding.Frame.pos_eq_iff`: the colours
  determine the differences of the positions.
* `Rounded.Rounding.trivialFrame`: there is a frame on every set.
-/

@[expose] public noncomputable section

namespace Rounded

open Filter Topology

/-! ### The symbols for the functions -/

/-- The function symbols: a unary symbol for every index `n`. -/
inductive MoveFunc : ℕ → Type
  | move (n : ℕ) : MoveFunc 1

/-! ### Words of arrows -/

section Words

variable {X Y : Type*} {mv : ℕ → X → X} {mv' : ℕ → Y → Y}

/-- Apply `mv n` for the letters `n` of the word, from the left to the right. -/
def run (mv : ℕ → X → X) : List ℕ → X → X
  | [], x => x
  | n :: w, x => run mv w (mv n x)

@[simp] theorem run_nil (x : X) : run mv [] x = x := rfl

@[simp] theorem run_cons (n : ℕ) (w : List ℕ) (x : X) : run mv (n :: w) x = run mv w (mv n x) := rfl

/-- We say that there is an arrow of index `n` from `x` to `mv n x` if `mv n x ≠ x`. The functions
`mv n` are *acyclic* if there is no directed cycle of arrows. -/
def Acyclic (mv : ℕ → X → X) : Prop :=
  ∀ (n : ℕ) (w : List ℕ) (x : X), run mv (n :: w) x = x → mv n x = x

theorem run_append (w w' : List ℕ) (x : X) : run mv (w ++ w') x = run mv w' (run mv w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons n w ih => exact ih _

/-- A map that commutes with the functions commutes with words. -/
theorem run_comm {π : X → Y} (h : ∀ n x, π (mv n x) = mv' n (π x)) (w : List ℕ) (x : X) :
    π (run mv w x) = run mv' w (π x) := by
  induction w generalizing x with
  | nil => rfl
  | cons n w ih => rw [run_cons, run_cons, ih, h]

/-- If a word leads from `x` to `x`, then so does each of its initial segments. -/
theorem Acyclic.run_eq_self (h : Acyclic mv) {w w' : List ℕ} {x : X}
    (hx : run mv (w ++ w') x = x) : run mv w x = x := by
  induction w with
  | nil => rfl
  | cons n w ih =>
    have h₁ : mv n x = x := h n (w ++ w') x hx
    rw [List.cons_append, run_cons, h₁] at hx
    rw [run_cons, h₁, ih hx]

/-- Functions are acyclic if they can be mapped to acyclic functions such that no arrow is mapped to
a point. -/
theorem Acyclic.of_map (h : Acyclic mv') (π : X → Y) (hπ : ∀ n x, π (mv n x) = mv' n (π x))
    (hfix : ∀ n x, mv' n (π x) = π x → mv n x = x) : Acyclic mv := fun n w x hx =>
  hfix n x (h n w _ (by rw [← run_comm hπ, hx]))

/-- If a new point `none` is added to `X` and no arrow leads from `X` to it, then the functions stay
acyclic. -/
theorem Acyclic.option (h : Acyclic mv) {mvo : ℕ → Option X → Option X}
    (hs : ∀ n x, mvo n (some x) = some (mv n x)) : Acyclic mvo := by
  have hr (w : List ℕ) (x : X) : run mvo w (some x) = some (run mv w x) :=
    (run_comm (fun n x => (hs n x).symm) w x).symm
  intro n w x hx
  cases x with
  | some x => rw [hs, h n w x (Option.some.inj ((hr _ _).symm.trans hx))]
  | none =>
    cases hb : mvo n none with
    | none => rfl
    | some b =>
      rw [run_cons, hb, hr] at hx
      cases hx

/-- A nonempty finite set `V` has an element from which no arrow leads to another element
of `V`. -/
theorem Acyclic.exists_sink (h : Acyclic mv) {V : Finset X} (hV : V.Nonempty) :
    ∃ v ∈ V, ∀ n, mv n v ∈ V → mv n v = v := by
  let r : V → V → Prop := fun y x => y ≠ x ∧ ∃ w, run mv w x = y
  have hi : Std.Irrefl r := ⟨fun x hx => hx.1 rfl⟩
  have ht : IsTrans V r := ⟨by
    rintro a b c ⟨hab, w, hw⟩ ⟨-, w', hw'⟩
    refine ⟨?_, w' ++ w, by rw [run_append, hw', hw]⟩
    rintro rfl
    refine hab (Subtype.ext ?_)
    rw [← hw']
    exact (h.run_eq_self (w' := w) (by rw [run_append, hw', hw])).symm⟩
  obtain ⟨v, -, hv⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
    ⟨⟨_, hV.choose_spec⟩, trivial⟩
  refine ⟨v, v.2, fun n hn => by_contra fun hne => ?_⟩
  exact hv ⟨mv n v, hn⟩ trivial ⟨fun e => hne (congrArg Subtype.val e), [n], rfl⟩

end Words

/-! ### Frames -/

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]

/-- A frame on a set `X`: functions `mv n`, an equivalence relation `comp` whose classes are called
the *components*, positions `pos x`, and colours `col k x y`. The position of a point is relative to
its component: the difference of the positions of two points and the colours of a pair have a
meaning only if the two points are in the same component.

There is an *arrow* of index `n` from `x` to `mv n x` if `mv n x ≠ x`. There is no directed cycle of
arrows, and there is at most one arrow from one point to another one. The colour of `(x, x)` is `0`,
and the colour of `(y, x)` is minus the colour of `(x, y)`. The colour of precision `k` of a pair is
the difference of the positions up to an error of at most `rad k`, or of at most `tol n k` if an
arrow of index `n` joins the two points. For two arrows with the same source, the colours of the two
arrows and a colour of the pair of their targets fit together (`pair`). Arrows may join points of
different components, but then they carry no condition on the colours. -/
structure Rounding.Frame (R : Rounding P G) (X : Type*) where
  /-- The functions. -/
  mv : ℕ → X → X
  /-- Two points are in the same component. -/
  comp : X → X → Prop
  /-- The position of a point. -/
  pos : X → P
  /-- The colour of precision `k` of a pair of points. -/
  col : ∀ k, X → X → G k
  comp_equiv : Equivalence comp
  comp_of_conn : R.conn → ∀ x y, comp x y
  /-- There is no directed cycle of arrows. -/
  acyclic : Acyclic mv
  /-- There is at most one arrow from `x` to `y`. -/
  index_inj : ∀ n m x, mv n x = mv m x → mv n x ≠ x → n = m
  col_self : ∀ k x, col k x x = 0
  col_symm : ∀ k x y, comp x y → col k y x = -col k x y
  /-- If two points are not joined by an arrow, then the error of their colour of precision `k` is
  at most `rad k`. -/
  err : ∀ k x y, comp x y → x ≠ y → (∀ n, mv n x ≠ y) → (∀ n, mv n y ≠ x) →
    ‖pos y - pos x - R.val k (col k x y)‖ ≤ rad k
  /-- If there is an arrow of index `n` from `x` to `y`, then the error of their colour of precision
  `k` is at most `tol n k`. -/
  err_arrow : ∀ k n x, comp x (mv n x) → mv n x ≠ x →
    ‖pos (mv n x) - pos x - R.val k (col k x (mv n x))‖ ≤ tol n k
  /-- The condition on two arrows with the same source. -/
  pair : ∀ n k m l x, comp x (mv n x) → comp x (mv m x) → mv n x ≠ x → mv m x ≠ x →
    ‖R.val k (col k x (mv n x)) + R.val (mesh n k m l) (col (mesh n k m l) (mv n x) (mv m x)) -
      R.val l (col l x (mv m x))‖ ≤ tol n k + tol m l - 2 * rad (mesh n k m l)

/-- A frame in which only some of the colours are given: `pre k x y` says that the colour of
precision `k` of the pair `(x, y)` is prescribed. The conditions on the colours are the same as for
a frame, but they are required only for the prescribed colours. -/
structure Rounding.PreFrame (R : Rounding P G) (X : Type*) where
  /-- The functions. -/
  mv : ℕ → X → X
  /-- Two points are in the same component. -/
  comp : X → X → Prop
  /-- The position of a point. -/
  pos : X → P
  /-- The colour of precision `k` of a pair of points, if it is prescribed. -/
  col : ∀ k, X → X → G k
  /-- The colour of precision `k` of the pair is prescribed. -/
  pre : ℕ → X → X → Prop
  comp_equiv : Equivalence comp
  comp_of_conn : R.conn → ∀ x y, comp x y
  acyclic : Acyclic mv
  index_inj : ∀ n m x, mv n x = mv m x → mv n x ≠ x → n = m
  pre_self : ∀ k x, pre k x x
  pre_symm : ∀ k x y, pre k x y → pre k y x
  col_self : ∀ k x, col k x x = 0
  col_symm : ∀ k x y, pre k x y → comp x y → col k y x = -col k x y
  err : ∀ k x y, pre k x y → comp x y → x ≠ y → (∀ n, mv n x ≠ y) → (∀ n, mv n y ≠ x) →
    ‖pos y - pos x - R.val k (col k x y)‖ ≤ rad k
  err_arrow : ∀ k n x, pre k x (mv n x) → comp x (mv n x) → mv n x ≠ x →
    ‖pos (mv n x) - pos x - R.val k (col k x (mv n x))‖ ≤ tol n k
  /-- If the colours of two arrows with the same source are prescribed, then so is the colour of
  their targets, with the precision that occurs in the condition on the three colours. -/
  pair : ∀ n k m l x, pre k x (mv n x) → pre l x (mv m x) → comp x (mv n x) → comp x (mv m x) →
    mv n x ≠ x → mv m x ≠ x → pre (mesh n k m l) (mv n x) (mv m x) ∧
      ‖R.val k (col k x (mv n x)) + R.val (mesh n k m l) (col (mesh n k m l) (mv n x) (mv m x)) -
        R.val l (col l x (mv m x))‖ ≤ tol n k + tol m l - 2 * rad (mesh n k m l)

variable {R : Rounding P G} {X Y : Type*}

/-- If the errors of the colours are as small as in a frame, then every error is at most
`3 / 2 * rad k`. This is stated for raw data, because it is used before a frame exists. -/
theorem norm_le_three_halves {mv : ℕ → X → X} {comp : X → X → Prop} {pos : X → P}
    {c : ∀ k, X → X → G k} (hcomp : ∀ {x y}, comp x y → comp y x) (h0 : ∀ k x, c k x x = 0)
    (hs : ∀ k x y, comp x y → c k y x = -c k x y)
    (h1 : ∀ k x y, comp x y → x ≠ y → (∀ n, mv n x ≠ y) → (∀ n, mv n y ≠ x) →
      ‖pos y - pos x - R.val k (c k x y)‖ ≤ rad k)
    (h2 : ∀ k n x, comp x (mv n x) → mv n x ≠ x →
      ‖pos (mv n x) - pos x - R.val k (c k x (mv n x))‖ ≤ tol n k)
    {k : ℕ} {x y : X} (h : comp x y) :
    ‖pos y - pos x - R.val k (c k x y)‖ ≤ 3 / 2 * rad k := by
  have hr := rad_pos k
  by_cases hxy : x = y
  · subst hxy
    rw [h0, map_zero, sub_self, sub_zero, norm_zero]
    positivity
  by_cases hx : ∃ n, mv n x = y
  · obtain ⟨n, rfl⟩ := hx
    exact (h2 k n x h (Ne.symm hxy)).trans (tol_le n k)
  by_cases hy : ∃ n, mv n y = x
  · obtain ⟨n, rfl⟩ := hy
    have := (h2 k n y (hcomp h) hxy).trans (tol_le n k)
    rw [hs k _ _ h, map_neg, ← norm_neg] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    abel
  · push Not at hx hy
    exact (h1 k x y h hxy hx hy).trans (by linarith)

namespace Rounding.Frame

/-- Every error in a frame is at most `3 / 2 * rad k`. -/
theorem err_three (F : R.Frame X) (k : ℕ) {x y : X} (h : F.comp x y) :
    ‖F.pos y - F.pos x - R.val k (F.col k x y)‖ ≤ 3 / 2 * rad k :=
  norm_le_three_halves F.comp_equiv.symm F.col_self F.col_symm F.err F.err_arrow h

end Rounding.Frame

/-! ### Completion of a frame -/

namespace Rounding.PreFrame

open Classical in
/-- Every prescription of colours can be completed to a frame: all other colours are rounded
differences of positions. -/
def toFrame (D : R.PreFrame X) : R.Frame X :=
  let c : ∀ k, X → X → G k := fun k x y =>
    if D.pre k x y then D.col k x y else (R.exists_round_sub D.pos).choose k x y
  have hc : ∀ {k x y}, D.pre k x y → c k x y = D.col k x y := fun h => ite_eq_left h
  have hc' : ∀ {k x y}, ¬D.pre k x y → ‖D.pos y - D.pos x - R.val k (c k x y)‖ ≤ rad k :=
    fun {k x y} h => by
      rw [show c k x y = (R.exists_round_sub D.pos).choose k x y from ite_eq_right h]
      exact (R.exists_round_sub D.pos).choose_spec.2 k x y
  have h0 : ∀ k x, c k x x = 0 := fun k x => (hc (D.pre_self k x)).trans (D.col_self k x)
  have hs : ∀ k x y, D.comp x y → c k y x = -c k x y := fun k x y h => by
    by_cases hp : D.pre k x y
    · rw [hc hp, hc (D.pre_symm k x y hp), D.col_symm k x y hp h]
    · have hp' : ¬D.pre k y x := fun h' => hp (D.pre_symm k y x h')
      rw [show c k x y = (R.exists_round_sub D.pos).choose k x y from ite_eq_right hp,
        show c k y x = (R.exists_round_sub D.pos).choose k y x from ite_eq_right hp']
      exact (R.exists_round_sub D.pos).choose_spec.1 k x y
  have h1 : ∀ k x y, D.comp x y → x ≠ y → (∀ n, D.mv n x ≠ y) → (∀ n, D.mv n y ≠ x) →
      ‖D.pos y - D.pos x - R.val k (c k x y)‖ ≤ rad k := fun k x y h hxy hx hy => by
    by_cases hp : D.pre k x y
    · rw [hc hp]
      exact D.err k x y hp h hxy hx hy
    · exact hc' hp
  have h2 : ∀ k n x, D.comp x (D.mv n x) → D.mv n x ≠ x →
      ‖D.pos (D.mv n x) - D.pos x - R.val k (c k x (D.mv n x))‖ ≤ tol n k := fun k n x h hx => by
    by_cases hp : D.pre k x (D.mv n x)
    · rw [hc hp]
      exact D.err_arrow k n x hp h hx
    · exact (hc' hp).trans (rad_le_tol n k)
  { mv := D.mv
    comp := D.comp
    pos := D.pos
    col := c
    comp_equiv := D.comp_equiv
    comp_of_conn := D.comp_of_conn
    acyclic := D.acyclic
    index_inj := D.index_inj
    col_self := h0
    col_symm := hs
    err := h1
    err_arrow := h2
    pair := fun n k m l x hn hm hn' hm' => by
      by_cases hp : D.pre k x (D.mv n x) ∧ D.pre l x (D.mv m x)
      · obtain ⟨h, h'⟩ := D.pair n k m l x hp.1 hp.2 hn hm hn' hm'
        rw [hc hp.1, hc hp.2, hc h]
        exact h'
      · refine norm_star_le (d := D.pos (D.mv n x) - D.pos x) (d' := D.pos (D.mv m x) - D.pos x)
          (h2 k n x hn hn') (h2 l m x hm hm') ?_ ?_
        · rw [sub_sub_sub_cancel_right]
          exact norm_le_three_halves D.comp_equiv.symm h0 hs h1 h2
            (D.comp_equiv.trans (D.comp_equiv.symm hn) hm)
        · rw [not_and_or] at hp
          exact hp.imp hc' hc' }

variable (D : R.PreFrame X)

@[simp] theorem toFrame_mv : D.toFrame.mv = D.mv := rfl

@[simp] theorem toFrame_comp : D.toFrame.comp = D.comp := rfl

@[simp] theorem toFrame_pos : D.toFrame.pos = D.pos := rfl

/-- The prescribed colours stay the same. -/
theorem toFrame_col {k : ℕ} {x y : X} (h : D.pre k x y) : D.toFrame.col k x y = D.col k x y :=
  ite_eq_left h

/-- The colours that are not prescribed have an error of at most `rad k`. -/
theorem norm_toFrame_col_le {k : ℕ} {x y : X} (h : ¬D.pre k x y) :
    ‖D.pos y - D.pos x - R.val k (D.toFrame.col k x y)‖ ≤ rad k := by
  rw [show D.toFrame.col k x y = (R.exists_round_sub D.pos).choose k x y from ite_eq_right h]
  exact (R.exists_round_sub D.pos).choose_spec.2 k x y

end Rounding.PreFrame

/-! ### Embeddings and restrictions -/

namespace Rounding.Frame

variable {Z : Type*}

/-- `i` embeds the frame `E` into the frame `E'`: it is injective and respects the functions, the
components and the colours. (The positions are respected up to a translation of every component, see
`Rounded.Rounding.Frame.Embeds.pos_sub`.) -/
structure Embeds (E : R.Frame X) (E' : R.Frame Y) (i : X → Y) : Prop where
  injective : Function.Injective i
  mv : ∀ n x, i (E.mv n x) = E'.mv n (i x)
  comp : ∀ x y, E'.comp (i x) (i y) ↔ E.comp x y
  col : ∀ k x y, E.comp x y → E'.col k (i x) (i y) = E.col k x y

theorem Embeds.refl (E : R.Frame X) : E.Embeds E id :=
  ⟨Function.injective_id, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩

theorem Embeds.trans {E : R.Frame X} {E' : R.Frame Y} {E'' : R.Frame Z} {i : X → Y} {j : Y → Z}
    (hj : E'.Embeds E'' j) (hi : E.Embeds E' i) : E.Embeds E'' (j ∘ i) where
  injective := hj.injective.comp hi.injective
  mv n x := by rw [Function.comp_apply, hi.mv, hj.mv, Function.comp_apply]
  comp x y := (hj.comp _ _).trans (hi.comp x y)
  col k x y h := (hj.col k _ _ ((hi.comp x y).2 h)).trans (hi.col k x y h)

/-- The colours determine the differences of the positions. -/
theorem pos_sub_eq {F : R.Frame X} {F' : R.Frame Y} {x y : X} {x' y' : Y} (h : F.comp x y)
    (h' : F'.comp x' y') (hc : ∀ k, F'.col k x' y' = F.col k x y) :
    F'.pos y' - F'.pos x' = F.pos y - F.pos x :=
  eq_of_forall_norm_sub_le (C := 3 / 2) (fun k => F'.err_three k h')
    fun k => by rw [hc k]; exact F.err_three k h

/-- An embedding respects the differences of positions. -/
theorem Embeds.pos_sub {E : R.Frame X} {E' : R.Frame Y} {i : X → Y} (h : E.Embeds E' i) {x y : X}
    (hxy : E.comp x y) : E'.pos (i y) - E'.pos (i x) = E.pos y - E.pos x :=
  pos_sub_eq hxy ((h.comp x y).2 hxy) fun k => h.col k x y hxy

/-- The restriction of a frame along an injective map that commutes with the functions. -/
def comap (F : R.Frame X) (f : Y → X) (hf : Function.Injective f) (mvY : ℕ → Y → Y)
    (h : ∀ n y, f (mvY n y) = F.mv n (f y)) : R.Frame Y where
  mv := mvY
  comp x y := F.comp (f x) (f y)
  pos y := F.pos (f y)
  col k x y := F.col k (f x) (f y)
  comp_equiv := F.comp_equiv.comap f
  comp_of_conn hc x y := F.comp_of_conn hc _ _
  acyclic := F.acyclic.of_map f h fun n x e => hf ((h n x).trans e)
  index_inj n m x e hx := F.index_inj n m (f x) (by rw [← h, ← h, e]) fun e' =>
    hx (hf ((h n x).trans e'))
  col_self k x := F.col_self k _
  col_symm k x y hxy := F.col_symm k _ _ hxy
  err k x y hxy hne hx hy := F.err k _ _ hxy (fun e => hne (hf e))
    (fun n e => hx n (hf ((h n x).trans e))) fun n e => hy n (hf ((h n y).trans e))
  err_arrow k n x hxy hx := by
    rw [h] at hxy ⊢
    exact F.err_arrow k n _ hxy fun e => hx (hf ((h n x).trans e))
  pair n k m l x hn hm hn' hm' := by
    rw [h] at hn hm ⊢
    rw [h]
    exact F.pair n k m l _ hn hm (fun e => hn' (hf ((h n x).trans e)))
      fun e => hm' (hf ((h m x).trans e))

theorem comap_embeds (F : R.Frame X) (f : Y → X) (hf : Function.Injective f) (mvY : ℕ → Y → Y)
    (h : ∀ n y, f (mvY n y) = F.mv n (f y)) : (F.comap f hf mvY h).Embeds F f :=
  ⟨hf, h, fun _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩

/-! ### Positions and colours -/

/-- The colours of a pair converge to the difference of the positions. -/
theorem tendsto_val_col (F : R.Frame X) {x y : X} (h : F.comp x y) :
    Tendsto (fun k => R.val k (F.col k x y)) atTop (𝓝 (F.pos y - F.pos x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    (by simpa using tendsto_rad.const_mul (3 / 2 : ℝ))
  rw [norm_sub_rev]
  exact F.err_three k h

/-- Two points of one component have the same position if and only if all their colours are `0`. -/
theorem pos_eq_iff (F : R.Frame X) {x y : X} (h : F.comp x y) :
    F.pos x = F.pos y ↔ ∀ k, F.col k x y = 0 := by
  refine ⟨fun e k => ?_, fun e => ?_⟩
  · by_contra hne
    have h₁ := R.two_rad_le k _ hne
    have h₂ := F.err_three k h
    rw [e, sub_self, zero_sub, norm_neg] at h₂
    linarith [rad_pos k]
  · refine (sub_eq_zero.1 (tendsto_nhds_unique (F.tendsto_val_col h) ?_)).symm
    simp only [e, map_zero, tendsto_const_nhds]

end Rounding.Frame

/-- The frame without arrows, with one component, and with all positions and colours equal to `0`.
It shows that there are frames on every set. -/
def Rounding.trivialFrame (R : Rounding P G) (X : Type*) : R.Frame X where
  mv _ x := x
  comp _ _ := True
  pos _ := 0
  col _ _ _ := 0
  comp_equiv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  comp_of_conn _ _ _ := trivial
  acyclic _ _ _ _ := rfl
  index_inj _ _ _ _ h := (h rfl).elim
  col_self _ _ := rfl
  col_symm _ _ _ _ := neg_zero.symm
  err k _ _ _ _ _ _ := by simpa using (rad_pos k).le
  err_arrow _ _ _ _ h := (h rfl).elim
  pair _ _ _ _ _ _ _ h := (h rfl).elim

end Rounded
