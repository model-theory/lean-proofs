module

public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Formalized.Common.Rounded.Frame

/-!
# The frame of an ultraproduct

An ultraproduct of frames is a frame, if closed balls in the group of positions are compact
(`Rounded.Rounding.exists_frame_ultraproduct`). The colours and the functions are given by the
values that occur almost everywhere. Two points of the ultraproduct are in the same component if the
coordinates of their representatives are in the same component and at a bounded distance almost
everywhere (`Rounded.Near`). So a component of the ultraproduct can be smaller than the ultraproduct
of components. The difference of the positions of two points of one component is the limit of the
differences of the positions of the coordinates.

The condition on two arrows with the same source passes to the ultraproduct because it only
mentions colours. If two points of the ultraproduct are not joined by an arrow, then the coordinates
may be joined by arrows, but only by arrows whose indices tend to infinity. This is the reason why
the errors are at most `rad k` in the limit.
-/

@[expose] public noncomputable section

namespace Rounded

open Filter Topology

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G}

/-- If two points are not joined by an arrow of an index less than `N`, then the error of their
colour of precision `k` is at most `tol N k`. -/
theorem Rounding.Frame.err_le_tol {X : Type*} (F : R.Frame X) (N k : ℕ) {x y : X}
    (h : F.comp x y) (hxy : x ≠ y) (hx : ∀ n < N, F.mv n x ≠ y) (hy : ∀ n < N, F.mv n y ≠ x) :
    ‖F.pos y - F.pos x - R.val k (F.col k x y)‖ ≤ tol N k := by
  by_cases h₁ : ∃ n, F.mv n x = y
  · obtain ⟨n, rfl⟩ := h₁
    exact (F.err_arrow k n x h hxy.symm).trans
      (tol_antitone k (not_lt.1 fun hn => hx n hn rfl))
  by_cases h₂ : ∃ n, F.mv n y = x
  · obtain ⟨n, rfl⟩ := h₂
    rw [F.col_symm k _ _ (F.comp_equiv.symm h), map_neg, ← norm_neg,
      show -(F.pos y - F.pos (F.mv n y) - -R.val k (F.col k y (F.mv n y))) =
        F.pos (F.mv n y) - F.pos y - R.val k (F.col k y (F.mv n y)) by abel]
    exact (F.err_arrow k n y (F.comp_equiv.symm h) hxy).trans
      (tol_antitone k (not_lt.1 fun hn => hy n hn rfl))
  · push Not at h₁ h₂
    exact (F.err k x y h hxy h₁ h₂).trans (rad_le_tol N k)

section Family

variable {ι : Type*} (U : Ultrafilter ι) {M : ι → Type*} (F : ∀ i, R.Frame (M i))
  {x y : ∀ i, M i}

/-- Two families of points are *near* each other if almost all pairs of coordinates are in one
component, and the differences of their positions are bounded almost everywhere. -/
def Near (x y : ∀ i, M i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U, (F i).comp (x i) (y i) ∧ ‖(F i).pos (y i) - (F i).pos (x i)‖ ≤ C

theorem near_equivalence : Equivalence (Near U F) where
  refl _ := ⟨0, Eventually.of_forall fun i => ⟨(F i).comp_equiv.refl _, by simp⟩⟩
  symm := fun ⟨C, h⟩ => ⟨C, h.mono fun i hi =>
    ⟨(F i).comp_equiv.symm hi.1, (norm_sub_rev _ _).trans_le hi.2⟩⟩
  trans := fun ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', (h.and h').mono fun i hi =>
    ⟨(F i).comp_equiv.trans hi.1.1 hi.2.1, by
      rw [← sub_add_sub_cancel']
      exact norm_add_le_of_le hi.1.2 hi.2.2⟩⟩

variable {U F}

/-- If almost all pairs of coordinates have the same colour, then the two families are near each
other. -/
theorem near_of_eventually_col {k : ℕ} {g : G k}
    (h : ∀ᶠ i in U, (F i).comp (x i) (y i) ∧ (F i).col k (x i) (y i) = g) : Near U F x y := by
  refine ⟨‖R.val k g‖ + 3 / 2 * rad k, h.mono fun i ⟨hi, hg⟩ => ⟨hi, ?_⟩⟩
  have h₁ := (F i).err_three k hi
  rw [hg] at h₁
  linarith [norm_le_norm_add_norm_sub (R.val k g) ((F i).pos (y i) - (F i).pos (x i)),
    norm_sub_rev (R.val k g) ((F i).pos (y i) - (F i).pos (x i))]

/-- If two families are near each other, then almost all pairs of coordinates have the same
colour of precision `k`. -/
theorem Near.exists_eventually_col (h : Near U F x y) (k : ℕ) :
    ∃ g : G k, ∀ᶠ i in U, (F i).comp (x i) (y i) ∧ (F i).col k (x i) (y i) = g := by
  obtain ⟨C, h⟩ := h
  have h₁ : ∀ᶠ i in U, ∃ g ∈ {g : G k | ‖R.val k g‖ ≤ C + 3 / 2 * rad k},
      (F i).comp (x i) (y i) ∧ (F i).col k (x i) (y i) = g := h.mono fun i ⟨hi, hC⟩ => by
    refine ⟨_, ?_, hi, rfl⟩
    have h₂ := (F i).err_three k hi
    have h₃ := norm_le_norm_add_norm_sub ((F i).pos (y i) - (F i).pos (x i))
      (R.val k ((F i).col k (x i) (y i)))
    exact h₃.trans (add_le_add hC h₂)
  exact ((Ultrafilter.eventually_exists_mem_iff (R.finite_ball k _)).1 h₁).imp fun g hg => hg.2

/-- If two families are near each other, then the differences of the positions converge. -/
theorem Near.exists_tendsto [ProperSpace P] (h : Near U F x y) :
    ∃ d, Tendsto (fun i => (F i).pos (y i) - (F i).pos (x i)) U (𝓝 d) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨d, -, hd⟩ := (isCompact_closedBall (0 : P) C).ultrafilter_le_nhds'
    (U.map fun i => (F i).pos (y i) - (F i).pos (x i))
    (h.mono fun i hi => mem_closedBall_zero_iff.2 hi.2)
  exact ⟨d, hd⟩

/-- Positions for a set of families: the difference of the positions of two families that are near
each other is the limit of the differences of the positions of the coordinates. -/
theorem exists_pos_tendsto [ProperSpace P] {Q : Type*} (e : Q → ∀ i, M i) :
    ∃ pos : Q → P, ∀ q q', Near U F (e q) (e q') →
      Tendsto (fun i => (F i).pos (e q' i) - (F i).pos (e q i)) U (𝓝 (pos q' - pos q)) := by
  let s : Setoid Q := ⟨fun q q' => Near U F (e q) (e q'), (near_equivalence U F).comap e⟩
  -- the positions are measured from one chosen point in every component
  have hb : ∀ q, Near U F (e (Quotient.mk s q).out) (e q) := fun q => Quotient.mk_out (s := s) q
  choose pos hpos using fun q => (hb q).exists_tendsto
  refine ⟨pos, fun q q' h => ?_⟩
  have h₁ := hpos q'
  rw [← Quotient.sound (s := s) h] at h₁
  exact (h₁.sub (hpos q)).congr fun i => sub_sub_sub_cancel_right _ _ _

end Family

/-- **The frame of an ultraproduct.** Let frames `F i` and an ultrafilter `U` be given. We describe
the ultraproduct as a set `Q` together with a map `e` that chooses a representative for every
element `q` of `Q`: elements with almost everywhere equal representatives are equal, and the
functions `mvQ n` are the functions of `F i` almost everywhere. Then there is a frame on `Q` with
these functions such that two points `q` and `q'` are in one component and have the colour `g` if
and only if this is true for almost all coordinates. -/
theorem Rounding.exists_frame_ultraproduct [ProperSpace P] (R : Rounding P G) {ι : Type*}
    (U : Ultrafilter ι) {M : ι → Type*} (F : ∀ i, R.Frame (M i)) {Q : Type*} (e : Q → ∀ i, M i)
    (he : ∀ q q', (∀ᶠ i in U, e q i = e q' i) → q = q') (mvQ : ℕ → Q → Q)
    (hmv : ∀ n q, ∀ᶠ i in U, e (mvQ n q) i = (F i).mv n (e q i)) :
    ∃ E : R.Frame Q, E.mv = mvQ ∧ ∀ k g q q', (E.comp q q' ∧ E.col k q q' = g) ↔
      ∀ᶠ i in U, (F i).comp (e q i) (e q' i) ∧ (F i).col k (e q i) (e q' i) = g := by
  classical
  have hequiv := near_equivalence U F
  obtain ⟨pos, hpos⟩ := exists_pos_tendsto (U := U) (F := F) e
  have hcol : ∀ k q q', ∃ g : G k, Near U F (e q) (e q') →
      ∀ᶠ i in U, (F i).comp (e q i) (e q' i) ∧ (F i).col k (e q i) (e q' i) = g := fun k q q' => by
    by_cases h : Near U F (e q) (e q')
    · exact (h.exists_eventually_col k).imp fun g hg _ => hg
    · exact ⟨0, fun h' => (h h').elim⟩
  choose col hcol using hcol
  have hne : ∀ {q q'}, q ≠ q' → ∀ᶠ i in U, e q i ≠ e q' i := fun h =>
    Ultrafilter.eventually_not.2 fun h' => h (he _ _ h')
  have hrun : ∀ (w : List ℕ) q, ∀ᶠ i in U, e (run mvQ w q) i = run (F i).mv w (e q i) := by
    intro w
    induction w with
    | nil => exact fun q => Eventually.of_forall fun _ => rfl
    | cons n w ih =>
      intro q
      filter_upwards [ih (mvQ n q), hmv n q] with i h₁ h₂
      rw [run_cons, run_cons, h₁, h₂]
  refine ⟨{
    mv := mvQ
    comp := fun q q' => Near U F (e q) (e q')
    pos := pos
    col := col
    comp_equiv := hequiv.comap e
    comp_of_conn := ?_
    acyclic := ?_
    index_inj := ?_
    col_self := ?_
    col_symm := ?_
    err := ?_
    err_arrow := ?_
    pair := ?_ }, rfl, fun k g q q' => ⟨?_, fun h => ?_⟩⟩
  · -- in the connected case there are only finitely many colours of precision `0`
    intro hc q q'
    have := R.finite_of_conn hc 0
    have h : ∀ᶠ i in U, ∃ g : G 0,
        (F i).comp (e q i) (e q' i) ∧ (F i).col 0 (e q i) (e q' i) = g :=
      Eventually.of_forall fun i => ⟨_, (F i).comp_of_conn hc _ _, rfl⟩
    obtain ⟨g, hg⟩ := Ultrafilter.eventually_exists_iff.1 h
    exact near_of_eventually_col hg
  · intro n w q h
    refine he _ _ ?_
    filter_upwards [hrun (n :: w) q, hmv n q] with i h₁ h₂
    rw [h₂]
    exact (F i).acyclic n w _ (by rw [← h₁, h])
  · intro n m q h hq
    obtain ⟨i, h₁, h₂, h₃⟩ := ((hmv n q).and ((hmv m q).and (hne hq))).exists
    exact (F i).index_inj n m _ (by rw [← h₁, ← h₂, h]) (by rwa [← h₁])
  · intro k q
    obtain ⟨i, -, hi⟩ := (hcol k q q (hequiv.refl _)).exists
    rw [← hi, (F i).col_self]
  · intro k q q' h
    obtain ⟨i, h₁, h₂⟩ := ((hcol k q q' h).and (hcol k q' q (hequiv.symm h))).exists
    rw [← h₁.2, ← h₂.2, (F i).col_symm k _ _ h₁.1]
  · -- arrows between the coordinates have large indices: the error is at most `tol N k` for all `N`
    intro k q q' h hqq' hq hq'
    refine ge_of_tendsto' (tendsto_tol k) fun N => ?_
    refine le_of_tendsto ((hpos q q' h).sub_const _).norm ?_
    filter_upwards [hcol k q q' h, hne hqq',
      (eventually_all_finset (Finset.range N)).2 fun n _ => (hmv n q).and (hne (hq n)),
      (eventually_all_finset (Finset.range N)).2 fun n _ => (hmv n q').and (hne (hq' n))]
      with i h₁ h₂ h₃ h₄
    rw [← h₁.2]
    refine (F i).err_le_tol N k h₁.1 h₂ (fun n hn => ?_) fun n hn => ?_
    · obtain ⟨h₅, h₆⟩ := h₃ n (Finset.mem_range.2 hn)
      rwa [← h₅]
    · obtain ⟨h₅, h₆⟩ := h₄ n (Finset.mem_range.2 hn)
      rwa [← h₅]
  · intro k n q h hq
    refine le_of_tendsto ((hpos _ _ h).sub_const _).norm ?_
    filter_upwards [hcol k q _ h, hmv n q, hne hq] with i h₁ h₂ h₃
    rw [← h₁.2]
    rw [h₂] at h₁ h₃ ⊢
    exact (F i).err_arrow k n _ h₁.1 h₃
  · intro n k m l q hn hm hn' hm'
    obtain ⟨i, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := ((hcol k q _ hn).and ((hcol l q _ hm).and
      ((hcol (mesh n k m l) _ _ (hequiv.trans (hequiv.symm hn) hm)).and ((hmv n q).and
        ((hmv m q).and ((hne hn').and (hne hm'))))))).exists
    rw [← h₁.2, ← h₂.2, ← h₃.2]
    rw [h₄] at h₁ h₆ ⊢
    rw [h₅] at h₂ h₇ ⊢
    exact (F i).pair n k m l _ h₁.1 h₂.1 h₆ h₇
  · rintro ⟨h, rfl⟩
    exact hcol k q q' h
  · have h₁ := near_of_eventually_col h
    obtain ⟨i, h₂, h₃⟩ := ((hcol k q q' h₁).and h).exists
    exact ⟨h₁, h₂.2.symm.trans h₃.2⟩

end Rounded
