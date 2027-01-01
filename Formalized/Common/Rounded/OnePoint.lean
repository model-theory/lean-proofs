module

public import Formalized.Common.Rounded.Glue
public import Formalized.Common.Rounded.Theory
public import Formalized.Common.SameType

/-!
# One new point without arrows

Let `R` be a rounding, and let `F` be a frame on `N` (see `Formalized.Common.Rounded.Frame`). This
file is about frames that arise from `F` by one new point without arrows, and about the
quantifier-free formulas `ψ(x; c)` that the new point satisfies.

* `Rounded.Rounding.Frame.Realize`: a formula is true in the structure that belongs to a frame. This
  notion is convenient because we often consider several frames on the same set.
* `Rounded.Rounding.Frame.exists_isolated`: there are new points that are isolated. This means that
  they have no arrows and that each of them has a component of its own.
* `Rounded.Rounding.Frame.SameView.addPoint`: when two points without arrows look the same.
* `Rounded.Rounding.Frame.realize_iff_of_isolated`: isolated points satisfy the same quantifier-free
  formulas, if the parameters look the same.
* `Rounded.Rounding.Frame.IsOnePoint`, `Rounded.Rounding.Frame.exists_isOnePoint`: a new point
  without arrows, with a given position in a given component. Colours can be prescribed.

The last section is about models of the theory of rounded structures
(`Formalized.Common.Rounded.Theory`): every frame embeds into the frame of a model
(`Rounded.Rounding.Frame.exists_model_embeds`), embeddings of the frames of models are elementary
(`Rounded.Rounding.Frame.Embeds.toElementaryEmbedding`), and isolated points have the same type over
tuples with the same type (`Rounded.Rounding.Frame.Fits.sameType_of_isolated`). At the beginning
there is one general fact: the range of an elementary embedding is an elementary substructure
(`FirstOrder.Language.ElementaryEmbedding.elementaryRange`).
-/

@[expose] public noncomputable section

universe u v w w'

namespace FirstOrder.Language.ElementaryEmbedding

variable {L : Language.{u, v}} {M : Type*} {N : Type*} [L.Structure M] [L.Structure N]

/-- The range of an elementary embedding is an elementary substructure. -/
def elementaryRange (f : M ↪ₑ[L] N) : L.ElementarySubstructure N where
  toSubstructure := f.toEmbedding.toHom.range
  isElementary' n φ x := by
    let e : M ≃[L] f.toEmbedding.toHom.range := f.toEmbedding.equivRange
    obtain ⟨y, rfl⟩ : ∃ y : Fin n → M, x = e ∘ y :=
      ⟨e.symm ∘ x, funext fun i => (e.apply_symm_apply (x i)).symm⟩
    exact (f.map_formula φ y).trans (StrongHomClass.realize_formula e φ).symm

@[simp]
theorem coe_elementaryRange (f : M ↪ₑ[L] N) : (f.elementaryRange : Set N) = Set.range f :=
  rfl

end FirstOrder.Language.ElementaryEmbedding

namespace Rounded

open FirstOrder Language Structure

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G} {α β ι : Type*} {M M' N N' : Type*}

/-- A point that is fixed by all functions is fixed by all words. -/
theorem run_eq_self {X : Type*} {mv : ℕ → X → X} {x : X} (h : ∀ n, mv n x = x) (u : List ℕ) :
    run mv u x = x := by
  induction u with
  | nil => rfl
  | cons n u ih => rw [run_cons, h, ih]

namespace Rounding.Frame

/-! ### Truth in a frame -/

/-- The formula `φ` is true at `v` in the structure that belongs to the frame `F`. -/
def Realize (F : R.Frame M) (φ : R.lang.Formula α) (v : α → M) : Prop :=
  letI := F.toStructure
  φ.Realize v

theorem Fits.toStructure_eq [s : R.lang.Structure M] {F : R.Frame M} (hF : F.Fits) :
    F.toStructure = s := by
  refine Structure.ext ?_ ?_
  · funext n f x
    match n, f, x with
    | _, .move n, x => exact (hF.funMap_move n x).symm
  · funext n r x
    match n, r, x with
    | _, .colour k g, x => exact propext (hF.relMap_colour k g x).symm

/-- If a structure belongs to the frame `F`, then truth in `F` is truth in this structure. -/
theorem Fits.frameRealize_iff [s : R.lang.Structure M] {F : R.Frame M} (hF : F.Fits)
    (φ : R.lang.Formula α) (v : α → M) : F.Realize φ v ↔ φ.Realize v := by
  rw [Realize, hF.toStructure_eq]

/-- Embeddings of frames preserve the truth of quantifier-free formulas. -/
theorem Embeds.realize_iff {E : R.Frame M} {E' : R.Frame M'} {i : M → M'} (h : E.Embeds E' i)
    {φ : R.lang.Formula α} (hφ : φ.IsQF) (v : α → M) :
    E'.Realize φ (i ∘ v) ↔ E.Realize φ v :=
  letI := E.toStructure
  letI := E'.toStructure
  hφ.realize_formula_embedding (h.toEmbedding E.fits_toStructure E'.fits_toStructure)

/-- Tuples that look the same satisfy the same quantifier-free formulas. How much has to agree
depends only on the formula. This is `Rounded.Rounding.exists_view` for truth in a frame. -/
theorem exists_forall_realize_iff {φ : R.lang.Formula α} (hφ : φ.IsQF) :
    ∃ (Θ : Finset (List ℕ × α)) (K : ℕ) (H : ℝ), ∀ {M : Type w} {M' : Type w'} (F : R.Frame M)
      (F' : R.Frame M') (v : α → M) (v' : α → M'), F.SameView F' Θ K H v v' →
        (F.Realize φ v ↔ F'.Realize φ v') := by
  obtain ⟨Θ, K, H, h⟩ := R.exists_view.{w, w'} hφ
  refine ⟨Θ, K, H, fun F F' v v' hv => ?_⟩
  let _ := F.toStructure
  let _ := F'.toStructure
  exact h F F' F.fits_toStructure F'.fits_toStructure v v' hv

/-! ### Tuples that look the same in every respect -/

/-- An embedding respects the words. -/
theorem Embeds.at_comp {F : R.Frame N} {E : R.Frame M} {i : N → M} (h : F.Embeds E i) (c : β → N)
    (p : List ℕ × β) : E.at (i ∘ c) p = i (F.at c p) :=
  (run_comm h.mv p.1 (c p.2)).symm

/-- If two tuples look the same, then so do their images under embeddings. -/
theorem SameView.comp_embeds {F : R.Frame N} {F' : R.Frame N'} {E : R.Frame M} {E' : R.Frame M'}
    {i : N → M} {i' : N' → M'} {v : β → N} {v' : β → N'} {Θ : Finset (List ℕ × β)} {K : ℕ} {H : ℝ}
    (hv : F.SameView F' Θ K H v v') (h : F.Embeds E i) (h' : F'.Embeds E' i') :
    E.SameView E' Θ K H (i ∘ v) (i' ∘ v') := by
  refine ⟨fun p hp q hq => ?_, fun p hp q hq hpq => ?_, fun p hp q hq hpq hpq' => ?_⟩
  · rw [h.at_comp, h.at_comp, h'.at_comp, h'.at_comp, h.injective.eq_iff, h'.injective.eq_iff]
    exact hv.eq_iff p hp q hq
  · rw [h.at_comp, h.at_comp] at hpq ⊢
    rw [h.comp] at hpq
    rw [h'.at_comp, h'.at_comp]
    obtain ⟨h₁, h₂⟩ := hv.near p hp q hq hpq
    exact ⟨(h'.comp _ _).2 h₁, fun k hk => by rw [h'.col k _ _ h₁, h.col k _ _ hpq, h₂ k hk]⟩
  · rw [h.at_comp, h.at_comp, h.comp] at hpq
    rw [h'.at_comp, h'.at_comp] at hpq' ⊢
    rw [h'.comp] at hpq'
    rw [h'.col 0 _ _ hpq']
    exact hv.far p hp q hq hpq hpq'

/-- The images of a tuple under two embeddings look the same. -/
theorem Embeds.sameView {F : R.Frame N} {E : R.Frame M} {E' : R.Frame M'} {i : N → M} {i' : N → M'}
    (h : F.Embeds E i) (h' : F.Embeds E' i') (c : β → N) (Θ : Finset (List ℕ × β)) (K : ℕ) (H : ℝ) :
    E.SameView E' Θ K H (i ∘ c) (i' ∘ c) :=
  (SameView.refl F Θ K H c).comp_embeds h h'

/-- Tuples with the same type look the same. -/
theorem Fits.sameView_of_sameType [R.lang.Structure M] [R.lang.Structure M'] {E : R.Frame M}
    {E' : R.Frame M'} (hE : E.Fits) (hE' : E'.Fits) {v : β → M} {v' : β → M'}
    (h : R.lang.SameType v v') (Θ : Finset (List ℕ × β)) (K : ℕ) (H : ℝ) :
    E.SameView E' Θ K H v v' := by
  obtain ⟨Ψ, -, hΨ⟩ := hE.exists_finset_sameView v Θ K H
  exact hΨ hE' v' fun ψ _ => (h ψ).symm

/-! ### Points without arrows -/

/-- Let `t` and `t'` be points without arrows, and let the tuples `v` and `v'` look the same in
every respect. This theorem says what is needed in order that `t, v` and `t', v'` look the same. The
condition is about the pairs of `t` and the points that are obtained from `v`. -/
theorem SameView.addPoint {E : R.Frame M} {E' : R.Frame M'} {t : M} {t' : M'} {v : β → M}
    {v' : β → M'} (ht : ∀ n, E.mv n t = t) (ht' : ∀ n, E'.mv n t' = t')
    {Θ : Finset (List ℕ × (ι ⊕ β))} {K : ℕ} {H : ℝ} (hv : ∀ Θ K H, E.SameView E' Θ K H v v')
    (hne : ∀ p, E.at v p ≠ t) (hne' : ∀ p, E'.at v' p ≠ t')
    (near : ∀ u y, (u, Sum.inr y) ∈ Θ → E.comp t (E.at v (u, y)) →
      E'.comp t' (E'.at v' (u, y)) ∧
        ∀ k ≤ K, E'.col k t' (E'.at v' (u, y)) = E.col k t (E.at v (u, y)))
    (far : ∀ u y, (u, Sum.inr y) ∈ Θ → ¬E.comp t (E.at v (u, y)) →
      E'.comp t' (E'.at v' (u, y)) → H < ‖R.val 0 (E'.col 0 t' (E'.at v' (u, y)))‖) :
    E.SameView E' Θ K H (Sum.elim (fun _ => t) v) (Sum.elim (fun _ => t') v') := by
  classical
  have hl (u : List ℕ) (i : ι) : E.at (Sum.elim (fun _ => t) v) (u, .inl i) = t :=
    run_eq_self ht u
  have hl' (u : List ℕ) (i : ι) : E'.at (Sum.elim (fun _ => t') v') (u, .inl i) = t' :=
    run_eq_self ht' u
  have hr (u : List ℕ) (y : β) : E.at (Sum.elim (fun _ : ι => t) v) (u, .inr y) = E.at v (u, y) :=
    rfl
  have hr' (u : List ℕ) (y : β) :
      E'.at (Sum.elim (fun _ : ι => t') v') (u, .inr y) = E'.at v' (u, y) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, i | y⟩ hp ⟨u', i' | y'⟩ hq
    · rw [hl, hl, hl', hl']
      exact iff_of_true rfl rfl
    · rw [hl, hr, hl', hr']
      exact iff_of_false (hne _).symm (hne' _).symm
    · rw [hl, hr, hl', hr']
      exact iff_of_false (hne _) (hne' _)
    · exact (hv {(u, y), (u', y')} 0 0).eq_iff (u, y) (by simp) (u', y') (by simp)
  · rintro ⟨u, i | y⟩ hp ⟨u', i' | y'⟩ hq h
    · rw [hl, hl, hl', hl']
      exact ⟨E'.comp_equiv.refl _, fun k _ => by rw [E.col_self, E'.col_self]⟩
    · rw [hl, hr] at h ⊢
      rw [hl', hr']
      exact near _ _ hq h
    · rw [hl, hr] at h ⊢
      rw [hl', hr']
      obtain ⟨h₁, h₂⟩ := near _ _ hp (E.comp_equiv.symm h)
      refine ⟨E'.comp_equiv.symm h₁, fun k hk => ?_⟩
      rw [E'.col_symm k _ _ h₁, h₂ k hk, E.col_symm k _ _ (E.comp_equiv.symm h)]
    · exact (hv {(u, y), (u', y')} K 0).near (u, y) (by simp) (u', y') (by simp) h
  · rintro ⟨u, i | y⟩ hp ⟨u', i' | y'⟩ hq h h'
    · rw [hl, hl] at h
      exact (h (E.comp_equiv.refl _)).elim
    · rw [hl, hr] at h
      rw [hl', hr'] at h' ⊢
      exact far _ _ hq h h'
    · rw [hl, hr] at h
      rw [hl', hr'] at h' ⊢
      have := far _ _ hp (fun e => h (E.comp_equiv.symm e)) (E'.comp_equiv.symm h')
      rwa [E'.col_symm 0 _ _ h', map_neg, norm_neg] at this
    · exact (hv {(u, y), (u', y')} 0 H).far (u, y) (by simp) (u', y') (by simp) h h'

/-- **Isolated points look alike.** Let `t` be a point of `E` without arrows that is not in the
component of any point that is obtained from the tuple `v`, and let the same be true for `t'`, `E'`
and `v'`. If `v` and `v'` look the same in every respect, then `t, v` and `t', v'` satisfy the same
quantifier-free formulas. -/
theorem realize_iff_of_isolated {M : Type w} {M' : Type w'} {E : R.Frame M} {E' : R.Frame M'}
    {t : M} {t' : M'} {v : β → M} {v' : β → M'} (ht : ∀ n, E.mv n t = t)
    (ht' : ∀ n, E'.mv n t' = t') (h : ∀ p, ¬E.comp t (E.at v p))
    (h' : ∀ p, ¬E'.comp t' (E'.at v' p)) (hv : ∀ Θ K H, E.SameView E' Θ K H v v')
    {ψ : R.lang.Formula (ι ⊕ β)} (hψ : ψ.IsQF) :
    E.Realize ψ (Sum.elim (fun _ => t) v) ↔ E'.Realize ψ (Sum.elim (fun _ => t') v') := by
  obtain ⟨Θ, K, H, hΘ⟩ := exists_forall_realize_iff.{w, w'} hψ
  exact hΘ E E' _ _ (.addPoint ht ht' hv (fun p e => h p (e ▸ E.comp_equiv.refl _))
    (fun p e => h' p (e ▸ E'.comp_equiv.refl _)) (fun _ _ _ e => (h _ e).elim)
    fun _ _ _ _ e => (h' _ e).elim)

/-- **There are isolated points.** If a structure may have several components, then every frame on
`N` can be extended by a set `I` of points without arrows, each of which is a component. -/
theorem exists_isolated (hR : ¬R.conn) (F : R.Frame N) (I : Type*) :
    ∃ E : R.Frame (N ⊕ I), F.Embeds E Sum.inl ∧ (∀ n i, E.mv n (.inr i) = .inr i) ∧
      ∀ i x, E.comp (.inr i) x ↔ x = .inr i := by
  obtain ⟨E, h₁, h₂, -, h₃⟩ := R.exists_glue (Λ := Unit) (Z := N ⊕ I) (fun _ => F)
    (fun _ => Sum.inl) (fun n => Sum.map (F.mv n) id) (Sum.LiftRel F.comp Eq)
    (Sum.elim F.pos fun _ => 0)
    ⟨by rintro (x | i) <;> simp [F.comp_equiv.refl], by
        rintro _ _ (h | rfl)
        exacts [.inl (F.comp_equiv.symm h), .inr rfl], by
        rintro _ _ _ (h | rfl) (h' | rfl)
        exacts [.inl (F.comp_equiv.trans h h'), .inr rfl]⟩
    (fun hc => (hR hc).elim)
    (by
      rintro n u (x | i) hx
      · have hu := run_comm (π := (Sum.inl : N → N ⊕ I)) (mv := F.mv)
          (mv' := fun n => Sum.map (F.mv n) id) (fun _ _ => rfl) (n :: u) x
        exact congrArg Sum.inl (F.acyclic n u x (Sum.inl.inj (hu.trans hx)))
      · rfl)
    (by
      rintro n m (x | i) h hne
      · exact F.index_inj n m x (Sum.inl.inj h) fun e => hne (congrArg Sum.inl e)
      · exact (hne rfl).elim)
    (fun _ => Sum.inl_injective) (fun _ _ _ => rfl) (fun _ _ _ => Sum.liftRel_inl_inl)
    (fun _ _ _ _ => rfl)
    (by
      rintro _ _ x y x' y' hx hy - k
      rw [Sum.inl.inj hx, Sum.inl.inj hy])
  refine ⟨E, h₃ (), fun n i => by rw [h₁]; rfl, fun i x => ?_⟩
  rw [h₂]
  rcases x with x | j
  · simp
  · simp [eq_comm]

/-! ### A new point in a given component -/

/-- The frame `E` on `Option N` arises from the frame `F` on `N` by one new point, `none`, without
arrows. The new point has the position `p` in the component `Q` of `F`. If `Q` is empty, then it is
isolated, and `p` has no meaning. -/
structure IsOnePoint (F : R.Frame N) (Q : N → Prop) (p : P) (E : R.Frame (Option N)) : Prop where
  embeds : F.Embeds E some
  mv_none : ∀ n, E.mv n none = none
  comp_none : ∀ b, E.comp none (some b) ↔ Q b
  pos_none : E.pos none = p
  pos_some : ∀ b, E.pos (some b) = F.pos b

/-- **A new point without arrows.** Let `Q` be a component of `F`, or empty if structures may have
several components. Then there is a new point with any given position `p` in `Q`. Its colours with
points `b` of `Q` can be prescribed, if their error is not too large. -/
theorem exists_isOnePoint (F : R.Frame N) {Q : N → Prop} (hQ : ∀ b b', Q b → (Q b' ↔ F.comp b b'))
    (hQc : R.conn → ∀ b, Q b) (p : P) (pre : ℕ → N → Prop) (c : ∀ k, N → G k)
    (err : ∀ k b, pre k b → Q b → ‖F.pos b - p - R.val k (c k b)‖ ≤ rad k) :
    ∃ E, F.IsOnePoint Q p E ∧ ∀ k b, pre k b → E.col k none (some b) = c k b := by
  obtain ⟨E, h₁, h₂, h₃, h₄, h₅, h₆⟩ := F.exists_addPoint (fun _ => none)
    (fun _ _ _ h => by cases h) Q hQ hQc p pre c (fun k b hp hb _ => err k b hp hb)
    (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
  exact ⟨E, ⟨h₂, fun n => by rw [h₁]; rfl, h₃, h₄, h₅⟩, h₆⟩

namespace IsOnePoint

variable {F : R.Frame N} {Q : N → Prop} {p : P} {E : R.Frame (Option N)}

/-- The errors of the colours of the new point. -/
theorem norm_le (h : F.IsOnePoint Q p E) (k : ℕ) {b : N} (hb : Q b) :
    ‖F.pos b - p - R.val k (E.col k none (some b))‖ ≤ rad k := by
  have := E.err k none (some b) ((h.comp_none b).2 hb) (Option.some_ne_none b).symm
    (fun n e => by rw [h.mv_none] at e; cases e)
    (fun n e => by rw [← h.embeds.mv] at e; cases e)
  rwa [h.pos_some, h.pos_none] at this

/-- `Q` is a component of `F` or empty. -/
theorem iff_comp (h : F.IsOnePoint Q p E) (b b' : N) (hb : Q b) : Q b' ↔ F.comp b b' := by
  rw [← h.comp_none] at hb ⊢
  rw [← h.embeds.comp]
  exact ⟨fun hb' => E.comp_equiv.trans (E.comp_equiv.symm hb) hb', E.comp_equiv.trans hb⟩

theorem of_conn (h : F.IsOnePoint Q p E) (hc : R.conn) (b : N) : Q b :=
  (h.comp_none b).1 (E.comp_of_conn hc _ _)

/-- The new point is different from the old points. -/
theorem at_ne_none (h : F.IsOnePoint Q p E) (c : β → N) (q : List ℕ × β) :
    E.at (some ∘ c) q ≠ none := by
  rw [h.embeds.at_comp]
  exact Option.some_ne_none _

end IsOnePoint

/-! ### Models of the theory of rounded structures -/

section Models

variable [ProperSpace P]

/-- Every frame on a nonempty set embeds into the frame of a model. -/
theorem exists_model_embeds {N : Type w} [Nonempty N] (F : R.Frame N) :
    ∃ (M : Type w) (_ : R.lang.Structure M) (_ : Nonempty M) (_ : M ⊨ R.theory) (E : R.Frame M)
      (i : N → M), E.Fits ∧ F.Embeds E i := by
  let _ := F.toStructure
  obtain ⟨M, _, _, _, ⟨i⟩⟩ := F.isRounded_toStructure.exists_model
  obtain ⟨E, hE⟩ := R.isRounded_of_model M
  exact ⟨M, inferInstance, inferInstance, inferInstance, E, i, hE,
    embeds_of_embedding F.fits_toStructure hE i⟩

variable {M : Type w} {M' : Type w'} [R.lang.Structure M] [R.lang.Structure M'] [Nonempty M]
  [Nonempty M'] [M ⊨ R.theory] [M' ⊨ R.theory] {E : R.Frame M} {E' : R.Frame M'}

/-- By quantifier elimination, an embedding of the frames of two models is elementary. -/
def Embeds.toElementaryEmbedding {i : M → M'} (h : E.Embeds E' i) (hE : E.Fits) (hE' : E'.Fits) :
    M ↪ₑ[R.lang] M' :=
  R.hasQuantifierElimination_theory.{0}.toElementaryEmbedding (h.toEmbedding hE hE')

@[simp]
theorem Embeds.coe_toElementaryEmbedding {i : M → M'} (h : E.Embeds E' i) (hE : E.Fits)
    (hE' : E'.Fits) : ⇑(h.toElementaryEmbedding hE hE') = i :=
  Theory.HasQuantifierElimination.coe_toElementaryEmbedding _ _

/-- **Isolated points have the same type.** Let `t` be a point of a model without arrows that is not
in the component of any point that is obtained from the tuple `v`, and let the same be true for `t'`
and `v'` in another model. If `v` and `v'` have the same type, then so do `t, v` and `t', v'`. -/
theorem Fits.sameType_of_isolated (hE : E.Fits) (hE' : E'.Fits) {t : M} {t' : M'} {v : β → M}
    {v' : β → M'} (ht : ∀ n, E.mv n t = t) (ht' : ∀ n, E'.mv n t' = t')
    (h : ∀ p, ¬E.comp t (E.at v p)) (h' : ∀ p, ¬E'.comp t' (E'.at v' p))
    (hv : R.lang.SameType v v') :
    R.lang.SameType (Sum.elim (fun _ : ι => t) v) (Sum.elim (fun _ => t') v') := by
  intro φ
  obtain ⟨ψ, hψ, hφ⟩ :=
    (R.hasQuantifierElimination_theory.isQFEquivalent φ).exists_representative
  have h₁ : φ.Realize (Sum.elim (fun _ => t) v) ↔
      Formula.Realize ψ (Sum.elim (fun _ => t) v) := hφ.realize_iff
  have h₂ : φ.Realize (Sum.elim (fun _ => t') v') ↔
      Formula.Realize ψ (Sum.elim (fun _ => t') v') := hφ.realize_iff
  rw [h₁, h₂, ← hE.frameRealize_iff, ← hE'.frameRealize_iff]
  exact realize_iff_of_isolated ht ht' h h' (hE.sameView_of_sameType hE' hv) hψ

end Models

end Rounding.Frame

end Rounded
