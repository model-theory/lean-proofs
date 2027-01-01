module

public import Formalized.Common.SameType
public import Formalized.P0059.Extension

/-!
# The theory of the families of frames

The structures that belong to families of frames are a universal class
(`Formalized.P0059.Structure`). This file proves that this class has the local extension property,
if the positions are on the line. So the general results in `Formalized.Common.ModelCompanion` apply
to it, and `P0059.theory` is its model completion. Then the types in the models of this theory are
described.

All function symbols of the language are unary. So a term is a variable to which a word of function
symbols is applied, and we work with pairs `(u, i)` of a word `u` and a variable `i` instead of
terms.

* `P0059.wordTerm`, `P0059.exists_wordTerm_eq`: the term for such a pair, and the fact that every
  term is of this form.
* `Rounded.Rounding.Frame.SamePair`, `P0059.Family.SameView`: two tuples look the same, as far as
  finitely many words and the colours up to a finite precision are concerned. Points of different
  components look like points of one component that are very far from each other.
* `P0059.exists_view_of_isQF`, `P0059.Family.Fits.exists_finset_sameView`: a quantifier-free formula
  sees only this much of a tuple, and conversely finitely many quantifier-free formulas suffice to
  say that a tuple looks like a given one.
* `P0059.localExtensionProperty_isFamily`: the local extension property.
* `P0059.isModelCompletionOf_theory`, `P0059.isComplete_theory`,
  `P0059.hasQuantifierElimination_theory`: the theory is a model completion, it is complete, and it
  has quantifier elimination.
* `P0059.isFamily_of_model`, `P0059.Family.exists_model_embeds`: every model belongs to a family,
  and every family embeds into the family of a model.
* `P0059.Family.Fits.sameDiagram`, `P0059.Family.SameDiagram.sameType`: in models, two tuples have
  the same type if and only if they have the same diagram.
* `P0059.exists_view`: also a formula with quantifiers sees only a finite part of a model, up to a
  finite precision.
-/

@[expose] public noncomputable section

universe w w'

/-! ### Pairs of points that look the same -/

namespace Rounded.Rounding.Frame

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G} {M M' : Type*} {F : R.Frame M} {F' : R.Frame M'} {K K' : ℕ} {H H' : ℝ}
  {x y : M} {x' y' : M'}

/-- Two pairs of points in two frames look the same, up to the precision `K` and the distance `H`:
both are in one component and have the same colours, or neither has a colour of precision `0` with a
value of norm at most `H`. -/
def SamePair (F : R.Frame M) (F' : R.Frame M') (K : ℕ) (H : ℝ) (x y : M) (x' y' : M') : Prop :=
  (F.comp x y ∧ F'.comp x' y' ∧ ∀ k ≤ K, F.col k x y = F'.col k x' y') ∨
    ((F.comp x y → H < ‖R.val 0 (F.col 0 x y)‖) ∧ (F'.comp x' y' → H < ‖R.val 0 (F'.col 0 x' y')‖))

/-- Pairs that look the same also look the same for a lower precision. -/
theorem SamePair.mono (hK : K ≤ K') (hH : H ≤ H') (h : F.SamePair F' K' H' x y x' y') :
    F.SamePair F' K H x y x' y' :=
  h.imp (fun h => ⟨h.1, h.2.1, fun k hk => h.2.2 k (hk.trans hK)⟩)
    fun h => ⟨fun hc => hH.trans_lt (h.1 hc), fun hc => hH.trans_lt (h.2 hc)⟩

/-- If two points of one component have the colour `g`, then the value of their colour of precision
`0` is not much larger than the value of `g`. -/
theorem norm_val_col_zero_lt (F : R.Frame M) (h : F.comp x y) (k : ℕ) :
    ‖R.val 0 (F.col 0 x y)‖ < ‖R.val k (F.col k x y)‖ + 1 := by
  have h₁ := F.norm_val_col_le h 0 k
  have h₂ := rad_antitone (Nat.zero_le k)
  rw [rad_zero] at h₁ h₂
  linarith

/-- Two pairs that look the same have the colour `g` in the same cases. -/
theorem SamePair.colour_iff (h : F.SamePair F' K H x y x' y') {k : ℕ} (hk : k ≤ K) {g : G k}
    (hg : ‖R.val k g‖ + 1 ≤ H) :
    F.comp x y ∧ F.col k x y = g ↔ F'.comp x' y' ∧ F'.col k x' y' = g := by
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
  · rw [h₃ k hk]
    exact and_congr_left fun _ => iff_of_true h₁ h₂
  · refine iff_of_false ?_ ?_
    · rintro ⟨hc, rfl⟩
      exact absurd (h₁ hc) (((F.norm_val_col_zero_lt hc k).le.trans hg).not_gt)
    · rintro ⟨hc, rfl⟩
      exact absurd (h₂ hc) (((F'.norm_val_col_zero_lt hc k).le.trans hg).not_gt)

end Rounded.Rounding.Frame

namespace P0059

open Rounded FirstOrder Language Structure

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G} {α : Type*}

/-! ### Terms are words -/

/-- The term for the variable `p.2`, moved along the word `p.1`. -/
def wordTerm (R : Rounding P G) (p : List ℕ × α) : (lang R).Term α :=
  p.1.foldl (fun t n => (moveSymb R n).apply₁ t) (Term.var p.2)

/-- The value of the term that belongs to a word and a variable. -/
theorem Family.Fits.realize_wordTerm {M : Type*} [(lang R).Structure M] {F : Family R M}
    (hF : F.Fits) (p : List ℕ × α) (v : α → M) : (wordTerm R p).realize v = F.at v p := by
  obtain ⟨w, i⟩ := p
  have key (w : List ℕ) (t : (lang R).Term α) :
      (w.foldl (fun t n => (moveSymb R n).apply₁ t) t).realize v = run F.mv w (t.realize v) := by
    induction w generalizing t with
    | nil => rfl
    | cons n w ih => rw [List.foldl_cons, ih, hF.realize_move, run_cons]
  exact key w (Term.var i)

/-- All function symbols are unary, and so every term is a variable that is moved along a word. -/
theorem exists_wordTerm_eq (t : (lang R).Term α) : ∃ p : List ℕ × α, wordTerm R p = t := by
  induction t with
  | var i => exact ⟨([], i), rfl⟩
  | func f ts ih =>
    match f, ts, ih with
    | .move n, ts, ih =>
      obtain ⟨⟨w, i⟩, h⟩ := ih 0
      refine ⟨(w ++ [n], i), ?_⟩
      have : wordTerm R (w ++ [n], i) = (moveSymb R n).apply₁ (wordTerm R (w, i)) := by
        simp only [wordTerm, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [this, h]
      exact congrArg (Term.func (moveSymb R n)) (funext fun j => by rw [Fin.eq_zero j]; rfl)

/-! ### What a quantifier-free formula sees -/

namespace Family

variable {M M' : Type*} {F : Family R M} {F' : Family R M'} {Θ Θ' : Finset (List ℕ × α)}
  {K K' : ℕ} {H H' : ℝ} {v : α → M} {v' : α → M'}

/-- The tuples `v` and `v'` **look the same**, as far as the finitely many elements `F.at v p` with
`p ∈ Θ`, the colours of precision at most `K` and distances up to `H` are concerned. Each of these
elements is also used as a parameter. -/
structure SameView (F : Family R M) (F' : Family R M') (Θ : Finset (List ℕ × α)) (K : ℕ) (H : ℝ)
    (v : α → M) (v' : α → M') : Prop where
  eq_iff : ∀ p ∈ Θ, ∀ q ∈ Θ, (F.at v p = F.at v q ↔ F'.at v' p = F'.at v' q)
  pair : ∀ r ∈ Θ, ∀ p ∈ Θ, ∀ q ∈ Θ, (F.chart (F.at v r)).SamePair (F'.chart (F'.at v' r)) K H
    (F.at v p) (F.at v q) (F'.at v' p) (F'.at v' q)

/-- Tuples that look the same also look the same if less is taken into account. -/
theorem SameView.mono (hΘ : Θ ⊆ Θ') (hK : K ≤ K') (hH : H ≤ H')
    (h : F.SameView F' Θ' K' H' v v') : F.SameView F' Θ K H v v' where
  eq_iff p hp q hq := h.eq_iff p (hΘ hp) q (hΘ hq)
  pair r hr p hp q hq := (h.pair r (hΘ hr) p (hΘ hp) q (hΘ hq)).mono hK hH

/-- Tuples with the same diagram look the same, whatever is taken into account. -/
theorem SameDiagram.sameView (h : F.SameDiagram F' v v') (Θ : Finset (List ℕ × α)) (K : ℕ)
    (H : ℝ) : F.SameView F' Θ K H v v' where
  eq_iff p _ q _ := h.eq_iff p q
  pair r _ p _ q _ := by
    by_cases hpq : (F.chart (F.at v r)).comp (F.at v p) (F.at v q)
    · exact .inl ⟨hpq, (h.comp_iff r p q).1 hpq, fun k _ => (h.col_eq hpq k).symm⟩
    · exact .inr ⟨fun h' => (hpq h').elim, fun h' => (hpq ((h.comp_iff r p q).2 h')).elim⟩

/-- The meaning of an atomic formula for a colour, if its terms are written as words. -/
theorem Fits.realize_colour_words [(lang R).Structure M] (hF : F.Fits) {k : ℕ} {g : G k}
    {ts : Fin 3 → (lang R).Term (α ⊕ Fin 0)} {r p q : List ℕ × α}
    (hr : ts 0 = wordTerm R (r.1, Sum.inl r.2)) (hp : ts 1 = wordTerm R (p.1, Sum.inl p.2))
    (hq : ts 2 = wordTerm R (q.1, Sum.inl q.2)) (v : α → M) :
    Formula.Realize ((colourSymb R k g).boundedFormula ts) v ↔
      (F.chart (F.at v r)).comp (F.at v p) (F.at v q) ∧
        (F.chart (F.at v r)).col k (F.at v p) (F.at v q) = g := by
  refine (hF.relMap_colour k g _).trans ?_
  rw [hr, hp, hq, hF.realize_wordTerm, hF.realize_wordTerm, hF.realize_wordTerm]
  rfl

end Family

/-- **A quantifier-free formula sees only a finite part of a structure, up to a finite precision.**
The finite set `Θ` and the bounds `K` and `H` depend only on the formula. -/
theorem exists_view_of_isQF {φ : (lang R).Formula α} (hφ : φ.IsQF) :
    ∃ (Θ : Finset (List ℕ × α)) (K : ℕ) (H : ℝ), ∀ {M : Type w} {M' : Type w'}
      [(lang R).Structure M] [(lang R).Structure M'] (F : Family R M) (F' : Family R M'),
      F.Fits → F'.Fits → ∀ (v : α → M) (v' : α → M'), F.SameView F' Θ K H v v' →
        (φ.Realize v ↔ φ.Realize v') := by
  classical
  -- a term in the variables `α ⊕ Fin 0` is a word applied to a variable from `α`
  have hword (t : (lang R).Term (α ⊕ Fin 0)) :
      ∃ p : List ℕ × α, t = wordTerm R (p.1, Sum.inl p.2) := by
    obtain ⟨⟨u, i | i⟩, rfl⟩ := exists_wordTerm_eq t
    exacts [⟨(u, i), rfl⟩, i.elim0]
  induction hφ with
  | falsum => exact ⟨∅, 0, 0, fun _ _ _ _ _ _ _ => Iff.rfl⟩
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨p, rfl⟩ := hword t₁
      obtain ⟨q, rfl⟩ := hword t₂
      refine ⟨{p, q}, 0, 0, fun F F' hF hF' v v' h => ?_⟩
      rw [Formula.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
        BoundedFormula.realize_bdEqual, hF.realize_wordTerm, hF.realize_wordTerm,
        hF'.realize_wordTerm, hF'.realize_wordTerm]
      exact h.eq_iff p (by simp) q (by simp)
    | rel r ts =>
      match r, ts with
      | .colour k g, ts =>
        obtain ⟨r, hr⟩ := hword (ts 0)
        obtain ⟨p, hp⟩ := hword (ts 1)
        obtain ⟨q, hq⟩ := hword (ts 2)
        refine ⟨{r, p, q}, k, ‖R.val k g‖ + 1, fun F F' hF hF' v v' h => ?_⟩
        exact (hF.realize_colour_words hr hp hq v).trans
          (.trans ((h.pair r (by simp) p (by simp) q (by simp)).colour_iff le_rfl le_rfl)
            (hF'.realize_colour_words hr hp hq v').symm)
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨Θ₁, K₁, H₁, h₁⟩ := ih₁
    obtain ⟨Θ₂, K₂, H₂, h₂⟩ := ih₂
    refine ⟨Θ₁ ∪ Θ₂, max K₁ K₂, max H₁ H₂, fun F F' hF hF' v v' h => ?_⟩
    exact imp_congr
      (h₁ F F' hF hF' v v' (h.mono Finset.subset_union_left (le_max_left _ _) (le_max_left _ _)))
      (h₂ F F' hF hF' v v' (h.mono Finset.subset_union_right (le_max_right _ _) (le_max_right _ _)))

/-- Finitely many quantifier-free formulas together see only a finite part of a structure. -/
theorem exists_view_finset (Φ : Finset ((lang R).Formula α)) (hΦ : ∀ φ ∈ Φ, φ.IsQF) :
    ∃ (Θ : Finset (List ℕ × α)) (K : ℕ) (H : ℝ), ∀ {M : Type w} {M' : Type w'}
      [(lang R).Structure M] [(lang R).Structure M'] (F : Family R M) (F' : Family R M'),
      F.Fits → F'.Fits → ∀ (v : α → M) (v' : α → M'), F.SameView F' Θ K H v v' →
        ∀ φ ∈ Φ, (φ.Realize v ↔ φ.Realize v') := by
  classical
  induction Φ using Finset.induction_on with
  | empty => exact ⟨∅, 0, 0, fun _ _ _ _ _ _ _ φ h => absurd h (Finset.notMem_empty φ)⟩
  | insert φ Φ _ ih =>
    obtain ⟨Θ₁, K₁, H₁, h₁⟩ := exists_view_of_isQF.{w, w'} (hΦ φ (Finset.mem_insert_self _ _))
    obtain ⟨Θ₂, K₂, H₂, h₂⟩ := ih fun ψ hψ => hΦ ψ (Finset.mem_insert_of_mem hψ)
    refine ⟨Θ₁ ∪ Θ₂, max K₁ K₂, max H₁ H₂, fun F F' hF hF' v v' h ψ hψ => ?_⟩
    rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact h₁ F F' hF hF' v v'
        (h.mono Finset.subset_union_left (le_max_left _ _) (le_max_left _ _))
    · exact h₂ F F' hF hF' v v'
        (h.mono Finset.subset_union_right (le_max_right _ _) (le_max_right _ _)) ψ hψ

/-- **A view is expressed by finitely many formulas.** This is a converse of
`P0059.exists_view_of_isQF`: if two tuples satisfy the same formulas from a suitable finite set `Ψ`
of quantifier-free formulas, then they look the same, as far as `Θ`, `K` and `H` are concerned. -/
theorem Family.Fits.exists_finset_sameView {N : Type*} [(lang R).Structure N] {F : Family R N}
    (hF : F.Fits) (v : α → N) (Θ : Finset (List ℕ × α)) (K : ℕ) (H : ℝ) :
    ∃ Ψ : Finset ((lang R).Formula α), (∀ ψ ∈ Ψ, ψ.IsQF) ∧ ∀ {M : Type w} [(lang R).Structure M]
      {E : Family R M}, E.Fits → ∀ v' : α → M, (∀ ψ ∈ Ψ, (ψ.Realize v' ↔ ψ.Realize v)) →
        F.SameView E Θ K H v v' := by
  classical
  let col (k : ℕ) (g : G k) (r p q : List ℕ × α) : (lang R).Formula α :=
    colourFormula k g (wordTerm R r) (wordTerm R p) (wordTerm R q)
  let eqs : Finset ((lang R).Formula α) :=
    (Θ ×ˢ Θ).image fun q => (wordTerm R q.1).equal (wordTerm R q.2)
  let cols : Finset ((lang R).Formula α) :=
    (Finset.range (K + 1) ×ˢ Θ ×ˢ Θ ×ˢ Θ).image fun q =>
      col q.1 ((F.chart (F.at v q.2.1)).col q.1 (F.at v q.2.2.1) (F.at v q.2.2.2))
        q.2.1 q.2.2.1 q.2.2.2
  let balls : Finset ((lang R).Formula α) :=
    ((R.finite_ball 0 H).toFinset ×ˢ Θ ×ˢ Θ ×ˢ Θ).image fun q => col 0 q.1 q.2.1 q.2.2.1 q.2.2.2
  refine ⟨eqs ∪ cols ∪ balls, ?_, fun {M _ E} hE v' h => ?_⟩
  · intro ψ hψ
    simp only [eqs, cols, balls, Finset.mem_union, Finset.mem_image] at hψ
    obtain (⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩ := hψ
    exacts [(BoundedFormula.IsAtomic.equal _ _).isQF, (isAtomic_colourFormula _ _ _ _ _).isQF,
      (isAtomic_colourFormula _ _ _ _ _).isQF]
  -- the meaning of the formulas for the colours
  have hcol {k : ℕ} {g : G k} {r p q : List ℕ × α} (hψ : col k g r p q ∈ eqs ∪ cols ∪ balls) :
      (E.chart (E.at v' r)).comp (E.at v' p) (E.at v' q) ∧
        (E.chart (E.at v' r)).col k (E.at v' p) (E.at v' q) = g ↔
      (F.chart (F.at v r)).comp (F.at v p) (F.at v q) ∧
        (F.chart (F.at v r)).col k (F.at v p) (F.at v q) = g := by
    have := h _ hψ
    rwa [hF.realize_colour, hE.realize_colour, hF.realize_wordTerm, hF.realize_wordTerm,
      hF.realize_wordTerm, hE.realize_wordTerm, hE.realize_wordTerm, hE.realize_wordTerm] at this
  refine ⟨fun p hp q hq => ?_, fun r hr p hp q hq => ?_⟩
  · have := h ((wordTerm R p).equal (wordTerm R q)) (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(p, q), Finset.mk_mem_product hp hq, rfl⟩)))
    rw [Formula.realize_equal, Formula.realize_equal, hF.realize_wordTerm, hF.realize_wordTerm,
      hE.realize_wordTerm, hE.realize_wordTerm] at this
    exact this.symm
  · by_cases hpq : (F.chart (F.at v r)).comp (F.at v p) (F.at v q)
    · have key (k : ℕ) (hk : k ≤ K) := (hcol (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(k, r, p, q), Finset.mk_mem_product
          (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) (Finset.mk_mem_product hr
            (Finset.mk_mem_product hp hq)), rfl⟩)))).2 ⟨hpq, rfl⟩
      exact .inl ⟨hpq, (key 0 (Nat.zero_le K)).1, fun k hk => (key k hk).2.symm⟩
    · refine .inr ⟨fun h' => (hpq h').elim, fun h' => ?_⟩
      by_contra! hH
      exact hpq ((hcol (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨((E.chart (E.at v' r)).col 0 (E.at v' p) (E.at v' q), r, p, q), Finset.mk_mem_product
          ((R.finite_ball 0 H).mem_toFinset.2 hH) (Finset.mk_mem_product hr
            (Finset.mk_mem_product hp hq)), rfl⟩))).1 ⟨h', rfl⟩).1

/-! ### Copies and views -/

section Copies

variable {N : Type*} {F : Family R N}

/-- A copy respects words that stay in the finite set `X`. -/
theorem Family.Copies.run_eq {M : Type*} {E : Family R M} {J : Finset ℕ} {K : ℕ} {H : ℝ}
    {X : Finset N} {h : N → M} (hc : F.Copies E J K H X h) {u : List ℕ} {x : N}
    (hu : ∀ n ∈ u, n ∈ J) (hx : ∀ u', u' <+: u → run F.mv u' x ∈ X) :
    run E.mv u (h x) = h (run F.mv u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons n u ih =>
    have h₀ : x ∈ X := hx [] List.nil_prefix
    have h₁ : F.mv n x ∈ X := hx [n] (by simp)
    rw [run_cons, run_cons, hc.mv (hu n (by simp)) h₀ h₁]
    exact ih (fun m hm => hu m (List.mem_cons_of_mem _ hm)) fun u' hu' =>
      hx (n :: u') ((List.prefix_cons_inj n).2 hu')

/-- If `h` copies all elements that occur in the words from `Θ`, then the image of a tuple under `h`
looks like the tuple itself. -/
theorem Family.Copies.sameView {M : Type*} {E : Family R M} {J : Finset ℕ} {K : ℕ} {H : ℝ}
    {X : Finset N} {h : N → M} (hc : F.Copies E J K H X h) {Θ : Finset (List ℕ × α)} {v : α → N}
    (hJ : ∀ p ∈ Θ, ∀ n ∈ p.1, n ∈ J)
    (hX : ∀ p ∈ Θ, ∀ u, u <+: p.1 → run F.mv u (v p.2) ∈ X) :
    F.SameView E Θ K H v (h ∘ v) := by
  have hat : ∀ p ∈ Θ, E.at (h ∘ v) p = h (F.at v p) := fun p hp => hc.run_eq (hJ p hp) (hX p hp)
  have hmem : ∀ p ∈ Θ, F.at v p ∈ X := fun p hp => hX p hp _ List.prefix_rfl
  refine ⟨fun p hp q hq => ?_, fun r hr p hp q hq => ?_⟩
  · rw [hat p hp, hat q hq]
    exact (hc.injOn.eq_iff (hmem p hp) (hmem q hq)).symm
  · rw [hat r hr, hat p hp, hat q hq]
    have hcr := hc _ (hmem r hr)
    by_cases hpq : (F.chart (F.at v r)).comp (F.at v p) (F.at v q)
    · obtain ⟨h₁, h₂⟩ := hcr.near _ (hmem p hp) _ (hmem q hq) hpq
      exact .inl ⟨hpq, h₁, fun k hk => (h₂ k hk).symm⟩
    · exact .inr ⟨fun h' => (hpq h').elim, hcr.far _ (hmem p hp) _ (hmem q hq) hpq⟩

/-- Let `X` be a finite set of elements of the substructure that is generated by the finite tuple
`a`, and suppose that `X` contains `a`. If a tuple `a'` in another family looks like `a`, as far as
a suitable finite set of words and sufficiently large distances are concerned, then there is a copy
of `X` that maps `a` to `a'`. -/
theorem Family.exists_copies_of_sameView [Finite α] (F : Family R N) (a : α → N)
    {X : Finset N} (haX : ∀ i, a i ∈ X) (hX : ∀ o ∈ X, ∃ p : List ℕ × α, F.at a p = o)
    (J : Finset ℕ) : ∃ (Θ : Finset (List ℕ × α)) (H₀ : ℝ), ∀ {M : Type w} [Nonempty M]
      {E : Family R M} {K : ℕ} {H : ℝ} {a' : α → M}, H₀ ≤ H → F.SameView E Θ K H a a' →
        ∃ h : N → M, h ∘ a = a' ∧ F.Copies E J K H X h := by
  classical
  have := Fintype.ofFinite α
  choose p hp using hX
  let Θ₁ : Finset (List ℕ × α) := X.attach.image fun o => p o.1 o.2
  let Θ₂ : Finset (List ℕ × α) := Finset.univ.image fun i => ([], i)
  let Θ₃ : Finset (List ℕ × α) :=
    (J ×ˢ X.attach).image fun q => ((p q.2.1 q.2.2).1 ++ [q.1], (p q.2.1 q.2.2).2)
  have h₁ : ∀ o (ho : o ∈ X), p o ho ∈ Θ₁ ∪ Θ₂ ∪ Θ₃ := fun o ho =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨⟨o, ho⟩, Finset.mem_attach _ _, rfl⟩))
  have h₂ : ∀ i, ([], i) ∈ Θ₁ ∪ Θ₂ ∪ Θ₃ := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩))
  have h₃ : ∀ n ∈ J, ∀ o (ho : o ∈ X), ((p o ho).1 ++ [n], (p o ho).2) ∈ Θ₁ ∪ Θ₂ ∪ Θ₃ :=
    fun n hn o ho => Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(n, ⟨o, ho⟩), Finset.mk_mem_product hn (Finset.mem_attach _ _), rfl⟩)
  -- a bound for the distances between the points of `X`
  obtain ⟨H₀, hH₀⟩ := ((X ×ˢ X ×ˢ X).image fun q =>
    ‖R.val 0 ((F.chart q.1).col 0 q.2.1 q.2.2)‖).exists_le
  refine ⟨Θ₁ ∪ Θ₂ ∪ Θ₃, H₀, fun {M _ E K H a'} hH hs => ?_⟩
  let h : N → M := fun o => if ho : o ∈ X then E.at a' (p o ho) else Classical.arbitrary M
  have hh (o : N) (ho : o ∈ X) : h o = E.at a' (p o ho) := dite_eq_left ho
  have hpair (r) (hr : r ∈ X) (u) (hu : u ∈ X) (w) (hw : w ∈ X) :
      (F.chart r).SamePair (E.chart (h r)) K H u w (h u) (h w) := by
    have := hs.pair _ (h₁ r hr) _ (h₁ u hu) _ (h₁ w hw)
    rwa [hp, hp, hp, ← hh r hr, ← hh u hu, ← hh w hw] at this
  refine ⟨h, funext fun i => ?_, fun r hr => ⟨fun u hu w hw e => ?_, fun n hn u hu hu' => ?_,
    fun u hu w hw huw => ?_, fun u hu w hw huw huw' => ?_⟩⟩
  · exact (hh _ (haX i)).trans ((hs.eq_iff _ (h₁ _ (haX i)) _ (h₂ i)).1 (hp _ (haX i)))
  · rw [hh u hu, hh w hw] at e
    have := (hs.eq_iff _ (h₁ u hu) _ (h₁ w hw)).2 e
    rwa [hp, hp] at this
  · rw [F.chart_mv] at hu' ⊢
    rw [E.chart_mv, hh u hu, hh _ hu', ← E.at_append]
    exact (hs.eq_iff _ (h₃ n hn u hu) _ (h₁ _ hu')).1 (by rw [F.at_append, hp, hp])
  · rcases hpair r hr u hu w hw with ⟨-, h₄, h₅⟩ | ⟨h₄, -⟩
    · exact ⟨h₄, fun k hk => (h₅ k hk).symm⟩
    · refine absurd (h₄ huw) (not_lt.2 (le_trans (hH₀ _ ?_) hH))
      exact Finset.mem_image.2 ⟨(r, u, w), Finset.mk_mem_product hr (Finset.mk_mem_product hu hw),
        rfl⟩
  · rcases hpair r hr u hu w hw with ⟨h₄, -⟩ | ⟨-, h₄⟩
    exacts [(huw h₄).elim, h₄ huw']

end Copies

/-! ### The local extension property -/

/-- Only finitely many indices occur at the arrows inside of a finite set. -/
theorem Family.exists_finset_index {N : Type*} (F : Family R N) (Y : Finset N) :
    ∃ J : Finset ℕ, ∀ n, ∀ u ∈ Y, F.mv n u ∈ Y → F.mv n u ≠ u → n ∈ J := by
  classical
  refine ⟨(Y ×ˢ Y).image fun q => if h : ∃ n, F.mv n q.1 = q.2 then h.choose else 0,
    fun n u hu hu' hne => Finset.mem_image.2 ⟨(u, F.mv n u), Finset.mk_mem_product hu hu', ?_⟩⟩
  have h : ∃ m, F.mv m u = F.mv n u := ⟨n, rfl⟩
  refine (dite_eq_left h).trans ?_
  exact F.index_inj _ _ u h.choose_spec (by rwa [h.choose_spec])

/-- **The families of frames have the local extension property**, if a frame may have more than one
component. Let a finite tuple `a` and an element `b` of a family `N` satisfy a quantifier-free
formula `φ (x, y)`. Then there is a quantifier-free formula `γ (x)` that holds at `a` and has the
following property: if `γ` holds at a tuple `a'` of a family `M`, then `M` has an extension with an
element `b'` such that `φ (a', b')` holds. -/
theorem localExtensionProperty_isFamily (R : Rounding P G) (hR : ¬R.conn) :
    LocalExtensionProperty fun (M : Type) [(lang R).Structure M] => IsFamily R M := by
  classical
  refine .of_finset fun k Φ hΦ N _ ⟨F, hF⟩ a b => ?_
  let v : Fin k ⊕ Fin 1 → N := Sum.elim a fun _ => b
  -- the finite part `Y` of `N` that the formulas see
  obtain ⟨Θ, K, H, hΘ⟩ := exists_view_finset.{0, 0} Φ fun θ hθ => (hΦ θ hθ).isQF
  let Y : Finset N := (Θ.biUnion fun p => p.1.inits.toFinset.image fun u => run F.mv u (v p.2)) ∪
    Finset.univ.image v
  obtain ⟨J₁, hJ₁⟩ := F.exists_finset_index Y
  let J : Finset ℕ := (Θ.biUnion fun p => p.1.toFinset) ∪ J₁
  have hJ : ∀ p ∈ Θ, ∀ n ∈ p.1, n ∈ J := fun p hp n hn =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, hp, List.mem_toFinset.2 hn⟩)
  have hY : ∀ p ∈ Θ, ∀ u, u <+: p.1 → run F.mv u (v p.2) ∈ Y := fun p hp u hu =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2
      ⟨u, List.mem_toFinset.2 ((List.mem_inits _ _).2 hu), rfl⟩⟩)
  have hvY : ∀ i, v i ∈ Y := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i))
  -- the elements of `Y` in the substructure that is generated by `a`
  let X : Finset N := Y.filter fun o => ∃ p : List ℕ × Fin k, F.at a p = o
  have haX : ∀ j, a j ∈ X := fun j => Finset.mem_filter.2 ⟨hvY (.inl j), ([], j), rfl⟩
  have hX : ∀ u ∈ X, ∀ n, F.mv n u ∈ Y → F.mv n u ∈ X := by
    intro u hu n hn
    obtain ⟨-, p, rfl⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨hn, _, F.at_append a p n⟩
  obtain ⟨K', H', hext⟩ := F.exists_extend hR X Y (Finset.filter_subset _ _) hX (J := J)
    (fun n u hu hu' hne => Finset.mem_union_right _ (hJ₁ n u hu hu' hne)) K H
  -- the formulas which say that `a'` looks like `a`
  obtain ⟨Θ₀, H₀, hΘ₀⟩ :=
    F.exists_copies_of_sameView a haX (fun o ho => (Finset.mem_filter.1 ho).2) J
  obtain ⟨Ψ, hΨ, hs⟩ := hF.exists_finset_sameView a Θ₀ K' (max H' H₀)
  refine ⟨Ψ, hΨ, fun M _ _ ⟨E, hE⟩ a' ha' => ?_⟩
  obtain ⟨h, rfl, hc⟩ := hΘ₀ (le_max_right _ _) (hs hE a' ha')
  obtain ⟨M', E', i, h', hi, hh, hc'⟩ := hext E h (hc.mono le_rfl (le_max_left _ _))
  let _ := E'.toStructure
  have hE' : E'.Fits := E'.fits_toStructure
  refine ⟨M', E'.toStructure, hi.toEmbedding hE hE', h' b, ⟨E', hE'⟩, fun θ hθ => ?_⟩
  have hv : (Sum.elim (i ∘ h ∘ a) fun _ => h' b) = h' ∘ v := by
    funext j
    rcases j with j | j
    exacts [(hh _ (haX j)).symm, rfl]
  rw [Family.Embeds.coe_toEmbedding, hv]
  exact (hΘ F E' hF hE' v (h' ∘ v) (hc'.sameView hJ hY) θ hθ).symm

/-! ### The theory -/

/-- The local extension property of the families as a property of their universal theory. -/
theorem hasLocalExtensions_baseTheory : (baseTheory line).HasLocalExtensions :=
  (localExtensionProperty_isFamily line not_false).hasLocalExtensions fun _ _ _ =>
    model_baseTheory_iff line

/-- **The theory is a model completion of the class of the structures that belong to families of
frames on the line**, in every universe. -/
theorem isModelCompletionOf_theory :
    theory.IsModelCompletionOf fun (M : Type w) [(lang line).Structure M] => IsFamily line M :=
  hasLocalExtensions_baseTheory.isModelCompletionOf fun _ _ _ => model_baseTheory_iff line

/-- **The theory has quantifier elimination.** -/
theorem hasQuantifierElimination_theory : Theory.HasQuantifierElimination.{w} theory :=
  hasLocalExtensions_baseTheory.hasQuantifierElimination

/-- **The theory is complete.** -/
theorem isComplete_theory : theory.IsComplete :=
  have ⟨_, h⟩ := exists_isFamily line Unit
  isModelCompletionOf_theory.{0}.isComplete_of_isEmpty ⟨Unit, _, inferInstance, h⟩

/-- Every nonempty model of the theory, in any universe, belongs to a family. -/
theorem isFamily_of_model (M : Type w) [(lang line).Structure M] [Nonempty M] [M ⊨ theory] :
    IsFamily line M :=
  isModelCompletionOf_theory.of_model M

namespace Family

variable {M : Type w} {M' : Type w'}

/-- Every family on a nonempty set embeds into the family of a model. -/
theorem exists_model_embeds {N : Type w} [Nonempty N] (F : Family line N) :
    ∃ (M : Type w) (_ : (lang line).Structure M) (_ : Nonempty M) (_ : M ⊨ theory)
      (E : Family line M) (i : N → M), E.Fits ∧ F.Embeds E i := by
  let _ := F.toStructure
  obtain ⟨M, ⟨f⟩, -⟩ :=
    isModelCompletionOf_theory.exists_embedding_card_le N F.isFamily_toStructure
  obtain ⟨E, hE⟩ := isFamily_of_model M
  exact ⟨M, inferInstance, inferInstance, inferInstance, E, f, hE,
    embeds_of_embedding F.fits_toStructure hE f⟩

/-! ### Types and diagrams -/

/-- Tuples with the same type have the same diagram. -/
theorem Fits.sameDiagram [(lang R).Structure M] [(lang R).Structure M'] {F : Family R M}
    {F' : Family R M'} (hF : F.Fits) (hF' : F'.Fits) {v : α → M} {v' : α → M'}
    (h : (lang R).SameType v v') : F.SameDiagram F' v v' := by
  have key (k : ℕ) (g : G k) (r p q : List ℕ × α) :
      (F.chart (F.at v r)).comp (F.at v p) (F.at v q) ∧
          (F.chart (F.at v r)).col k (F.at v p) (F.at v q) = g ↔
        (F'.chart (F'.at v' r)).comp (F'.at v' p) (F'.at v' q) ∧
          (F'.chart (F'.at v' r)).col k (F'.at v' p) (F'.at v' q) = g := by
    have := h (colourFormula k g (wordTerm R r) (wordTerm R p) (wordTerm R q))
    rwa [hF.realize_colour, hF'.realize_colour, hF.realize_wordTerm, hF.realize_wordTerm,
      hF.realize_wordTerm, hF'.realize_wordTerm, hF'.realize_wordTerm,
      hF'.realize_wordTerm] at this
  refine .of_forall (fun p q => ?_) (fun r p q => ⟨fun h => ((key 0 _ r p q).1 ⟨h, rfl⟩).1,
    fun h => ((key 0 _ r p q).2 ⟨h, rfl⟩).1⟩) fun r p q hpq k => ((key k _ r p q).1 ⟨hpq, rfl⟩).2
  have := h ((wordTerm R p).equal (wordTerm R q))
  rwa [Formula.realize_equal, Formula.realize_equal, hF.realize_wordTerm, hF.realize_wordTerm,
    hF'.realize_wordTerm, hF'.realize_wordTerm] at this

end Family

/-- **In models of the theory, a formula sees only a finite part, up to a finite precision.** The
finite set `Θ` and the bounds `K` and `H` depend only on the formula. -/
theorem exists_view (φ : (lang line).Formula α) :
    ∃ (Θ : Finset (List ℕ × α)) (K : ℕ) (H : ℝ), ∀ {M : Type w} {M' : Type w'}
      [(lang line).Structure M] [(lang line).Structure M'] [Nonempty M] [Nonempty M']
      [M ⊨ theory] [M' ⊨ theory] (F : Family line M) (F' : Family line M'), F.Fits → F'.Fits →
        ∀ (v : α → M) (v' : α → M'), F.SameView F' Θ K H v v' → (φ.Realize v ↔ φ.Realize v') := by
  obtain ⟨ψ, hψ, hφψ⟩ :=
    (hasQuantifierElimination_theory.isQFEquivalent φ).exists_representative
  obtain ⟨Θ, K, H, hview⟩ := exists_view_of_isQF hψ
  refine ⟨Θ, K, H, fun F F' hF hF' v v' h => ?_⟩
  rw [hφψ.realize_iff, hφψ.realize_iff]
  exact hview F F' hF hF' v v' h

/-- **In models of the theory, tuples with the same diagram have the same type.** The converse is
`P0059.Family.Fits.sameDiagram`. -/
theorem Family.SameDiagram.sameType {M : Type w} {M' : Type w'} [(lang line).Structure M]
    [(lang line).Structure M'] [Nonempty M] [Nonempty M'] [M ⊨ theory] [M' ⊨ theory]
    {F : Family line M} {F' : Family line M'} (hF : F.Fits) (hF' : F'.Fits) {v : α → M}
    {v' : α → M'} (h : F.SameDiagram F' v v') : (lang line).SameType v v' := by
  intro φ
  obtain ⟨Θ, K, H, hview⟩ := exists_view φ
  exact hview F F' hF hF' v v' (h.sameView Θ K H)

end P0059
